import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s21278 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143997876691894296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422855189) (lf 1099000915631702052) (lf 3422855189) (lf 3422855189)) (node (lf 778263) (lf 7674638258362913259556) (lf 778263) (lf 778263)) (lf 141304358772929)) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 8560081958509419560968) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709958062288) (lf 9002839863767970807850) (lf 123709958062288) (lf 123709958062288)) (lf 3375445)) (node (node (lf 1351843) (lf 123153356161070) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 6789194534027151147028) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1080992018976014504) (lf 1153024870645727282) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 107212585238552)) (node (node (lf 33538393350187) (lf 116562057658446) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712331) (lf 129754318340146) (lf 1712331) (lf 1712331)) (lf 16577896691) (lf 13826023502))) (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930803) (lf 1062965522482430002) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 7010609514903689986084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3522833)) (node (node (lf 10268893331) (lf 6863008542915004121128) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 93468018163726) (lf 4362575931) (lf 4362575931)) (node (lf 1990851) (lf 1153049059365027882) (lf 1990851) (lf 1990851)) (lf 3309923)) (node (node (lf 100616656707719) (lf 116560447045686) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620096901296) (lf 91270471270436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175177957) (lf 8560226102284798001212) (lf 16175177957) (lf 16175177957)) (lf 92369915854888)) (node (node (lf 61026184060943) (lf 1144046255204139120) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 134153036005436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443539668) (lf 17046986878))) (node (node (node (lf 79791760605869319544422404) (lf 131951596797976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825655849) (lf 78074452492296) (lf 3825655849) (lf 3825655849)) (node (lf 15101272217) (lf 6567806593440074252326) (lf 15101272217) (lf 15101272217)) (lf 3211559)) (node (node (lf 101715094462601) (lf 8053440556) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 8781415869095107444750) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443613413) (lf 8560136023695180660784) (lf 16443613413) (lf 16443613413)) (lf 3375481)) (node (node (lf 57727649128485) (lf 8265096210403906191418) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 101166210285606) (lf 13893181639) (lf 13893181639)) (node (lf 1144046262788374734) (lf 8781713142954398154832) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1597484)) (node (node (lf 62125695688721) (lf 140752454844436) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716473473078771784) (lf 17181573200) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 13872496543863466033208) (lf 105557411610640))) (node (node (node (lf 43432789794823) (lf 8264961087021922041886) (lf 43432789794823) (lf 43432789794823)) (node (lf 106115288719513) (lf 6493992579054663139336) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 6789194546121779052586) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 1548437) (lf 12214255662) (lf 1548437) (lf 1548437)) (node (lf 140200686117023) (lf 129752305074196) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076870068535266164902) (lf 8781695110963702595632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539327)) (node (node (lf 128104447385737) (lf 109964048269376) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 134151828045866) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 141303419363565) (lf 954870335600754742)) (node (node (lf 1466419) (lf 15839420524) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 6494019616045590200356) (lf 1990867) (lf 1990867)) (lf 14093884496544365527102) (lf 131949449314320)))) (node (node (node (node (lf 1335443) (lf 927825091356901400) (lf 1335443) (lf 1335443)) (node (lf 4094107669) (lf 1004399485335765034) (lf 4094107669) (lf 4094107669)) (node (lf 103367511432038938879508502) (lf 9002803831672416895012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304291655872)) (node (node (lf 1220629) (lf 1080950780041494558) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 7231970428395444469768) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 8707709972986590625834) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 1351717) (lf 1144046255204073518) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 6936777493816350752788) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040960235) (lf 7010609525898806263864) (lf 16040960235) (lf 16040960235)) (lf 1144021517937393688)) (node (node (lf 59927477723179) (lf 1144027563506466894) (lf 59927477723179) (lf 59927477723179)) (node (lf 1941713) (lf 104465953177656) (lf 1941713) (lf 1941713)) (lf 16846315699) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855654) (lf 1062965522885083192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 9002857874867945439268) (lf 8120901717) (lf 8120901717)) (lf 3424537)) (node (node (lf 10671546515) (lf 102265856147496) (lf 10671546515) (lf 10671546515)) (node (lf 12953559227) (lf 114358739402766) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 6936777509209513541680) (lf 7852597349) (lf 7852597349)) (lf 3309929)) (node (node (lf 1384489) (lf 9371954895824997842998) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 101166076067876) (lf 1663171) (lf 1663171)) (node (lf 69826572574767) (lf 8781695117560772362300) (lf 69826572574767) (lf 69826572574767)) (lf 900812295390167080)) (node (node (lf 61026049810447) (lf 140752454746120) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 127556100358206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447) (lf 83570936971280))) (node (node (node (lf 110512261243017) (lf 6862945487022662680606) (lf 110512261243017) (lf 110512261243017)) (node (lf 66524816023607) (lf 93467615510536) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 6789194543922755797030) (lf 1007709) (lf 1007709)) (lf 3391797)) (node (node (lf 972861642219094152) (lf 12482723884) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576082975) (lf 1153035863346249742) (lf 34638576082975) (lf 34638576082975)) (node (lf 15369543845) (lf 1153024870511509552) (lf 15369543845) (lf 15369543845)) (lf 3473785)) (node (node (lf 57727649128457) (lf 9371900854828492554298) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 130853024677926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856946281) (lf 1153055660595642472) (lf 62129856946281) (lf 62129856946281)) (lf 102265520603182)) (node (node (lf 35737416605713) (lf 14966669354) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206735) (lf 17181769832) (lf 15101206735) (lf 15101206735)) (lf 2056315) (lf 12214255632))) (node (node (node (lf 113260302033030) (lf 7822257243650597011486) (lf 113260302033030) (lf 113260302033030)) (node (lf 105565532897432) (lf 8560027915313891016712) (lf 105565532897432) (lf 105565532897432)) (node (lf 778271) (lf 7674638261661448142890) (lf 778271) (lf 778271)) (lf 3227973)) (node (node (lf 10551960965571011592206) (lf 12482723886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 6493992585651732906004) (lf 140200551833759) (lf 140200551833759)) (node (lf 66528037642313) (lf 1153051258790969392) (lf 66528037642313) (lf 66528037642313)) (lf 13086605328)) (node (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906121) (lf 103365904662576) (lf 128107668906121) (lf 128107668906121)) (lf 141303419363505) (lf 102265521111098)) (node (node (lf 837769598262853778) (lf 2097363) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 7010528450110397169700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358985967) (lf 139646433427472)))) (node (node (node (node (lf 2483101701) (lf 10200924184) (lf 2483101701) (lf 2483101701)) (node (lf 7852204053) (lf 1004406082808283184) (lf 7852204053) (lf 7852204053)) (node (lf 2023641) (lf 8707664933691781955620) (lf 2023641) (lf 2023641)) (lf 3293443)) (node (node (lf 10268876947) (lf 139648580960286) (lf 10268876947) (lf 10268876947)) (node (lf 138001528610987) (lf 8707800026287440527368) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876163) (lf 8707718980185845383210) (lf 1876163) (lf 1876163)) (lf 3375457)) (node (node (lf 125355601207458) (lf 7822257256844736544822) (lf 125355601207458) (lf 125355601207458)) (node (lf 141300197744817) (lf 6936804515414115024916) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846282987) (lf 9003074058645175894072) (lf 16846282987) (lf 16846282987)) (lf 878301993499017246)) (node (node (lf 59927477723173) (lf 131955623329876) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 134152767569976) (lf 61028331806735) (lf 61028331806735)) (lf 66528306045013) (lf 1144037463741677664))) (node (node (node (lf 13356032135) (lf 9371846792941266337816) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 1062965523153518652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 8560172045895129923620) (lf 6510288921) (lf 6510288921)) (lf 3359007)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 134149948997646) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315693637) (lf 1153019372953288752) (lf 7315693637) (lf 7315693637)) (lf 3342703)) (node (node (lf 57727112241189) (lf 1144014369366933558) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 114360215797796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203907735787) (lf 1153035866970128452) (lf 140203907735787) (lf 140203907735787)) (lf 11275624488)) (node (node (lf 91277957943850287122137102) (lf 14161182740) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523123217) (lf 114362363281476) (lf 44535523123217) (lf 44535523123217)) (lf 17114783975) (lf 900806791724777488))) (node (node (node (lf 900812294652502150) (lf 819741997224280094) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120705081) (lf 103363220307976) (lf 8120705081) (lf 8120705081)) (node (lf 1007691) (lf 7010564480006927826982) (lf 1007691) (lf 1007691)) (lf 3506487)) (node (node (lf 1269787) (lf 14227767340) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 93468420816916) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047274535) (lf 7674728336952530599984) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 101716705222823) (lf 131953878499386) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874311) (lf 97867943788586) (lf 57729796874311) (lf 57729796874311)) (lf 62129856913457) (lf 13087211566)) (node (node (lf 62126769446953) (lf 14966734898) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 134156391448686) (lf 132506252353743) (lf 132506252353743)) (lf 17114816747) (lf 900825483422728208))) (node (node (node (lf 26939175854089) (lf 7379562407478526738462) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638710399027) (lf 7231889363602151653384) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826975) (lf 9002803834970951778346) (lf 1826975) (lf 1826975)) (lf 3457353)) (node (node (lf 86441664369572064459407374) (lf 13422362670) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 8707601874500905631764) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 8707691962986127622194) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 123158389325840)) (node (node (lf 1400875) (lf 113263120072776) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 127555160834096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419347121) (lf 12886237248)) (node (node (lf 8929061901273685835922) (lf 1004396186398179364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098997070630109380) (lf 8781415881189735350308) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140204578824383) (lf 7600770210677578252312)))) (node (node (node (node (lf 1105927) (lf 9371765728147973521432) (lf 1105927) (lf 1105927)) (node (lf 7852040213) (lf 1044951123838697520) (lf 7852040213) (lf 7852040213)) (node (lf 1728663) (lf 8560118002699601379364) (lf 1728663) (lf 1728663)) (lf 3326223)) (node (node (lf 1237015) (lf 864783491727212584) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1153052355618258952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 8560226092389193351210) (lf 1892515) (lf 1892515)) (lf 3490145)) (node (node (lf 30239724216359) (lf 9371783759039157452854) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 7010609506107596963860) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772246187) (lf 9002866895261339729980) (lf 15772246187) (lf 15772246187)) (lf 107212987891742)) (node (node (lf 61026184060971) (lf 15033368672) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929432590) (lf 114361826410556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443654372) (lf 1144046259834699888))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651826838) (lf 1071984268823871592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 9003074047650059616292) (lf 15101272277) (lf 15101272277)) (lf 3522847)) (node (node (lf 10330573028832560988180) (lf 131952670539816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 8781388847497343172622) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906709733) (lf 8707691961886615994416) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 57728185999399) (lf 900822188109135930) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369674949) (lf 134151425392676) (lf 15369674949) (lf 15369674949)) (node (lf 140203907735759) (lf 1153052359644790852) (lf 140203907735759) (lf 140203907735759)) (lf 113262784528428)) (node (node (lf 26941189365777) (lf 1004403881905946644) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192777) (lf 127557308317776) (lf 62128917192777) (lf 62128917192777)) (lf 66528440393833) (lf 864783491727163408))) (node (node (node (lf 25840603766799) (lf 86869472034846) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524816023593) (lf 130851011411976) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 1153024869840420902) (lf 2056403) (lf 2056403)) (lf 3375425)) (node (node (lf 1532059) (lf 983084) (lf 1532059) (lf 1532059)) (node (lf 106115691405471) (lf 103364025614356) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638257863) (lf 8707800048277673082928) (lf 15638257863) (lf 15638257863)) (lf 3408255)) (node (node (lf 97318121808009) (lf 7600959383852160712768) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 114360618450986) (lf 57729259970569) (lf 57729259970569)) (lf 62129722499121) (lf 1597486)) (node (node (lf 131954281685160) (lf 14966833214) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353737) (lf 6494001601647080685604) (lf 132506252353737) (lf 132506252353737)) (lf 1144052310303654074) (lf 113257751363600))) (node (node (node (lf 1225005488064806920) (lf 109961766567966) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 94902964506261946789871642) (lf 6789194527430081380360) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1585320401457348688) (lf 7010564482205951082538) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490127)) (node (node (lf 999903581552427150) (lf 1080980466318344238) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738222010417) (lf 6789167512429386874900) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789404841) (lf 7231970451485188653106) (lf 132506789404841) (lf 132506789404841)) (lf 1597456)) (node (node (lf 15704875170) (lf 131954818023496) (lf 15704875170) (lf 15704875170)) (node (lf 5302214667) (lf 17181311024) (lf 5302214667) (lf 5302214667)) (lf 132506789224625) (lf 13423108168)) (node (node (lf 7852204083) (lf 950360687451242532) (lf 7852204083) (lf 7852204083)) (node (lf 778329) (lf 6789194542823244169252) (lf 778329) (lf 778329)) (lf 9445881518900173848766) (lf 7084306412609045069848))))) (node (node (node (node (node (lf 1204359) (lf 819738698689396760) (lf 1204359) (lf 1204359)) (node (lf 7852154917) (lf 140752454975524) (lf 7852154917) (lf 7852154917)) (node (lf 974919) (lf 8560081973902582349860) (lf 974919) (lf 974919)) (lf 141303419248833)) (node (node (lf 10403094675) (lf 9371900839435329765406) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 1153018270757289992) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668568) (lf 1153022671085568042) (lf 140752589668568) (lf 140752589668568)) (lf 3391829)) (node (node (lf 1368227) (lf 15033172014) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 8707655917696434176020) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449976939) (lf 8707718984583891894322) (lf 7449976939) (lf 7449976939)) (lf 10939990040)) (node (node (lf 59926672416811) (lf 123159127523406) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663173) (lf 134152364916786) (lf 1663173) (lf 1663173)) (lf 16846332147) (lf 116561319755860))) (node (node (node (lf 9597689991) (lf 7379562404179991855128) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 140752455090226) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 7674692301558441803812) (lf 1777753) (lf 1777753)) (lf 3391763)) (node (node (lf 10671562903) (lf 8264961092519480180776) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026797) (lf 96766553096206) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 9003074050948594499626) (lf 1990819) (lf 1990819)) (lf 3178857)) (node (node (lf 127005875298439) (lf 9371900852629469298742) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 93469494558756) (lf 565315) (lf 565315)) (node (lf 131957302051044) (lf 8707800054874742849596) (lf 131957302051044) (lf 131957302051044)) (lf 819747502097350696)) (node (node (lf 34637770743847) (lf 139654083887216) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 17181409340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543) (lf 17047249022))) (node (node (node (lf 92919001325703) (lf 10201530392) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825655833) (lf 81372987424776) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 6789167522324991524902) (lf 14564270233) (lf 14564270233)) (lf 3326247)) (node (node (lf 101715094446217) (lf 376876) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576148527) (lf 6936768483318561112078) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676901) (lf 8707709976285125509168) (lf 15906676901) (lf 15906676901)) (lf 3408249)) (node (node (lf 57728185999397) (lf 8855392020763685584954) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 103365233573926) (lf 13490512007) (lf 13490512007)) (node (lf 1144046262788341966) (lf 8781713156148537688168) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 139651063988268)) (node (node (lf 35737416605737) (lf 14161313828) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716465226540187664) (lf 129757942218856) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 113643491687329514818043960) (lf 8053440528))) (node (node (node (lf 43433863667727) (lf 819742001653530654) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107875993) (lf 6789140484234552836104) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 6936768498711723900970) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 12617728148) (lf 1144014369366392878) (lf 12617728148) (lf 12617728148)) (node (lf 105015911309471) (lf 134150351650836) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 9003056039848619868208) (lf 1908841) (lf 1908841)) (lf 107212987154448)) (node (node (lf 101716705222793) (lf 8855365002464456196160) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 17181261866) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107185) (lf 1008913531129298998)) (node (node (lf 3959873587) (lf 15839518828) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 6567806592340562624548) (lf 1728659) (lf 1728659)) (lf 14093884494345342271550) (lf 16107044880)))) (node (node (node (node (lf 1597587) (lf 954846689523777560) (lf 1597587) (lf 1597587)) (node (lf 7852236857) (lf 1004406082405629994) (lf 7852236857) (lf 7852236857)) (node (lf 1777875) (lf 1153018272636338212) (lf 1777875) (lf 1777875)) (lf 1157564758318907584)) (node (node (lf 1677893651) (lf 131951999451166) (lf 1677893651) (lf 1677893651)) (node (lf 103916399583387) (lf 7674692286165279014920) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 8781496949281563050026) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 3020234789) (lf 983086) (lf 3020234789) (lf 3020234789)) (node (lf 141300197744829) (lf 8707664924895688933396) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846266603) (lf 9002857885863061717048) (lf 16846266603) (lf 16846266603)) (lf 107212987269150)) (node (node (lf 33538393350181) (lf 139651802185806) (lf 33538393350181) (lf 33538393350181)) (node (lf 1941701) (lf 107764488110136) (lf 1941701) (lf 1941701)) (lf 9224480056519836713138) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 7822320290746845429784) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 1071972722139840568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1153024869706203172) (lf 5973385241) (lf 5973385241)) (lf 3473689)) (node (node (lf 10671546503) (lf 9371783751342576058408) (lf 10671546503) (lf 10671546503)) (node (lf 12886450362) (lf 127552879132686) (lf 12886450362) (lf 12886450362)) (node (lf 7047258181) (lf 7010564485504485965872) (lf 7047258181) (lf 7047258181)) (lf 3342697)) (node (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 103365099356196) (lf 1613893) (lf 1613893)) (node (lf 62129856700463) (lf 1153051259596275772) (lf 62129856700463) (lf 62129856700463)) (lf 1008898686447255592)) (node (node (lf 61027123585063) (lf 950349690858405902) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 129755123646526) (lf 1712209) (lf 1712209)) (lf 8523800631) (lf 10200743952))) (node (node (node (lf 92369178402950) (lf 7084306415907579953182) (lf 92369178402950) (lf 92369178402950)) (node (lf 66524279136281) (lf 96766150443016) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 6936768496512700645414) (lf 761883) (lf 761883)) (lf 3359031)) (node (node (lf 972878684850667668) (lf 12885426220) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216705583) (lf 1153055654555844622) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041038983332) (lf 8707718983484380266544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506553)) (node (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 134151559610406) (lf 1646665) (lf 1646665)) (lf 62129856946257) (lf 116559171977262)) (node (node (lf 62126769446957) (lf 14161412144) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 130857722298476) (lf 16174948559) (lf 16174948559)) (lf 8523833451) (lf 900822184887795728))) (node (node (node (lf 13825597574) (lf 8264979101420431556638) (lf 13825597574) (lf 13825597574)) (node (lf 864792845495894168) (lf 6494001586253917896712) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843423) (lf 8560081977201117233194) (lf 1843423) (lf 1843423)) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 927847081589604398) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1144019871287689398) (lf 6567779561946705330196) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 66528037642281) (lf 1153055656837546032) (lf 66528037642281) (lf 66528037642281)) (lf 107214597963792)) (node (node (lf 8560118009301034123428) (lf 131954281152576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 104465416306736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419347177) (lf 12483584058)) (node (node (lf 1089973376620322978) (lf 2097247) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 7674611236765148987428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358985919) (lf 17046683664)))) (node (node (node (node (lf 4630585349) (lf 1143997876691910680) (lf 4630585349) (lf 4630585349)) (node (lf 4093943829) (lf 950367285326413872) (lf 4093943829) (lf 4093943829)) (node (lf 1777815) (lf 9002812838871671652388) (lf 1777815) (lf 1777815)) (lf 3514795)) (node (node (lf 14295408787) (lf 11274649640) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 1153035862943596552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 7674728333653995716650) (lf 1876131) (lf 1876131)) (lf 3408225)) (node (node (lf 125355601207458) (lf 8264979114614571089974) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115557171377) (lf 8707691946493453205524) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040943819) (lf 1153051259327840312) (lf 16040943819) (lf 16040943819)) (lf 900827138461597726)) (node (node (lf 26941189349415) (lf 14228062292) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 17181376568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121131109) (lf 131954482544752))) (node (node (node (lf 7305658333200028598407) (lf 113259898847256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925158) (lf 1062965523690389572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 8560226089090658467876) (lf 8120901705) (lf 8120901705)) (lf 3440927)) (node (node (lf 31337759285257) (lf 9371810772940340330536) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 17181032462) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693605) (lf 6936804530807277813808) (lf 7315693605) (lf 7315693605)) (lf 3375473)) (node (node (lf 31339370061863) (lf 139650191573046) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910645915652) (lf 127554355527716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507192090831) (lf 8707908145663846449220) (lf 132507192090831) (lf 132507192090831)) (lf 13087604776)) (node (node (lf 1450033) (lf 14966489108) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 129755526299716) (lf 62128917192783) (lf 62128917192783)) (lf 17114783927) (lf 1080950779503951888))) (node (node (node (lf 109962438312073) (lf 837756396002197534) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825541145) (lf 104462731952136) (lf 3825541145) (lf 3825541145)) (node (lf 614427) (lf 6936804525309719674918) (lf 614427) (lf 614427)) (lf 3359035)) (node (node (lf 3959676955) (lf 15033172012) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 96766955749396) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449927719) (lf 8560172052492199690288) (lf 7449927719) (lf 7449927719)) (lf 3416479)) (node (node (lf 97318121824393) (lf 12483231802) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 101166478721066) (lf 57729259986953) (lf 57729259986953)) (lf 62129856716849) (lf 376867)) (node (node (lf 62126769446929) (lf 14161510460) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206729) (lf 17181818990) (lf 15101206729) (lf 15101206729)) (lf 17114816699) (lf 927847081589604368))) (node (node (node (lf 44531361898505) (lf 7600923336363444011038) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638710399019) (lf 7674611221371986198536) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 1153018273038991402) (lf 1843297) (lf 1843297)) (lf 3359055)) (node (node (lf 999886538786652302) (lf 1144024264971190318) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356260921) (lf 9002749779680795328532) (lf 35738356260921) (lf 35738356260921)) (node (lf 108807751456828358694338600) (lf 9002839868166017318962) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 131954482479120)) (node (node (lf 32438747504683) (lf 116561655005256) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769480) (lf 129754184122416) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057660081) (lf 13087801408)) (node (node (lf 4094107699) (lf 1004399484933111844) (lf 4094107699) (lf 4094107699)) (node (lf 972894631594852500) (lf 9002776810074652622884) (lf 972894631594852500) (lf 972894631594852500)) (lf 9445881521099734106334) (lf 711652312061558808)))) (node (node (node (node (lf 1006706695) (lf 7822257240352062128152) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950966112276) (lf 1044957720908464176) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2023647) (lf 8707691955289546227748) (lf 2023647) (lf 2023647)) (lf 3375377)) (node (node (lf 2080579607) (lf 900812289283047464) (lf 2080579607) (lf 2080579607)) (node (lf 9224218816401005428890) (lf 1153055654153191432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990891) (lf 8707800044979138199594) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 88859811120685952419553314) (lf 864791192066850870) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 869299194305118384) (lf 9002857866071852417044) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 1153025970828460092) (lf 1941613) (lf 1941613)) (lf 10940039198)) (node (node (lf 34637904994343) (lf 1144037459111116896) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 127555966140476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443654356) (lf 1335416))) (node (node (node (lf 40134926016521) (lf 9371900836136794882072) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653868811560468630) (lf 140753059438696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1153051257985663012) (lf 14564368585) (lf 14564368585)) (lf 3178789)) (node (node (lf 84628054252196339615170568) (lf 9372026945722454507560) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956087) (lf 6936741461720796839950) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443580645) (lf 1153022671488221232) (lf 16443580645) (lf 16443580645)) (lf 3506545)) (node (node (lf 57727112241161) (lf 109963645616186) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276696404162) (lf 17181212708) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9372026984762366017742) (lf 8707908152260916215888) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 131954482479148)) (node (node (lf 35737416622121) (lf 1062965520469164052) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 129756331606096) (lf 53331750363153) (lf 53331750363153)) (lf 66528306077753) (lf 11274616848))) (node (node (node (lf 43432789811215) (lf 10603577374) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524816023577) (lf 134149546344456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 1153029267886997542) (lf 1728667) (lf 1728667)) (lf 3440961)) (node (node (lf 12550660251) (lf 139646433427500) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 104463537258516) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638257831) (lf 8781587024572645507120) (lf 15638257831) (lf 15638257831)) (lf 3441023)) (node (node (lf 128104984289445) (lf 7822320312737077985344) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 127554758180906) (lf 57729796874249) (lf 57729796874249)) (lf 62129454063665) (lf 139648916504622)) (node (node (lf 16107577512) (lf 13959323728) (lf 16107577512) (lf 16107577512)) (node (lf 696403) (lf 6789149506826970382372) (lf 696403) (lf 696403)) (lf 2089087) (lf 13825064976))) (node (node (node (lf 1225023082331250702) (lf 9371846796239801221150) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 94905178124558541550665770) (lf 6936768480020026228744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457315920) (lf 8707664936990316838954) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539279)) (node (node (lf 303139) (lf 116556286296110) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 8707628896098669903892) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132506789159081) (lf 8560136024794692288562) (lf 132506789159081) (lf 132506789159081)) (lf 139651063988240)) (node (node (lf 128655344099490) (lf 13422755912) (lf 128655344099490) (lf 128655344099490)) (node (lf 1695947) (lf 101167015591986) (lf 1695947) (lf 1695947)) (lf 141303419117745) (lf 13422362691)) (node (node (lf 4094058533) (lf 1004403882979688484) (lf 4094058533) (lf 4094058533)) (node (lf 729159) (lf 6936768495413189017636) (lf 729159) (lf 729159)) (lf 9408965512754617893054) (lf 756688308335345688))))) (node (node (node (node (node (lf 1335431) (lf 864774695634190360) (lf 1335431) (lf 1335431)) (node (lf 7852154901) (lf 1004399485067329574) (lf 7852154901) (lf 7852154901)) (node (lf 581655) (lf 8707655926492527198244) (lf 581655) (lf 581655)) (lf 141304291786976)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (node (lf 138001528627387) (lf 6936777487219280986120) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589668560) (lf 7674692304856976687146) (lf 140752589668560) (lf 140752589668560)) (lf 3539285)) (node (node (lf 1400995) (lf 131949449314350) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 9002803822876323872788) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315742763) (lf 9003074055346641010738) (lf 7315742763) (lf 7315742763)) (lf 13087473688)) (node (node (lf 33538124898341) (lf 131955220676686) (lf 33538124898341) (lf 33538124898341)) (node (lf 1941707) (lf 17181327410) (lf 1941707) (lf 1941707)) (lf 16443662515) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 7600923333064909127704) (lf 10134560903) (lf 10134560903)) (node (lf 34638307680295) (lf 855785089840693304) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 8560136017098110894116) (lf 6510288981) (lf 6510288981)) (lf 3375385)) (node (node (lf 10268893319) (lf 9371765736944066543656) (lf 10268893319) (lf 10268893319)) (node (lf 4094124077) (lf 101164599672846) (lf 4094124077) (lf 4094124077)) (node (lf 8929278100447367282850) (lf 1153051258388316202) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625)) (node (node (lf 819747502366670982) (lf 1008906380142968886) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 96768029491236) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 8781587031169715273788) (lf 1957999) (lf 1957999)) (lf 878301994170105896)) (node (node (lf 25841409253391) (lf 17046683768) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 107764890763326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121147507) (lf 711652306021711888))) (node (node (node (lf 110511187370119) (lf 1143997876692516888) (lf 110511187370119) (lf 110511187370119)) (node (lf 8120639543) (lf 90169080578056) (lf 8120639543) (lf 8120639543)) (node (lf 778333) (lf 6936741474914936373286) (lf 778333) (lf 778333)) (lf 3522863)) (node (node (lf 119309428007049) (lf 12214255660) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576148511) (lf 8781496933888400261134) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547845) (lf 8781496952580097933360) (lf 16443547845) (lf 16443547845)) (lf 3424633)) (node (node (lf 57727112224777) (lf 954865383637680186) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 104464745218086) (lf 15503843527) (lf 15503843527)) (node (lf 1144045712696983758) (lf 1153051262549065832) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 100066497314862)) (node (node (lf 26941055115281) (lf 14966620196) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396716473473078722576) (lf 130857453863016) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 13872496543862660726840) (lf 376848))) (node (node (node (lf 81605370723237347941498886) (lf 100066161770526) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106115288604825) (lf 6936714436824497684488) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 7010555475006696325162) (lf 778319) (lf 778319)) (lf 3178821)) (node (node (lf 1302559) (lf 900822184887795758) (lf 1302559) (lf 1302559)) (node (lf 140200551866551) (lf 17181081620) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500755017) (lf 8781713125362212110384) (lf 66527500755017) (lf 66527500755017)) (lf 92369915805712)) (node (node (lf 128105521225897) (lf 113262583201856) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035269) (lf 97868346441776) (lf 128107132035269) (lf 128107132035269)) (lf 141303419363561) (lf 12215148598)) (node (node (lf 63225610002451) (lf 16376291444) (lf 63225610002451) (lf 63225610002451)) (node (lf 1744981) (lf 6789167521225479897124) (lf 1744981) (lf 1744981)) (lf 115457101795695841518534718) (lf 1144046255204073488)))) (node (node (node (node (lf 106663500726406) (lf 1008889885857529880) (lf 106663500726406) (lf 106663500726406)) (node (lf 3825508373) (lf 1004403883784994864) (lf 3825508373) (lf 3825508373)) (node (lf 1827033) (lf 6789203550022498926628) (lf 1827033) (lf 1827033)) (lf 141303352131776)) (node (node (lf 1677893637) (lf 10604183582) (lf 1677893637) (lf 1677893637)) (node (lf 138001394393259) (lf 8560136001704948105224) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 9002857878166480322602) (lf 1925349) (lf 1925349)) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 139646433427502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691389105) (lf 9002812830075578630164) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906726091) (lf 1153024871048380472) (lf 15906726091) (lf 15906726091)) (lf 107212987285534)) (node (node (lf 59926672416805) (lf 1008922872817385556) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756332376260) (lf 127555697705016) (lf 129756332376260) (lf 129756332376260)) (lf 2007157) (lf 15033172035))) (node (node (node (lf 11208351879) (lf 900803496411463704) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 1099000916973879352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 8707718976887310499876) (lf 6510288969) (lf 6510288969)) (lf 3490073)) (node (node (lf 12282224791) (lf 7379562412976084877352) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 129751902421006) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8707664940288851722288) (lf 7047258149) (lf 7047258149)) (lf 3244397)) (node (node (lf 31338833174565) (lf 9372026953419035902006) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565910847266882) (lf 104464611000356) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 69826438094895) (lf 1153055657642852412) (lf 69826438094895) (lf 69826438094895)) (lf 1008913530189774888)) (node (node (lf 61026049777679) (lf 950362884998135822) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 134153170223166) (lf 53331750412361) (lf 53331750412361)) (lf 17114783987) (lf 819741997224149008))) (node (node (node (lf 109961364447366) (lf 9371702681051725103134) (lf 109961364447366) (lf 109961364447366)) (node (lf 4362543145) (lf 97865662087176) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 8560081975002093977638) (lf 680011) (lf 680011)) (lf 3408183)) (node (node (lf 972878684850667656) (lf 13422362668) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823216705567) (lf 90169885884436) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449944167) (lf 9002866888664269963312) (lf 7449944167) (lf 7449944167)) (lf 3539321)) (node (node (lf 101716168335525) (lf 9371954898024021098554) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 17181229094) (lf 57729259987013) (lf 57729259987013)) (lf 62129856946225) (lf 116561319460910)) (node (node (lf 62125695672337) (lf 14966718512) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 134156257230956) (lf 123709085573321) (lf 123709085573321)) (lf 8523833403) (lf 954865381221548048))) (node (node (node (lf 13825720463) (lf 837756400163045406) (lf 13825720463) (lf 13825720463)) (node (lf 105565532782744) (lf 8560036922513145774088) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827023) (lf 8707655929791062081578) (lf 1827023) (lf 1827023)) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 12885426222) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287656606) (lf 6789140490831622602772) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 66527500509225) (lf 6936804531906789441586) (lf 66527500509225) (lf 66527500509225)) (lf 107215269134352)) (node (node (lf 8560081976655523119240) (lf 12885884992) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 107763951239216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057856689) (lf 13087752250)) (node (node (lf 1089971177395601554) (lf 2097375) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974708232082422267924) (lf 8560054952304818077732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141304358953151) (lf 711652307095502872)))) (node (node (node (node (lf 4630683653) (lf 819738703118647320) (lf 4630683653) (lf 4630683653)) (node (lf 7852236837) (lf 950373882396278832) (lf 7852236837) (lf 7852236837)) (node (lf 1728711) (lf 1153019372147982372) (lf 1728711) (lf 1728711)) (lf 3547567)) (node (node (lf 14295441557) (lf 819747494782418984) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029098) (lf 8707908112678497615880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 8560172049193664806954) (lf 1925351) (lf 1925351)) (lf 3440993)) (node (node (lf 15302172834) (lf 837769594302578742) (lf 15302172834) (lf 15302172834)) (node (lf 141300197728441) (lf 9002839851673342902292) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1153055657374416952) (lf 16040943787) (lf 16040943787)) (lf 1008913529518686238)) (node (node (lf 34637904994347) (lf 139652204838996) (lf 34637904994347) (lf 34637904994347)) (node (lf 100948774286038799349235726) (lf 104466221613116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121131093) (lf 16107462768))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 140752455237700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 8707800041680603316260) (lf 5973286937) (lf 5973286937)) (lf 3473695)) (node (node (lf 10330428896601853558792) (lf 109962437656616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 7674584203072756809742) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852564549) (lf 7010591507102250238000) (lf 7852564549) (lf 7852564549)) (lf 3441009)) (node (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295834821) (lf 129753378816036) (lf 14295834821) (lf 14295834821)) (node (lf 140203907735783) (lf 9003074065242245660740) (lf 140203907735783) (lf 140203907735783)) (lf 13086605356)) (node (node (lf 26941189365801) (lf 950349691261059092) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412305) (lf 134153572876356) (lf 53331750412305) (lf 53331750412305)) (lf 16577781943) (lf 86869471903760))) (node (node (node (lf 2885804043) (lf 864777994169073694) (lf 2885804043) (lf 2885804043)) (node (lf 8120639529) (lf 114358336749576) (lf 8120639529) (lf 8120639529)) (node (lf 1007643) (lf 8560118003799113007142) (lf 1007643) (lf 1007643)) (lf 3391803)) (node (node (lf 1302683) (lf 16107044908) (lf 1302683) (lf 1302683)) (node (lf 69823216607263) (lf 97866467393556) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040927463) (lf 1153029268558086192) (lf 16040927463) (lf 16040927463)) (lf 3359103)) (node (node (lf 128104447402121) (lf 1144016568390189114) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 103365502009386) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695761) (lf 1335342)) (node (node (lf 132504104607913) (lf 14966816828) (lf 132504104607913) (lf 132504104607913)) (node (lf 16174948553) (lf 17181868148) (lf 16174948553) (lf 16174948553)) (lf 16846315707) (lf 12885426192))) (node (node (node (lf 44533509398543) (lf 105563719991326) (lf 44533509398543) (lf 44533509398543)) (node (lf 33539064487979) (lf 8560054936911655288840) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517712) (lf 6789203553321033809962) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440975)) (node (node (lf 999903581552459926) (lf 113257751363630) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356260913) (lf 1153011674492731412) (lf 35738356260913) (lf 35738356260913)) (node (lf 108807751488355205487591464) (lf 1153022671622438962) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 13087211536)) (node (node (lf 25841543503883) (lf 123158724870216) (lf 25841543503883) (lf 25841543503883)) (node (lf 8560262142083443753096) (lf 130853695766576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419314385) (lf 109964249989192)) (node (node (lf 3825623077) (lf 950357388916310052) (lf 3825623077) (lf 3825623077)) (node (lf 1098997070630109332) (lf 1153014974101405732) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445881521099733975230) (lf 86871619387416)))) (node (node (node (node (lf 2617319431) (lf 8264979098121896673304) (lf 2617319431) (lf 2617319431)) (node (lf 11363716797751540088852) (lf 1062965522348212272) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 2023623) (lf 9002839860469435924516) (lf 2023623) (lf 2023623)) (lf 3440913)) (node (node (lf 3691192343) (lf 92367030173736) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 90169483231246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1153035865225297962) (lf 1925315) (lf 1925315)) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 105565330604086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 9003074038853966594068) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1639371844329701420) (lf 7674728343549600366652) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 13087522846)) (node (node (lf 26941189316623) (lf 139653010145376) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 129754989428796) (lf 131405666967695) (lf 131405666967695)) (lf 134706416615636) (lf 1597560))) (node (node (node (lf 40134926082057) (lf 1008889887468552216) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515577) (lf 1099008065611399276) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 1153055656032239652) (lf 14564368537) (lf 14564368537)) (lf 3326245)) (node (node (lf 10330573028832560988168) (lf 11275272232) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356146207) (lf 7674611224670521081870) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638241477) (lf 7231970450385677025328) (lf 15638241477) (lf 15638241477)) (lf 3539313)) (node (node (lf 31339370061861) (lf 7822347331036307374138) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 93469628776486) (lf 1630279) (lf 1630279)) (node (lf 1144046262788374758) (lf 8781695128555888640080) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 13087211564)) (node (node (lf 35737416622097) (lf 1098959680724262932) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843385361) (lf 130855843250256) (lf 62127843385361) (lf 62127843385361)) (lf 13872496543863466164312) (lf 8053424144))) (node (node (node (lf 43433863553039) (lf 6863008537417445982238) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524279021593) (lf 17180983304) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056347) (lf 1153049059096592422) (lf 2056347) (lf 2056347)) (lf 3473729)) (node (node (lf 1269909) (lf 17046683692) (lf 1269909) (lf 1269909)) (node (lf 106115691372703) (lf 107762072190996) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 1153035865627951152) (lf 16040911047) (lf 16040911047)) (lf 3473791)) (node (node (lf 101716168319113) (lf 8855337980866691924032) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 129753781469226) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13577312605488242360368) (lf 139651063988270)) (node (node (lf 16107700401) (lf 14161674320) (lf 16107700401) (lf 16107700401)) (node (lf 1745107) (lf 6936723459416915230756) (lf 1745107) (lf 1745107)) (lf 14093884496544902529118) (lf 14227767312))) (node (node (node (lf 10035389090457605750792) (lf 927828392710619166) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 94905178124558541550665754) (lf 7231916385199915925512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441489) (lf 6936804527508742930474) (lf 141302345441489) (lf 141302345441489)) (lf 3244369)) (node (node (lf 319523) (lf 14227767342) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 9002776801278559600660) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1080992019110461640) (lf 8707709977384637136946) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 878288798956634136)) (node (node (lf 128655344099490) (lf 1144024264971583560) (lf 128655344099490) (lf 128655344099490)) (node (lf 1925323) (lf 103366038880306) (lf 1925323) (lf 1925323)) (lf 8892402629997261095088) (lf 13423370312)) (node (node (lf 4094058517) (lf 1004406082002976804) (lf 4094058517) (lf 4094058517)) (node (lf 974937) (lf 7010555471708161441828) (lf 974937) (lf 974937)) (lf 141304358904033) (lf 9371702677753190219800))))) (node (node (node (node (node (lf 1597575) (lf 900803493190025240) (lf 1597575) (lf 1597575)) (node (lf 4094107685) (lf 1004403883113906214) (lf 4094107685) (lf 4094107685)) (node (lf 974871) (lf 8781442902787499622436) (lf 974871) (lf 974871)) (lf 141304291786944)) (node (node (lf 12013756563) (lf 9371954882630858309662) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 9002812823478508863496) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 8560136020396645777450) (lf 843877) (lf 843877)) (lf 3359063)) (node (node (lf 1466531) (lf 16107044910) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 6789203541226405904404) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960491) (lf 1153055656971763762) (lf 7449960491) (lf 7449960491)) (lf 1144003925751349272)) (node (node (lf 59926403964965) (lf 13825409102) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712325) (lf 103366441533496) (lf 1712325) (lf 1712325)) (lf 16577880243) (lf 14228676692))) (node (node (node (lf 11208302727) (lf 864774699392434200) (lf 11208302727) (lf 11208302727)) (node (lf 93694038668630720082395158) (lf 1044951124375568440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 8707709969688055742500) (lf 5973385289) (lf 5973385289)) (lf 3408153)) (node (node (lf 12282175639) (lf 7084387486198430908456) (lf 12282175639) (lf 12282175639)) (node (lf 4362575917) (lf 104463134605326) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 6789203556619568693296) (lf 7315726437) (lf 7315726437)) (lf 3228009)) (node (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 97867541135396) (lf 1630403) (lf 1630403)) (node (lf 69826572574799) (lf 1153035866433257532) (lf 69826572574799) (lf 69826572574799)) (lf 837761900606865448)) (node (node (lf 61026049810471) (lf 1062965519663857672) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 114361960628286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523817079) (lf 864774695634010128))) (node (node (node (lf 110512261111943) (lf 139648178307096) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737953558553) (lf 91268592222216) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 6567833615037838524454) (lf 761931) (lf 761931)) (lf 3375413)) (node (node (lf 828746454143238280) (lf 102262634922028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705591) (lf 8781505941087655018510) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443547813) (lf 9002857881465015205936) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 57728186064937) (lf 116560715481146) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 129753513033766) (lf 13893165191) (lf 13893165191)) (node (lf 1974385) (lf 1153052362060709992) (lf 1974385) (lf 1974385)) (lf 107214597963822)) (node (node (lf 62125695672361) (lf 14161362986) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448521) (lf 134155988795496) (lf 14027448521) (lf 14027448521)) (lf 13872496542763149099064) (lf 139646432821264))) (node (node (node (lf 10604372102) (lf 9371765731446508404766) (lf 10604372102) (lf 10604372102)) (node (lf 105565532897448) (lf 7231862342004387381256) (lf 105565532897448) (lf 105565532897448)) (node (lf 1040479) (lf 7231916403891613597738) (lf 1040479) (lf 1040479)) (lf 3195205)) (node (node (lf 34636696838159) (lf 102262634922030) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866527) (lf 6272631656766815633428) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500738633) (lf 9003074054247129382960) (lf 66527500738633) (lf 66527500738633)) (lf 13086588944)) (node (node (lf 128105521160329) (lf 116561118134336) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 101166881374256) (lf 128107132035209) (lf 128107132035209)) (lf 141303419363537) (lf 13087719478)) (node (node (lf 133603213631667) (lf 2097235) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 6936741473815424745508) (lf 64327135043605) (lf 64327135043605)) (lf 141304358985975) (lf 983056)))) (node (node (node (node (lf 1409359877) (lf 83570937151512) (lf 1409359877) (lf 1409359877)) (node (lf 7852204069) (lf 950362887279837232) (lf 7852204069) (lf 7852204069)) (node (lf 1777863) (lf 6936777502612443775012) (lf 1777863) (lf 1777863)) (lf 3162371)) (node (node (lf 5704458261) (lf 1144001175227400222) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 8707745983091911983112) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 1153024870108856362) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 11275640994) (lf 17046683694) (lf 11275640994) (lf 11275640994)) (node (lf 141300197744825) (lf 1153019371074240532) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906726059) (lf 1153025970560024632) (lf 15906726059) (lf 15906726059)) (lf 819744752982736926)) (node (node (lf 59927477755949) (lf 123159530176596) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 129754720993336) (lf 1695823) (lf 1695823)) (lf 66528306159701) (lf 15033983072))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 950373883201585212) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 7674728330355460833316) (lf 8120967257) (lf 8120967257)) (lf 3522841)) (node (node (lf 12282159239) (lf 864783495485456424) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 130851414065166) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852630117) (lf 9002812845468741419056) (lf 7852630117) (lf 7852630117)) (lf 3309933)) (node (node (lf 22542605918217) (lf 12214796342) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 107763145932836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110620845065368920025317422) (lf 8707800059272789360708) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 92369916461096)) (node (node (lf 91277957943850287122169870) (lf 1062965520066510862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 17181425726) (lf 62127843434569) (lf 62127843434569)) (lf 16577880247) (lf 864777994168942608))) (node (node (node (lf 109962438189190) (lf 10603560990) (lf 109962438189190) (lf 109962438189190)) (node (lf 4362543129) (lf 101164197019656) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 6936777503711955402790) (lf 1007699) (lf 1007699)) (lf 3424567)) (node (node (lf 972878684850651272) (lf 13825065004) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638307647519) (lf 91269397528596) (lf 34638307647519) (lf 34638307647519)) (node (lf 7986815079) (lf 1153025970023153712) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 92919941079177) (lf 1080966173204283450) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 96768432144426) (lf 40136939708425) (lf 40136939708425)) (lf 62129856913489) (lf 131954482479150)) (node (node (lf 35737416572945) (lf 14161428530) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595529) (lf 17181802604) (lf 132505178595529) (lf 132505178595529)) (lf 17114816755) (lf 12482723856))) (node (node (node (lf 113260302033030) (lf 102265185058846) (lf 113260302033030) (lf 113260302033030)) (node (lf 1531963) (lf 1153012773199069192) (lf 1531963) (lf 1531963)) (node (lf 2089183) (lf 8781442906086034505770) (lf 2089183) (lf 2089183)) (lf 3424585)) (node (node (lf 10551960982613777367054) (lf 109959216431150) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019321196298398) (lf 6936714443421567451156) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108807751488355205487820840) (lf 7010591508201761865778) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 109964249595920)) (node (node (lf 8560118009301034107016) (lf 139650862661696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560226109437932765320) (lf 114361021104176) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419347153) (lf 1080971125838446656)) (node (node (lf 1089973376418857106) (lf 1004393987374891044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 8707628904894762926116) (lf 134704470204565) (lf 134704470204565)) (lf 141304358887615) (lf 7379409281792660979736)))) (node (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 7852236821) (lf 1004417077924724784) (lf 7852236821) (lf 7852236821)) (node (lf 2023635) (lf 6936804524210208047140) (lf 2023635) (lf 2023635)) (lf 3326217)) (node (node (lf 116558434312338) (lf 837761893560336424) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227824150620029082) (lf 1153051256106614792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1153029268155433002) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 1153022669609173012) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846250155) (lf 8707718990081450033212) (lf 16846250155) (lf 16846250155)) (lf 1080971123556745246)) (node (node (lf 26941189349391) (lf 131956428636256) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 107764756545596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134706416615636) (lf 16107724912))) (node (node (node (lf 22541666230281) (lf 954846691940007960) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076626847213796245654) (lf 1062977069569114216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 1153035864822644772) (lf 8120901657) (lf 8120901657)) (lf 3490079)) (node (node (lf 10330573011789929414664) (lf 123156577386536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 8560027918612425900046) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778560549) (lf 8560118009296671146032) (lf 6778560549) (lf 6778560549)) (lf 3457393)) (node (node (lf 57727649128487) (lf 7822320309438543102010) (lf 57727649128487) (lf 57727649128487)) (node (lf 15369576645) (lf 130852890460196) (lf 15369576645) (lf 15369576645)) (node (lf 132507192058063) (lf 1153051260133146692) (lf 132507192058063) (lf 132507192058063)) (lf 107214597963820)) (node (node (lf 35737416622125) (lf 1004392886789505044) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434513) (lf 17181474884) (lf 62127843434513) (lf 62127843434513)) (lf 1144050111280365750) (lf 10603446288))) (node (node (node (lf 1171471) (lf 900806791724908574) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 129751499767816) (lf 8120639513) (lf 8120639513)) (node (lf 1827019) (lf 8707691956389057855526) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 1269907) (lf 1144046255204073516) (lf 1269907) (lf 1269907)) (node (lf 106115691405495) (lf 101165002326036) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577798375) (lf 8560226095687728234544) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 101716705222821) (lf 139650460008506) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 107763548586026) (lf 44535120437257) (lf 44535120437257)) (lf 62129722695729) (lf 548910)) (node (node (lf 12886352040) (lf 12751364158) (lf 12886352040) (lf 12886352040)) (node (lf 16175079633) (lf 6272640672762163413028) (lf 16175079633) (lf 16175079633)) (lf 16846250171) (lf 13422362640))) (node (node (node (lf 44533509398537) (lf 900806794946347038) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638576115755) (lf 1153014972222357512) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348696) (lf 6936777505910978658346) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457359)) (node (node (lf 999903581552459918) (lf 13825065006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356228145) (lf 6494019607249497178132) (lf 35738356228145) (lf 35738356228145)) (node (lf 108807751488355205353373736) (lf 7010609522600271380530) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 1335312)) (node (node (lf 12483649698) (lf 1080973869785677896) (lf 12483649698) (lf 12483649698)) (node (lf 7181295691) (lf 134152230699056) (lf 7181295691) (lf 7181295691)) (lf 141303419314353) (lf 13422362659)) (node (node (lf 3825623061) (lf 1004400584444756004) (lf 3825623061) (lf 3825623061)) (node (lf 1098995421161226388) (lf 6567833613938326896676) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099197104318) (lf 9371657641756916432920)))) (node (node (node (node (lf 4764803079) (lf 837753101628162072) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 1071972721602969648) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 1153022670682914852) (lf 2023575) (lf 2023575)) (lf 3457297)) (node (node (lf 3691241495) (lf 1144006672784932904) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 91268994875406) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 8707908131370195288106) (lf 1925283) (lf 1925283)) (lf 3195235)) (node (node (lf 88859811120682653817520134) (lf 109963377180726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151792) (lf 1153055654958497812) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175177963) (lf 8560172059089269456956) (lf 16175177963) (lf 16175177963)) (lf 1144021518340046878)) (node (node (lf 61026184060967) (lf 16107110512) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 130854501072956) (lf 131405532684431) (lf 131405532684431)) (lf 134706416615636) (lf 139651063988344))) (node (node (node (lf 79791760605864921497911300) (lf 123155503644696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362543159) (lf 1099009165123027054) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 6494019617145101828134) (lf 15101272265) (lf 15101272265)) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 139649252048936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956079) (lf 8560054940210190172174) (lf 69823350956079) (lf 69823350956079)) (node (lf 15638241445) (lf 7674692308155511570480) (lf 15638241445) (lf 15638241445)) (lf 3252619)) (node (node (lf 26940786647049) (lf 113262180548666) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 96768163708966) (lf 5302198343) (lf 5302198343)) (node (lf 1080995317913796814) (lf 1153049061915164752) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1335340)) (node (node (lf 62126769446959) (lf 1099000914557960212) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 134154378182736) (lf 62128917192721) (lf 62128917192721)) (lf 13872496543863466164280) (lf 360464))) (node (node (node (lf 25840603750411) (lf 7822239229252087496734) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288719529) (lf 6125057697579801018376) (lf 106115288719529) (lf 106115288719529)) (node (lf 1126021966727823514) (lf 6567833617236861780010) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3506497)) (node (node (lf 1548443) (lf 954863182198259758) (lf 1548443) (lf 1548443)) (node (lf 140200686117047) (lf 127553281785876) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911015) (lf 8707908134668730171440) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 128105521160357) (lf 900825486644019264) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 130853293113386) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507192107241) (lf 837769597188259894)) (node (node (lf 131954281685160) (lf 14966980688) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728707) (lf 8560036937906308562980) (lf 1728707) (lf 1728707)) (lf 14093884496544902398014) (lf 15033171984))) (node (node (node (lf 82814444134824463330082835) (lf 113260301500446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105016045559987) (lf 7674638242969750470664) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153045214564909264) (lf 8707691958588081111082) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293521)) (node (node (lf 352291) (lf 1144030862041055278) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 6567833605142233874452) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992019110232232) (lf 9002857882564526833714) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 900827138058944536)) (node (node (lf 26941055131685) (lf 139651399532616) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 104465550524466) (lf 15772278987) (lf 15772278987)) (lf 9445818464107209818288) (lf 1144024269602144328)) (node (node (lf 7852236851) (lf 1098994318561935396) (lf 7852236851) (lf 7852236851)) (node (lf 729111) (lf 7231916400593078714404) (lf 729111) (lf 729111)) (lf 141304358904001) (lf 10200907800))))))
set_option maxRecDepth 524288 in
private def p21278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x396a318c4690606196432d86d70d8e18c436280eb080e171273bc33f06bd1846339861a8003000434786109bd711a46f54d95820a365273ac09b017139ce01b80bc9aa311a41698d509cbf11bc72f4e67818e032405382669c530d047144da78aea18aa331ce670d91188633186208ce71b5c33940bf820a369a05ac0bf07fe02d2317c62f08ca0e5c331867a9ce3192c32c4e6f817239b6314865a87e30f741f84dc787ba371a735c4ed086600ec19f83b106bd39a633083049ccf157435bc6b90d6d390e2d98e431c3519163318644845b04641164d6b879e35aa6e6c4691b993776159809b05fe372c6ee4e1988d206f402c8e190601390e2e982e501b6390a732c2cd1ac7119c6b14dc3886e370a700ce010b8137a62338de88d3310bc34c4dc3817236fc2e0423385ae11ac3008dc2846308c420f82329c7338e42de4d639ac603aa731c0951cc3029c21e80ca9bdb11c46f64e5f85ca370a72ec5a7056a37a272dc0eb1cb3372c1814e57873a01b272acdc90601380627a86c29b3b0f746ce46558da61952307c60f0455192e36b864a99df078c677448381aa11c405184411aa635dc241830b061e380407144f787b611846aa859509ed394e2e0860f8c1e192a728cdf50d811a1e36b8687081116c62d685b10949393e22a8dee88ff11ac1ec843f08fd39360fd8b289c9711842ca8dd88cc3198c33046999aaa1a6434d86cb1c9316542e04e478dba19de35c86769c8b00e405e4d5b8b5209146ad4e439b2a0a62720c47105ce357271fc43309d217126fec0d51bf938f61f0845e9c7700e45254e3988060d7a71bc42d077611d271ac41b083e0b646ae4e078cb2197c36b869b0c621a6470380ea9bd737ac04d869d01d618e633186389c672e1c5d0820f165538c610a8c149c5f08ac327c6c70c9d38b634a86298d8e18a26e6cdcd01d538ae32c865f0dae1a6c318869901d6112c23b4de78576379c6f94dc99b921b52714c5390741389e23782e10bea117407a4e25813a0b147104e2388de0b846a94dff9bfe18c2710c43108c6034c70780ea8ba317442e784a48b170f842e7858a9c3f18dc6fc83009c3b06a46624e1b88de174c17385fa87eb0f741fa43f1866a0fc270cc65f1b9e03b270bc4b90a450be65c482f916d538561ee83f09c271a6c34c4e11810a07a2707cd650171383604d8ddc9c17174c1554e09848e0c0a703c3ff08ed38160df83028a6314c429a84a49c07090c1154e01819a008c6f24dff8dae1a426fec47105ba02b407a4683849e1a0a6eac42b07b637526fdcd5505fe1a646fcc69b0cbd1a0e1ed842b0136023c05c86250c4e1b5c36986310d0603ac22583ea9bef1a446fac6d70da937ce23385ab0576177a6f8c09501c537be23385ab05a6177a6f6c2e3015a35726f5c43108ed37a62ef8de78daa1b5c32c82fe9bcb02440064de3815a354a6f0c46b0905377e1a0837289ef13dc1f54ddd88d20acc06980ea9bb7078c10d4dd987b610941f58dd789ee35526eac3eb01721a0c36986269ba7028c0654dd180b601f26e7c69b0c6d373617f8dcb8c62372636b86589b2311ac6c8410d802e04326e3c33507e5371612d84370179145628a853c9b87174c6e0c5b30be9021e24d849f010e07ba6dfc6cb0c5b1a6c31643ef898a0fba0bdc10502f536f6287817a89bf137c29e4dbb8aee07626dcc49b0a4536ae0838daa805700ac210466b8d1e19aa6dbc38508bd36d61c1845e9b670c8c1f383308d7f12ec6d443ef87de1682353c6bf0d4d36c628485229b5f12fc6d1460f8dae1b0225ac60f00010cce19184b507ce0cca30ac6150c5d36b62618111820204426c9c1011b2536ae0428d9a8c7f1b3c31f439f864e00bc1cf84dd06911436285850d08bd16d6284853c824712940068123094a00342da80af0471045608084c7022936a62c285989b4f143c0bc4da58ae2148a6d1c1010229368619284c90675367e08084bf0221367621d83f48cd31afc3344d9b8b0a07ba6ccc157021f04040874113820213240894d978a3205ea6cac51502f1364e0f5848f0229364621c84809b1f03fc01081a50239363636b86309b1712f427e4d89820e035c06c81ee9b0f0074268811c905b257c127882c9b0b169c6c1c5c51b030c0c6bfc6c50d8e196a6bec6c90aeb1ae433845018aea13fe280848b09fd35ee09b812b14d135e623583c906f60e8a6bbc0d501e535ae2368d6a8bab145c0bc43758bae1754252436f86ea103c1b74d758202132408a451380b235ca288c5130a22117a6b9c7ed00ba1fc26b8c0d7001935be22180cc89ef1a4c27ac6d30d05121e27b848709e919e6597815716d9179e23784210bce117a309c6130cf1100620384010bbd35b6236834106f60f1c1d14d6b86820e9a2fbc5d30bed35a623583d308fd150e1bd838c82fb14540be45418a8612542a04d6788d210dc04d825b01de02f46b2c6310dae18926b1c5df1ac318dc34d86de852b05dc0bc80d90a2e033e28c845e818f033c20980c685270a5422e82928a0f1334283852e9abf094415082fe9abb036c07a4d5b83c608aa6acc04906e1355e21b824b0b81111615c8d5087f30f6c1fc844507d53556231842508c211da6a9c0d501e9246e6a9824f0486246a6a9c827047e20526a8c09f01d5353e23183bf086211ea6a6c49f091a04526a5c08503d9) (ReplayFast.packedGroup 6 0x170423086c10d861b2c6fa84f50c5a177c1f68df508ce0f6c74d8f4f1cfa3b9404e8f630d0e0d3c49d4f4f855a119c48b8927059a3a5c432891f01ea02647a780ba9ecb0f5c2424f639d2e252a7b0c59510713d7e6f08307082603d274dc8171086211c41085a90852165474d4e2f925e26944a98e7d058e02740f185ab1c5d3d7641c8921132a264c4a3809d0b5239f416381e31c5f38bc36d4e9b9d3639f27adc3bf08f13d6615c809f1eaf118c17f4f2981b23ca27aacef711913d4e36a86909ea30704294855c9e9f0d3c3434f4d85aa230a7a5cecf073139ce12180b884bb09747394e4f9c9e1a427a4c22b0c9618927a3c3cb07493d16194845e869b0d342e14f4385aa3cd27a0c46108e93cfe29c83a09bff37fc6aa4f3d9ac2178a79dc1c100b201f279cc03909d23af279bc2cf1e6b016407745d18ba217ca799c51902f13cc616480ec9e5f19443278dcf1aa31b6c6a84f2d8986368a795c5a70b811226244866b065d3ca62e982969de7016c779839681d3016c0744ee781a63b9a793c5a9013a14ca31ec66d0c79381e04f8e069e231a3c33786890b8a0d7c04c823d1e213c9631186ca9e471a2436d4f219b1a03b278fc6390d993c7670984769e37160c2cc4f19814a013a78bc68f0b813c562e985fa9e2709142e04f11806a0332787c34107413c3602180a501913bee2758efa9e17104420f80c89e13107c0654f0780b603b271bce3707d53c162dd8b8e9e0735c40714ed5867e3b522a1c3cb0a8538e601d84ed1c713c061cc80710ab93bfe2d486989dfb028c6bb4efb84aa171a77cc0a301993bde16280d31d593bd62938399072e1014779c45301d13bc61628d5a9ddf009c0b54eed8656163470a4eeb85d203d2774c3dd08be0e0c1f9462f8136016c31780b89c0338041f54ee7859a3a3a772c09d048602ea771c467013a16ac31186df0bb93b861c98e470bb902de04d805b016e3aee3148eba9dbf382c22f4edd867e016c75d8edb8cde0d7a76cc5b305d217ea703c0d31c0d3b5e011804c9dab016c3624ed385ce3b462e985f49d9f19dc31a4ecd811e3752765c25701723b2620385c09d8f0cec1c64ec58ce637d41c98ec388a21772760c4550bbd393e6c68df51aa3393c6a8453384ae16540478dc286ff0dfc29983a09d7f169c2ee4e5180b20b540778d610bbd37be6f78e511aad3af67508dbf1cf53aee31986750d8918ee25a863a9d73173475bc5a70bbd3a162c68e849cf7092c73d4eb5847a08e2750c09d049602f2345c68b0d493a7e26085229d330df422f4e3789ea1a4c23b46138c261aea715c0a9001938a62098d768b430dec1d0459b8b42123c2cd4e078b9a0b146b14d8788a60e52000c00109111b4634786d11b0e0cac2c683f69bb3026c7504d7b817a18a46bd4d8789d2171a6bdc69508f51b5e6c686d38d2211ea368c66f0d1e13a41ae84030b891b3e1a0836a8d8f02bc01484208d8b119474f446388c638aa35cc4631c0d0a5608282948d6311846ec468388d21a0a355c2171d311a861e78e288d3f118c71b410d896e043209ac1351af51a6e09d8d8681db11a4076447b88c611ea08ec0fd0239046e07e811a865f0c8c197433186460cc2196c32306590fb61ed83ec872b11941ca43eb87b60faa1f4c3db07d111e623184788bbf119c2ef40f188d203c2074c46901d103be23480ee8bc3119c2f045dd88ce17722f2c4670bc90e6e232839a873311941cc439388ca0e4a1cbc465072d188e34d86228d171b4434546678da2199a30fc6b90c3d1a2636386888d1f1b1c362407f8da601fa324c6d30c91194e36b86528caf195c358468d8cae1aaa336c6570cd919fe347867e896b1b3c25a44898d421222345c69f0911102634684088d131a2420446238d16102203fc62300fd3ace2d38e658b9a034c7324eb189a2047e07e811e9d5f12ec2cc4ead813e03ae23480ea88eb118c23a43f188760fc2755c0d51d53028c07a45e388ce178a6abc5a91aad111623484449c23041c7084333802a0cca6bbc4711aed366e0838d9a8bab04142ea45f788de17da0bec10502f90cee192833a824f040c0934177820a05da242c46b090912062358480824b040c09243f787ba0fda1f9c3dd07e50e8e23683a286930c9c1a44179820a05e21d2c46d07490e8623683a0874f11b41d343a988da0ea22fdc46f0bf517ce23785f283df041c0f741f1820e07c20f6c10703d907a608381e883d7041c0f54d4b820e352a07cc47101f103ce23880f29abb11c46ae40f588e203d207bc47101ed17d623785f48bf311bc2fc4e97887e3a5a2c5c5ad0b1536f60828dbc9b2f04146cb4d69887e35a2753c46b087e0f642404ea588c237526a9c4711aa53a8e06c80e29d43023c05c4e9f81d2114c1ca4e9d8006025a710c09b1c413a6e72885c09bc711bc1748de29d33084410c8c169d2f11ac1e984808ce31ae4201867106bd3a560518e4088ef118c23b4e93817a36fc2e24e9187920e32747c469013603aa746cd7f05f93a2e1dc855c9d13022405a4e879b920c0a742c08907e918c61ff86309d071964180466f8d8e19ba740ce2d016937e673680bc8c6f18dc6fc82fa9cbb119c2e68e5c9cff171436086d58dae119c36a85de9cfb173423382c70b56177a73dc5a90b89370623882e91b8139be73783049cf316546ea4e5b88d2)) (q (ReplayFast.packedGroup 6 0x16542d485c10d82192c3c684f6903b1f3440e8818907716545ea482b803e0d3a40ec5951f0d206e24d859c903309943e6801f04be206440d82db05c224844408647128d087640e821d040207f4595481d95aa2df41098b269033097c49087cd10320c5415489470c8e078c44080a903d22e1240cc25f003e24842cd88190f1a220416788fc903708f41a78f5c8f9b1f344c9481995b62e5410b8bac8f9b09943e68842902b118471b47cd8c9a1184212825f047a023c497809d1f15193602f864d133118f631e832e81e30b1404f878901a619446e780f08c9b1934132805f107d193602f801f0c9a263a054c0a91aa519362ca864c8f1b0354071464d811e166c57146498ba638d42fa46478f121a0477b4623815638aa27bc78d1041136621484331055086e3008de10822104c713407f9e4a171202fc25f04ca007c03f84f70c92017c21485a909b20d3c11e859503c6188c047809d0b3626f4586821b069a07a432380d70c96038c6ad8315058a35a443c462380be0d3c11e864d0c451e363fa8789813e3bc2311c48508520f6c26c87890b521fd4234809f058a0f246ad88330ca20cfc31147899ad220ba326c6011d35017e1a7859b0b2a017c4104649803e1364440801f069e099412f823d0c9218047ae464980fe027c27b85a9003e0d3c11e8d690c9a192449b46819b9e1942326cde1084612141d5807f013e13dc00f834f04ca193440d87cd00723a843128d8d0ce63b5449e8f6d1e72250a326c07f013e13dc2d4823d0c93078c06982c5045619446e78eac89ef264c132801f09ee01fa31dcf4b01e113de26c834f047a210c047842b12a62074446421b961a086c0f4829f01ae038a03fc25f125e097c03f892089b3035407183151ebd0d3e06c82a901c5087656c81fb159901fe2ca801f04ca097c2cd881700bf023c571401f869e097c1328815003e24841a9808909ee249a00fc265102a0d4c40c8f2f011208f426c801f131e251c7128838803f099411e812907b6027c23485a90d021e2441f878d129616540f180d3058a356c32686510c9213d403f862d1b9e188c4818ddb043a0fb477280f100be0434009801f0c751a06230809f0b2a0fac340864b1d4a3bc441044d9910222147c087f4869f0d3c30082651bc2108c6b48819102a166c74e825f1e5e3844044823d009a20ec42f8821102e3d8426c485f90be248448f87c90b2a3dca42fc85f128e25cc52687dc90bf16a404d84690b2a0d3426c893a9077219443788790fea1edc44081e30072165454348359302018c47e481d81a60b1404f8e0f1d5902de19f80b69033099440c834e902b0d3c132825f1e5e022411e8953125e210c40a89991c4a223440ccf8d1c452056132825f069e022411e86011bc210442098e271ed10d3e797826504be0d3c71744d983c62e0a1a7c34f08e6097c7978265011208f47ae84290b86136448b8957104202742ca8467069a3d8c49d44d989b2170e2d485a71265136674d8595085238042e084490d82192c6fa8f2701aa1364499889103c60274162822a89b3177c73e82cd10c90d3e12f8f2f04ca022411e834f06a6217c2d48f5d1ef2252a1a7c25f04ca0224797823d069e03541a98f5d09b226742ca85cd1e9d13662308f831efd0d3e1a788351eba3bfc34c84d9124e381c4ce434f8b860d3c40a8924869f0d3c16382d310d9170e40e83530b86248c40c88671252118404d8e78903b16a4435881d0d3220ea40ec81d129921ae2d482c705a6136434c88688b87169c2e1885e90c705fc0c6818b191121860c281871985205648a893110c60b3440a485f9232169c488483b924625244418e251075207616288868b870b3442f44d99ef61364489881d128221ac4a685951ece37ba1a9c42f09b10d361ed834d0d021a1427a86870c2a1b0c05d83530b85217e4308f7910bd24464898f79122120d62d48f7d1ef6169c48c8e2110cd0fe604d8e0f1d1d0d3e4cd883512a90d361ed83f907da0d3c05d86250c2a1a1c366834c869f0d3c1ac86870d82170a05bc039016d3dc62248476911f178c6fb8474906b223c712884489b310a421b883489af136426b84209bb70a946ed4a4d8072078c5264f678892380240ac91510c6388440a4e31830a062c6394d2d9a5a3d9c7188d009ecf07fc1018c2a9a5b30f47b38d2c9ed73dac7b84f81813a16547524f798b2a3dd27b7c461077e3d4e7a984749ed73dac0ff8f6e9eeb11847004f2f9f123de413282a904be08f42cd8f75055a0b641878f8517aa07fc2ca8f611f0224844ca8f2f11013e3e04e80b89ee32e847b88b829e5f0274797822a9f13097c7bc8f8f111a26947c4892e9f1f099406c82d901ea3e3605480969f1702e471684769f1308f415485ab013e0b4c797822b1f0a07fc7c4859b17593e261878f878b362f527c2cb95061e2e8a7c1c5950b5238027c0c5a70b52248a7bfc429126616542d38e009efb169c2d488189ef7169c2d489289ef3099415482db1e52021404b4f77886e1a3c31485c5080e02e277fc88110ca3bfc4424f7584ca0aa406c8097010a0a5c2ea82929ee700e452d4f7183f62ce27b7c215164d3dae7b58b7c9edb0f442424f6b84062caa7b4c993125e210c446890b0fce10ac04e8e0f1e6d3d9e0fd8d069c5f08f471788429e4f3d3c4998f27108d3d3e21485a71c02) (q (ReplayFast.packedGroup 6 0x3d3e7a78b8e925b16a44964f4f95c202cc52b4f4b9a16084c60e40e9813603a2543ca8716262bc40fa8b0a9e83103422f4f3986860dca79acd8d1e693cde26381109e5f18b473a4f278982165a6a8c6331aa13c966478c7303162fd2789c5a71cc91f363e683f49e1304840064f078b5210bc78945f785b617da777ceef02dd3bfe16489ee9ddf3bbc0264efb859a3ae2778c2db1da124b62d3892c810302046a94ecb885e11dc34a868f0c523b2a775cdfd12553b962088ed09dab16a47894ec5898e166275ec2571ce91c4612287109c0f10f47034ea58b52091434c4ea193e6177a716ce2d09ed3a6e22a80ec9d2706fc0e987c483a307440e987ba9d230a8472e4e6581363992742c65d0c3e01ea6efc1bf0b4e14a415f8a06879b10fc1e68dde9cf7016415e8e599cb203ba73cc2c10daa0ffc6c2463181a60acc3188e369ce30c0c729ce710455393e1508ddc9c6b026c2d382c11c6a38be6c68df51c5d392615381c9060937a61608dcd08aa37a271bc0d30566396a71ac25b0cb238d417f40938126003271ac25b086e1b0431285c1042e1b3a36ac5a705820c0c72d865908aa1b52717c2c11a2f3adc22a8e8e9a070ad47438d5899fb0acc04d89ef1aca3712673cd8d1bea03b422a8eb68b8b10dc12d85c4916710dc4594c89820a003263dc09701c509d6602886118d909ce2ca896684e309c46488d0304ea345a138c273191209c463d427384ee09cc67e4ca3864e0f7c2104c718926126427e89109287250c638818d02fe328a638cce7030e31c2715c4111e11389e22d8d71084212641a44e21820e040c11b4e19885239223c4c6d90caa09f22dfc5bf07fa171a331c5950852074427586631df51c462d48e530f111c3e38787110019383e38d871d0019381e04a83f49037123440d4e01887e0f342404dff881e1202040c0ab0102003212ec43704b937be21b8ebc9bd70af470c4229842208a2324c2e70c9121860bf88609bb7027c79b4dc9886e39ea6e3c4371d41136621b84d88d4302b4775410d88de1a8207dc0fb0219369e21c83f29ab3173415a8eb6960f09840538b069a7b149c40e85e09957387c0764393875a0cfc1c94747864a12842488caa85f30ac4157874685eb0be417982f516cd330e64d8cd90302348a65cc5950f0d32c619283291d211cee21c8e148e731ce43a185270e7532b619284a1092210f4655c5991c29321e2ec845e8f07109c219878298ff34ec66b854d1a7929b64928b1503ea2bca49bc53d07511d3e0ac8110826b04d43cc852d0e9d04d629585270eb904be49b812f026a2f7c09f8a6c98f3177c075c40701d5317e0ea8320851f0a3c22f4c5798a231fc0c68c6098a305fc0c38cb8988f110c192832709f63562526c46f07be0c9c4fec5b313f928461668f06941b10f45264a0b86520c9c79f412f926e2a04601812f189928260ad8d9e93fb029c21046cf84b6217a13dc3cf0d9d09e613d845504f127ce22484551bd527c64f989fd1416062c4f849fd830227f24f9ca1113e6061450449e38eaa1d6425249d580ba21fa34dc9d513c606444e2429b820e041414d40fd81fa1a6a503c3031b92178a4fec17f13f927364e289cd02fe2722502c9c513c606344e649ef81a63a3a0b0c4bf02c20442475c8eb141a27cc0968a0491d723ac4f7813d140d23ae099812b13f522ce04d8e92909b149c47b484b8a5a2612092c02d02491f06475805b0f8121262378471109211bc238884d10960b34459484d88de11c415982b51099310600e811e914f00840d68c409093229c42482c111553106269811c987310947a04c118d1a190a5f9c02300d12fb62a3854097d311046f04be38592034c36b42298412083461442278452101c11346d780b60ed436b80ec969314b42f04b078882032a543ca87041a07dc6084a8798360804678453795ca2cec1068b92868b14dc1a283a094d70dec1e5852106720e32530c42d08f5297e216833f075a14b423d8ec50d21293604a83f2832b04140818107032a31e4620819b18bd26f60d18748926f24dc0a081370292297a49bc937028a04c45354937926e29824cdc99b190e30940bf8cc09337266c0c0818b17d9266e601818518d52556310869c929b2f6c7968c56929332c465d81f903ea33ac08a8c0a92872fcc61c81831811250613b8b62927b061c570493782762f62498c159021d24a64948931195a05fc60849318306061c5fb492998f6317c0c68be2832b24a40ca81a3188d24a6655819318a1200e1228257100524964928929182608445754929841e0834586492599e62c1c10c8c0c924710e46f04919885e11da489c431077600e423d8e2d1d411a2e34584f09223040c080816c910f393c23b4883875611ea40cc68f0c522062435c089069d219e31a86770c6611a44334361886e13a401c80bd1b4e0d82433c05b067e1a24226839490bf10dc05c482b886e3ce240cc4371032355a40ec4510725206674280b88b1316142c3c4c10b3107ae0f585890b0e17d23e6c599098a0fca361c43b1b8d1a160ce8b488c9b125427e40a99aa602a4055800c89ef10c423b431f85520c7a1f5c0db01ed0d4e6ff8eac80bf06345f4401f8f9a1934132805f06a6206400f859508c2023c1f584f50d861a1430a8eca803f20643e6826500be0d4c00f825f047a20ac40e8315102e) (ReplayFast.packedGroup 6 0x14741f286ad0d5e1a9c334867f09e20cb41e284cf09a22e9421785c1168a0fbc366822f15b6198478b8b7e86c3397c178860d05ca3c542b2853900fe11bc478890311ee0d842cd8bbf076a1f121b0c7590eaa0f74361833508760dbc36380928693029c2d98f150a6a14e41a5846f07ba10f421083490d8e0254064435d87e20cd42cc84bb06d501fe72f85670c1900c6128803100fe151c74b835d08822fa424083ab07920d8427483ed0b3613543188947127e16544338501122d13563ee87cf0b2a1b621f6c03100fe3f4c1ae436192763e643eb897100b63eca1aece9704a2074421984e906ba0d8436c85bf1042251c365808f1e5d0d8612885951ec2393c4a3435d84a23a5c0e88d9108720eac1ae865b1f8a1f3c1b0882083a324ec727882e80ff00c41f6844117d212042fe83c912a21f8c4c280d305663f1402d8f210cb100c612886270a8e13542208e9717d212041d583c90062166c31781d109d201fc15684eb03a6360c18185950cb61a3c2df44eb886611a43ee87c90fb60f6c2d4809f1f7101fe128854703a213a4275807f0cb6074c3478d830b2a16fa317c25105ca16cc78a85250c5e13a428085950fba26040e9833f00b6184a317c25112e616543318b9104c622d2018c54704a200c40e8835d0cb613ac1568e93060513ae274825100fe074c18184dd857a0ae4470407f886611a43e487db0b520ae404f833f13ae01fa0e8cf990fae25c472c891e80630f7423782e50b66029c78a84210a4a0e7c26e8349006208e413181d109d613a41ae8fce89d7151c27f87d712e222d402d84eb1555184e2ae861307311356313825105e22a942cd84d504d22e442ca8f610c1e248226ac6270ba63a5c552859b05ca16cc78a85250c5e1ad427484810816094423782f10d760ebc26a85951ec2260404d837b08be23f406882bd037e396a26ac54717222f1c13684d502ca355c5bb855917991aee2cd8bbf174e16547e446b5905e25cc2ca8683057a23c2317c4d904a20eac1e4862f09d222cc0e9855d0d761ad435e862d0d1e19842df8305042e39d47b048b38fba22cc3d5462f89b220bc3eb897112e6026c2ca808f1baa111c3174aa59d2e09446c883ab07922a947b3860f0f5620bc43388329ecf247c3e4881706c3026c1b04aa59b220eac21c825105ca16cc78a8525154a13a41ae86b51d261572552c251105e1f5c04d8e7b11e122ce2ca808f1ece16fa313c25107da110474b8be9090217f41d583c912f21f8c4c2805b10ce24ac31383dd0b36328c4f2486780b610cc2d482b9013e219c077462792f211bc17285b3014e3c54210839f09ba0d2455286c704c6290401d88b887db094474b88b31b2212142cd84d90bfa26444208979011e39d4313861509ea1b346518bbf07da0d542df48b387560f5c1e487e3108225e44c2809b11653f4e2208481070e2832734ce690d993f462fe8f649f9f1ad42ae4ec987fe3b227e6c2b31f970af44744fa987fe3ea21c9c4730b66397c78a860d11e2149429c839311ed0d7627484330d1e0d742018e3e9f930af447e450197222efc5e382630a013f1e4a38fc58566357a7e1c259039e0c0a7e0c42f04923d627dfc4e90b793ef615c89169b0725cc490843309d216a46c14e598572027c02d8e589f77339c47e4fb9867e01fa7dbce07131d3ed667389029147096412488a28acf18242b38f7d8b660b9478a4f1783fa0bfa73cc2c10b4e37a417f83ff1e2e196a4c7c595131d360e15c8d828c63074c27486308db3094406982b305421b641ff8dcc8db30acc06982510542357c6e68fa90cb519561288e788b7b169c06982cd0b9a3df475b86d90db6195434785bd041607e413e4e9184a23a427d9c0d305660a846554fb19cf620427d7cd611d6d339e16081bd00b20c0c67386589b0336042e04fad83a60c127d5c37508bd3ea63478ec89f4f13a45e14fa5813639ec4834fa3842e2e427d0c59b17213e7e21c83f49ddb345c31245c78b4e37a21aec68f0cde171c776835c9f3b39ec4744f9b83a6241a7ccc7d703a625e27cbc7eb1cf6243a6e2c65b060522ce01c805b067e3aec6e24671916619c4315436186c236fc195858d0e7536fe21b803909d202f46df85be9e9305fc6154dc38b5209242e04d57897213f242fc9031cf61f7a000c5a50001183e15c809b1f160bfc2d4809b0c1e085c0ff8f4910bd183e2d4809b1aae183c6e14f9584a2377a7c9c2c10b4e1b043668d8d1bea19842f18eb70606068474d4e7b837a39ea7c8c2bd1205345e6c68df51a2d3e36339839a9f1716a421b86590cb6192c34786290456355c10280b89f13124c25185989f0720fc4a58e4f12d1328e2ca89908b6f125c25085b71945321e250849d0652321a7c0c491092e13f226bc4d709f924de24b8327093a0ca449b4a2389261264081810109fa05aa307c1fd0c1d280e01180668b5f08e411885af03dd270650189c10402288a7bfc03914b93df62d385cd059a39fa1b3c36709fd3dee21c80e107e93de6246848f0bb13dce04281ee9ca3026c7284f6d831630ea7b4c1fb18393c7e6ab8f1f1ded3b9630082db1dca37827b3cf2f0d953c2606c85d3053108d62088413046938862098411046e38847844f638b0617621b8c343008e0dc26e1c09b1b853d7e246849b0b310e5602d83949ebb160c2ec848d1e35)))) (q (q (ReplayFast.packedGroup 6 0x3b42028d869a2f026c07744dd885e13720ddc9f3013610bc2d38d170375360e2178ebc9af708141154d678ba603642378299052a365420b8f149aa3163470382729a27092415c830299070a8c6414ce787be3d12388c711118532ae04d825b1c6d320e0db8300977f09441814ba98b2a26025d3c2a512691b1624884a10b3909ee13d896500b60ed43624b7f8a7218325a2c5951da92a9e04d86ce9243165449043e988c20fa2552c2b31f7929ae0ee8cea87870a8c1e14a118392073c44949db89f60daa41ac37b1e8d0d161ee846d06f60f2c1a288348eaf3434689818919051486236837b07960d142a185210a3e1d5a4ebc0630fb51b461dd80391af5107602d8ef4877310bc274868707721a5420e86d0916f0e241c283a0916713c4441c32f10cf199c352485f9de610141cc471181a61c4241dc37b078e3c3a0d7c2c9035d20d65358faa86ff0f2c1bd834508da0d041bf87570a420cdc2a14757894a0dd471e47558b660b7c2fc41af837205cc0d7475386f60f2c79f471180b23cc2086c37b02191af6052800c8d77092c40c8d508d6b118404785951d950a6e06c829a8d5f095c12a87f88d5b061c5aa46a78cbe384c5304687877211ea26ec6c109ba1b2a33fc2691711198e1fc8e75089638b2318c6570c8518be2748e8a8c4f3c7432f46138b4e39fa2dfc42f0b7d183e04f82b901dd16fe32c865f09bb37d470984dc87db10a42ca871085ef09a45c942f385e60bdc5b440e784a210bc15c8f5907da07fc07345b985ea2e522d1c107020a0a4a167c2bd1c0908b604f82cf045916863048b928b2714ac30944eb875e0cfc03184ea8acf169c16a8ea08a6316cc17285311e2914d624a852286ef09541bb451d86260c5c68a4501893e148a275c2c90a5618ea015c02f0055139e2bb860c89cb008c00644dd9ee23ada26ac4d5037a06fc3f144d59f361f12267c1b703921f12234c8f700b61f12222c1b710210ce619c83f6883b02247bb43f18cc20c021f7c3d709010f160698a108787072418043939cda0c121bcc1d300b60acc6554361805a019a117c42f0582169c04d8e2f13e606ee34883611ac5000612883790b4e0e4c00086991f761f72000c25106f2000417881bb0c1208bc04a8a0d1c0e2b9419c858d0b3239e42c281fd17090e4e0dd837904a23ed43ef4379845e000417881bb0c1226743f58379012a2834361897f07760e1c5e043798b3620ec4ca437789da16fa1aec335141908be1288001045e026c71a8f96845f094400088471022339c3d541bb80020bc419682f1000208bc2cd8e97037638d44ca897f0fd61654047803915c6296c1a4ce9d00990cb62208be903a30744240422f9b22248c0e8c3d70c0d06ee1288001108e20e47b085a71cf238641538f931185023612d8ddc81170f246ff85a080ff0e0c506406187921202018c3390e750006018800100c201fc04681bb0b2a022c7e3865f1c2629841dd84d4811716341288e0703a23f1404582fe83a310bc32f84631c26026c53083bb0f5506ee018800100c201fc04685950b1a06ec7e28fc707e224ea0ddc42f0b2a163412886590cbe36347098477089603b402b81bb12e635b441a41bb87e2381c0e8408d8b1a09441788fb71f0501fe0008fcc80c3000401882510db2252c217807f00c2022e15388c880ff000436c8fca800300c412880010b1a165403f808b0866023426e81bb054e07fc46280e78b52027c07341bb9f820bfc49084631c0e026c40b408d8b1a0944493898f0c1e381c41f408b8b2a1634128808d085e022c2d482b9013e3f040ff80e7845619447098dcf0789022e49083f1123d01fe2c985950b1a094417882e50b66397c03f8f150c1a149429c85690ac215942a3822f0376022c2198469057a23dc19f83ad13b629845dc86910b7219cc34380e7073106ee72f82f10c1a16cc1728f150aca15a429c807f1206260c15e806317122e9c5b58ba903760d6c45b8d6704c620fa117c0e5045e0af45d38b6b17562ea40db81bd0376147435686af0d4e19fc27883c300c613445538b45005a01ba117c8f107e223f2046c58d12ea0fc44c740018062094411784330002023415383ef11a50236219808d124e1374030408d8572370c6bf82fe800308bc01882f105ca16cc72f807f1e2a183429c8001054e234c46182bd01172e9c1d683bb0fb5000617880311cbe183403f822f086609441968001057a018617f865b1f52118a000ce5f0b660b9478a85650a721494219834b0eae1d4c47b833f075a2efc5308bb90b361a4434a84e709ca0d24339868f0c5220441c983990b8239d4045808d06ee0de40308000865b0bc472f860d0b660b9478a85391206260c15e806305fe196432d8d8d0d1e3b24077422f8062094411785a30b660cb415388d3085e170436086cb1b1a384c23b844b088a2312196c22f0b5a16cc2d1841d082200c4128832d124e027c42f432d84a210bc7e086990b82247c49086cb06ba384c441422f80620944117832d054e234c21783ef918a0fb66e186c10d96363470983c5888a0d862258476865b137417f86590cb636343478ec901de015c196806306c210bc231436192ea35b44c1432d92063f04470422f8062094417882e51cbe01fc78a860d0ad215842b2854706c20af45d68ba717522e245b58bab0b36129c0db81bd0376) (q (ReplayFast.packedGroup 6 0x3d2e1a5804c9e8f08445b34671813610dc12d84e9077a00e43388e4487ff0ffc7224f45813a3e2a1cbc6390dc218d433b805b0a4e0e5a1fec3fd01792e565b5831717293b66350845d1db13cee31184208c370fec30d8f3a9adf0cfc1d88398873711441cd46218c421984181807d047a00d46b74f31837a0c020cec095087a067276fc1bd04923a862df83028d4f092435383029d0335dc003806a8d9f096c76486ce9cd739b405a4e6780b203b616a80ec9c6f255423c43f9811e0fe236ac09b04b61b526e2c6291b89389e491859b1a2935f65f480c10c0d351e1ce85408463041c08182309a7312ac750429981b6174c173829895332a646a383591a71324e2d385e294e7324c1ac8a72985f0d646174049809235ba641c2b119053226740847698e302247cf4a23800a01aa060cbe90d72180458880c0943f02547744853813e38da428c3e103dd17be6be8e6a8b2701742c940c18bde03045f486010bfa1ece4b587d5038223b23d6ce390ce91b1e00087ac8bdf03045f485fd09a9179e0e486f285e71cf4000870a83db1f8400087b281831ae41c080c101ba11bc7e98e6717d218043638f3101c209cc2f585d31d560bcc131885304e503062208fd31cce3c645f4860104e617f461386c70d723c3406080c9019601240b38263143e0f246bb86010702179c5b581ed01b221420f6c0e31dbe0aac70583e303da322414e45e788de17bc2f685eb1c4e117c20a85e6943f1ae41e4806a8bcf179c1c48a19143e152450e40c18d8e3f4c7338f1917d217f40508e97144603046384edf88de0e0476f4f3f8702117a798c9cb08bd3c6665c879c9ccf166c5bb4aa5911a27f62ca888090a72dac428caa510a62174158885090a70abc15b88528d8f043c2208be90c021b1c73380e117d2110436386011cce02542cd8b7716d2085459246c79d2e1b1a45ec46f13f91b1e02788bd0112110478c8be90c02099c4e586c6917b3f4c5698be90c02166c5bb82730bfa1ae41b380c316e22d9c2dd824d117914d6245853499471f9c2ca87dc84e709cc4b64c279946267a35ec59511f9028605086bc962315ec0ee48619622218c4308c6296232fec613818317cd0d1e21e80951be20d1c06546ab96221aac7a54ec1842a3032756c1ff1a153a6674c81f9041e303a74ccc17040633b231dc33f0762016c31d4e83801e12a41ac83e70662219c2794de7850e07ba687c2d90639333e1258e3e9977180c7b247898b9a0b1c0f187891cf932d665a8ccf06120c1c65d4ccf996a343c1898cce996b0c541858317196936ee31383008737100c1cd4cff9d32129235cc4410901100632c84010d7237d41fe8ec098270b8c7554b0d815a354a05cc09d049602e231bc2471bcd16e66958c2b030e323a075c2c101d63a0a244c23f0c6e3ab217ac32309110bce2dc82f505e62e1a584c38b07ed2bae2f78540955f2abc56c8ba104222e1a557caaf15ae082c5714aaf84123e8a54fc357065d1a166dd8b6286d308041028b38833f067c5ba8685155d067e0cf81a1035a2cfa0cfcaa3033e2a7a0fdcaeb06d22c2410a81fb16192bae5758c13185208146074c1383fa085c6094aeb95d62bbc0ff8af296130da4584820316350da610c8213040233fa062c0c506d2014a797cba3175e0c245bc4f21848e3e3a722c4351c89384656b8e1116f53c660658f19018d1b1e23785b30d8d3c7604a834e92832ebc4a08b849e2f0c1c1344b0f961e08341008cf4961f2c5c0fa8b0e9e232b941008b849887000c035495592aa01ea4a6cc53188606240c2894c9e032dd42f78b788c83129c268835b0aaa13c2202c4ab01fa0cbc333864087ff0ffc202835e9a17342c6098cff040e33ca685cf01185207d46854f0183e63da277ac47101aa339a6fbcef31bee3562779c42f08f5374e300892298330984731434781ae1af20ceceab0f1a0c1c6e9411d87420e941a38066804300840ce811c826f2fe460c813717b52bb65768205183903de06a80f69d9f0c541364ecb85e2094448d45178a2e05ea58fcb1f1a2a083461e4ec3856e381275ec2d901020d3a503c5b30bf50e5e1cc839708063b0a2f2c52d057e06f4503445381de03b4202840708a611541cd8e470bc93ade2e985f29d430d641974e9b97262d9c18b8b8696232c4458a821515d93a3e04e8f8b05fd23d612288f48da70acc069842f19fa3a3c6558d8d00ee1b4a745c601063939e611f82fa9b0f0acc73c485f80b636343398d87055a17e4292885e9cff0af44734e799b0e1a441ca4e5b800a019a0d7c059035d393e1278e4e87d310941f44e3988663c4240cc24b10310d3621a834c9c5b0edc7804dd5886638e247ac4291ee9231e0e688c687f70b541fd444780b6016447a43fb9b1a396c6ea439580b60ed4716847b0896111c1fd80ed1d9e0e5272dc0591d3506c615e81bd00b206c272cc23f1cf538f603187c287e30fc434e4e2f876a361a530c3bb14c138b61da84791b0e1a42075cd8d1bea17842f1845501d5100616086590cbe118c6fa8e131ee210026eec23f1bcd37566fa8d8d05aa10047a14d6384fe08e219cc1150672368a0f6c3e307c207b269ec5e3080634f24f9c431048e3d6227bc6250c52363434a84f6910f384c6e784f789ee112c74742d38862026c16985ab110e27cc2258d629b0f19cc6c6805b01de) (ReplayFast.packedGroup 6 0x16c1d8833f01363aec72241d987623b72067c0cf053906a60f18cf282eb2dec7268b868277093c3ff411d80720cfc02e83b100fa18441cc411b98aa050462440b387c60f7422d8c7a80cb08b43408dda80ab0f3c7874041821a233a01fc8dd05d2213a010c923003d006e25c855f0a45005614182851b6d004608e806c801f146c00880211f1e003c1558015165e037c4e289c300360a246da401b8022008428d8f8f00363e4c0708acd03ee2c9a007c0110042146c7c7800f030601045924021803600540108d75171604545da80e104222b72010c015001e06246ba8b968037005400781830312004428d801b1f1e2e5c5b481570225006e00d8da3021e132433c401b80422c94597801b070e2cc200dc11b0aaa0c4c253835b00362a7402a803f1642019459b81e503b9019626684f10d4618fc0d380fc807f054401f4055825204ec01f8b20803700d402b8055003601cc0598b3703520e44283817500c902ce5228a9d06b602cc5908151062607640f2c569167502ce268813b09e230446c74021804202ca0bac6570c3100866cc8d7516d9005600781830022008400a8175016636646d78b7081672c94599831302ca02cc0ec4175802a00440ba8f931666079456681f7164e1afc17ac21116710796070802082eb00540108daf01c204545e38b8d04222b7a059c57716750056010800f0306004400a835901c202cc0ba810f02ae05745254175964a046e3428a4481ff10f470a40b3802a0d640078183002202cc5668a4312622b4a059c011001e02cc00a802106aa2cc40c18b2506462cea059c01506b2003c0c1811501663d1c05989310422293a059cb771262296a00ac00f0306004400a80b3021e2c92059c015021e0044010801503ae010618b8b3a807f0d840eb8dfd02490056010800f002200fc0098015066601040c1815903c901060c18175149500fe010800f0306004401f84d100822c9459f814d01fd010601f84d100421014008800f0306008401f82f509a2046c00d812909622c840a88f93065e19b430b804101660cca17ac4cd09a212c417a811b090e2a745908b37005a01ac1c7839d1662155454f86690cfa0f042398b3b062e15a4306448789a210160ab814b168204545a580e104222b3a17ac4d1164a2a8c59f8101005a053408a8b6716ee08440fc8da315a62d942488085001900fe0948021001e060c008803f05ea2c940ba8b3f03ca053408a8b6716ee16ec74180e115a50bd601f81290962101417a888309e510160088129004212c4197866b0d5213c42a38b3b062e0772199c0e115990c8e18b8b1085eb055c0a58b410b7604545a5411b8236291c0a58a448237054c0ac8b20807f04a401f8109004212c40078183002207940ba815902c63e4c19786650cd618fc354811b048a13ca0bacb2502ba03fe08a8b6701c22ddc1088ad2807f04a401084b1001e14140c180ff002205d40d281a7034600fc0f288b30a8e155417a8159165a2cc459d830916210bd65518b7516d62dbc7808d4683cb29145258157149e04540708a5b0422290a01fc03f0d4a199c69c403f803a12c419184f30c8234e417a86650cda169431f84b50c2e3104020803f013a0794125807b0456193c30e40218962003c0c181890022146c7c78b69004204a40ab815902b6052c5c38a5117362d0c0098359003a134469c86650cd619b431f86a90c2e3104279824b008104261ac80130809008628d8011021e3e3a007c011164600845a9800f16aa063c6cc8b4e801f00845a9810916ae0044591810f02ba055c524800f1ed100860088b23021e00445918115004212bc5aa4021825204245ab80111646008408a8a091262052c5b08b5b14922cf42dd84d11d063da2010c011164604245ab84b100420d2c0948b4f022a2d846d184bf16b6155c2dd84870d4a199c7b480151b6504260088d75164500860088b2300420ccc0ab810916aa2d4c08a84af84162d82084c11516c2038408443338022043c59141099ece2b42010c0111646043c5a7818f16aa03840088b2300422924568800f16ae0ce46d0400f80222c8c5a7811516c212bc007866b0d523d9c094814d02be2cf45ad84d106b2155c278400f801e0044591811516c212bc6d983591b5e2d6a010c011164605845ad84a702122d3c2ab818f16aa04545b0810f0252053c0ae8b3d16a613442dd84ef0d461a9431f866700422a84011804d1c0e03846d08ad106662d5a084c01112622c8a008c51b0d5a06340c38b4f0022292408486858626058c0eb410982123e4c28d8685041a24f2342c51b01c21ab2008c1870a361ab40088f971ed100460c68187169e146c3568313002205943424011830e3dd428d818d030e2d3c3568313139200442a38b630b361834259c0e11b4d004628d8f77021227247c18359028a06340c38b4f0d5a0c4c00884b3065e19ac35484f109a22cf40a881d69393061c28d86ad1ed2061c0c68b4f1392146c7c586ad04023e5c5a883131f32037c6da4f9985120aaa7cbc109041a3e4a7c1cf83165d3e4e594818716a53e3e5918b3503122caa7c5c9c7030e27827c1cbb3030e2d5a49ec93d15a13dde5ad818717851ab67bb81910d593dde5ae818517393dd65b0821504322d547b4c0e115a13d9e1088b529e0b2f347828bc29eb32f545e485bb1725272e4e5817f1385))) (q (ReplayFast.packedGroup 6 0x39f436d868f199e23ea1a8c33505ba0b841a888e30f8e2434484819d1056204a1a8c34b066a0b7415685cd11c2242c483843309d20914309434b85b223a219accbb05b223a419a8903033a0b7417082ad12161af41a58eb9121d0d2e21786db0d1e3b54470433585c2204448782dd055a0cd4470433d837e0cca086ce7d0db6193c163810c866b39f436d864f021b16ac08642c989d2184a14cc09d05310b161248f44853300e421a82471b8a02f214bc5a90492074c71f8d7f1a2508ce12d81eb813639ea09dc09b072904b619f83af0a4e207475f40ef807213a41de8e3f0d921b2c2ba862d07fd02660968cb68083096c6ef403f81321ffc01f88dd11b2169c07788c91cca213c02088cb027637f446240ef807e237409d88c51bda213c7a680990ffe236412b813b118a37b4427803f01de2372020c8d9007e237404c87ff008238d44274041827623141e088d9052e00fe46185db0082234c09d88c5007e07ac46582df0466180446482c9175d00fe09d88c5109e00fc58641eb91b202643ff825b013639ec3df404188e6026446c8041109e0cd40f588c8808304ec46283c10082232c46c813b118a378c14bce9111b907ae02088cb01321ffc36987be808311cc09d88c5013237f402088c9066a2362020c13b118a37f442781eb11ba0a5c04c87ff0532010214bc13b118a07ac46e8dfd109e0a5c14cc2c911850a5e09d88c505be02643ff843113de2ebc6c685ff0d221a1c46a41eb827623146fe884f01321ffc04d8eb311b104ee46c80990ffe04ec469843103d6213c12583351192034c77b82c51e3e38943198d8d09ee0d4c2c680890d1e1a446e388d11b3a372423d835b119904ee46c85a903d6213c04c87ff013a191c29988c911a204ec21c83f911b907ae0f588d3052e0cf4465429781321ffc0f588d3013a23642d4853311a20a0c491860311aa20ac3df41eb852e07ac46e82d1118507ae1a880990ffe090c04e80d50532232c14b82ad01ea104c218821f03d617fc46c88d50d320e3c468834b08f507ae32481eb119205dc4a0429786a202643ff8299119610c43a0873f052e23541c7847b0d22192c0868ebd11910a5e04c87ff0486027414c88cb01aa10c41bf88dd06ba11ec348864b1bea043411585df119207842e482d905520a5a1bfc2e10bfe2eba1aec0990ffe090c04e80d508621d0439f87bf0da20ed446688cf10760dfc29288c906ba178a1c7c3bf0f7d0a6614c82f101321ffc1218473043e182417b429981321ffc121847106a212bc46c86991e8a3a3c4688d5f053e0f74464829505310d462d488d88697206434a433d81321ffc46c824b086e16a43df809d0506391441580390c4a185446a8def1bea0d441a58409067e233c1e8833c8697113c4f38df306950d4623389eb069717f446e433d86960cf41a88a551dae35e21aec6db0c9e043604e81e31c05026604c88c5072e234c1ae84251aaa1a543478b4511b102661cb88d3071e232c04c884f11b204341ce82e3007e37dc464410d86ba0e5c46987bf1aaa1a446fa83bf07760ed446a88cd119e20ec08688c30a4a237415f8c92873b0264755884e871f02646fe884e81330d741cb88d30f7e35543488d8d073a0e5c25a88c90132101446c409986ba0e5c46987bf1aaa1a74348838f0132230a25ac35d072e234c3df8d5509921a421aec8d1096a0d7446644c99b1a1c4225ac7bf072e234c53086911b1a12c442784b518323c747aa88c4896b381c2c686950cde1a3c1cb88d3085a232c25a88d91c0e163404a8dc31cc2231225ac8d90f7e0e5c46983bb085a37546e1889304c62312258c0951c0e10f4238819d1d5603543c68a1f050a382c7ae44af856e230a253c5950b5223d21cbc397090f1ae41eb8d7c88c71104231439788820e5c231c6031bc10e5e2208de10c02237446a88d90b4e119c3df8283077a13a421984410e821cfc35c8483109e16f44648f1d0792234446783db067e0e5c3d6841c880b234c2178f1d11a216544358814866b234c19a87fe87f3026c35d439d873a231209dc13b0ffe0fe446983358d6a0cd446843f99dca232a1e7c4111bc104ee3ff813b109d0cd642787ff066a232c09dc09b02761efa19ac7bf109e0fe446983cf07560eec1da88cd119e10ec19a83411ada280c1b643cf87f20f3c46943f98ffe374c1418d911246237401c83ab0c06235430d88c28277096c09d43cf8ffe10dc23d86950c5221ac6c143c19bda23221cac24f1cf50e3e46e83fb118506c61db838e822f37d43398527076e34f2020c09b0f7e045c3df88cd0d220a0c4698d4f072a010446a40ef81de232c71a88d8827739ec46140ef81de234c04d88d9050604ec4648ee50f7e23747768e44827703bc46988d9086e026c0698eb307f223746e988d081df026c44384310ca2198c46c8089011e06ec46888dd0362232c09d80ef112506c621886630112026c2318e4f05fe232414f8ea282770d3c4648d5b118a097c16f8b88822f3cd446140ef8862026c27b80bd0cc6022401e86c31199026632286610c72232c0de85b305ca3df4292813b109e016415e81b101de0c0c08b80991d6904ee17288cb0e7e390c14f83051d5604ea1cecddb11850e3e1608527072e016c229436180ae0ab407b43339caa1782191c5910b1e1a2a141ce97119908b61278dd883cb) (q (ReplayFast.packedGroup 6 0x43ce402180421db40dd878f0e3a37b416f879d0f020b84209813507a21d1c2e485d30e0a1d9c3d187970f0e10dc29383db1dc60cfc74b877c826b04d417084131bc2180c3b9413585c2104c1f782f905e21e0424e84970a76181c09a8bd285f31c74170841f093a125c1738ed11e2a17f429f42e18e3a39043ce871d08e216dc21c843f08460b7c3c08d5d055a119438287870ece1d642e1877d0f460f6c04e852d067e1a2436d8c9285bf11d438e41f18cea1b6c09641bb8e3a06ec010876d05b2001c03583ea83df00843b641bb80421c743b6877303761e743a3843b08e601bc3048325141a07bc384825b1bda0bda0f7c79d0f02169c24e84a1092e12443be8a5f13c506ee3ce842f0f021274250849709220e5c2e481bb0b4e1dcc3c3846113c60afc1cc8f52837701bc3d141a58a5a0afc2f14127801e2dca076c2b71c1101f603180ec80df174c23783c0804300843ce405185c23aa2010c07d004232ec3c782f9085e00841d781bb00a209bc00584a103e201f424e85ff00de0ab40bd894080df09bc06980e50f02127424b80070dae05ec037812716c62acc5a681a50dd106ee17c8021075e01f40dd826f093a1284005805105be05ec0f78940837717fc028c7050f460b340dd40218f2e1e0401083b305f20ebc77986911b1a1c1477f849d0942125c24889e280431e3c03e82f9075e008430087a30b4e39943824021896a12842488597064a001c5db8d691f023d645e4802100a229741ac877c8787016c55843af8df2001c17c80e500d21e0402d8325141a1b1478c8ab0875b322c637818b17e10db66428c6903162faa17cc71d00fa001c17c82e106a701ac07b42f988e209bc06a82f387be321a12cc59d03f501f603e82591d2e1e3a12cc2590f3a1dcc3c0800b000e10bc179835306da11d423d86910d3a19841d682f90e2e1c3c37181d304920c0a1d6cd8d05663bdc71786ea86db0d4c1b6876685f3002c00382ad055e3aac38742f384b21e7403e87730f020be42218a4d085e0d4c23d8df70d3a1e6437d81d305e6361c38f42f98e0a1e7421787730f0209641a9847b0d2236346fb825b1c1a0be21a9c3b507661bca17cc2590f2e1e7421787730f020ecc23d869d0cc20be438687730f3a10bc3c083b308f61a7433082f91bc61d7217cc2b11c09096617c86f90f021dcc3ce835304b20ed46fb8de30f450be63b9879d00021c7212cc07d05f20d4c3ce807d0ee60f7c19384431d4e311c45e872d0de21e4412c81cf1a050d4e3ce807d0ee60d4c17c8ea7188e1d8c451872d0de2073c23a88530e290be617c878e86a71e743b9878106a61d9c1b68399876a1be21b6c2af049216a4217847b0d221a54325868f0c52370c382809d1af63c821a9c79d00fa1dcc3c08325141a311c1a9836d0cbe384c6aa8ef3076a1f721b6c249055e0c0c37c81cf0e650d4e1928a0d0016001c3b087250dd611841da81cf08f21a7433082f31f860acc38742f9864a0c9c003843f095e0f641b642f381aa028c75580f3055a015c310407d8f3a1284248807d0ee60bcc30682f90f2e165c7c0877d09d23c646a442f98f2e1e7417c8cad0e090be612d878f07721df203ec46b04de0f7c03e82f901aa321a17cc07d05e61dcc3c082f90e2e1e4c3cc8d590dbe373c1e286f285f301f43b9878105f21dd43cf8719067e0ebc20485270dba19dc1cc805b0de90be603e87730f020be4389871f1ab2149c36d86dd0cde19dc35b83530dc50be63b9849d05e6125c03e853b1f021e0417c8781000e01a42748bc51556149c02d86fa85f31dfc6ac86dd0dbe19dc6e78ee70dfe1ae437783ab083901f63be82f30ee6001c03e8ef500d635dc07b84130bd6378203ec0c10f0212d43c187050e3a1be470686350c3e026c06982b3076200e402d863b19fa3b7403e85510f250bce3b982f91fa21284137849d0bb23bd41eb86b905e60eb438080010df90eb6151879d011a1c7217cc77d0f1e1e041d6842d0ee6101423d869d0cc2320c3a886e91bee0f0c3ae82b305f21c32202c781075a10b439e86e70e6a13bc1588be3037a1a9c202870a89e7323c66481831a5513be39e8df70e850db6025836c89d7045439d44c981a613aa25ac4390e8d0d4e1db843309d20cfc1a944af864a0c9c21f83d913b50e561ca892503f2080c576447581463a02213cd0b084e3b0474c44279a16082c74c441b841a2dea20bcc0d194e05fc63a4409856a173429385e0880b378c39b43f9864a0ca41c642f99bc60be21e8c46b07830364673439d887a0fca1cbc47101b6339a1cac92514da07dc1008c1c86ff1ab47c7434b92aa11d219ac2571d990a2e20d84170a3205dc145845e85bb143470b419d86fe0d2c16c82dd05c20cd44748903121e1f144708e7d0dbe384c6a7819d10210cd619a890686ff0cd448382e106fe243a1c7c09d1ce50dfe16c82dd055a0dfc47487c511c223f42e685ab084a3dba1bfc34b12050d762148b4486970d2c74b88f086970b841a5890d05c20d2c3ae875b06ba120c409435d85ba0b841a588e3066a242441587c686a30cfc791434b85ba238419a8907069639f436d866f0d1e16ac1a8842705ba242c2748e3f047a200c2208ef90f8a00d41de8e7700c223da1a9ce2d1ced0d461a8834b066a0b7417088f911be1d343a588ff06a6120c40543538b56) (ReplayFast.packedGroup 6 0xe8c01046a78a1a148a19ec5cd06791a9615f82c110b11a8e15e81b71b751a861fd88108d1706dc0934689857e3cc2343ce5503490e6e15f852d034a0e6c5a4444f848e113a342c7e31116241c02c89a3130a1504036852d158d1a061dd8978867b14a415f833c844f192c32982268cfb14e46b546798cf206f40e488c08cf31f0c0db87bc8ceb16cc2e982e5097519b64e589c68bf318342fc45939586387463140db85ce036c14e4469865211a213ccced18a608946844227844e064c13c448985721222282cf211cda3b0a23ec1bd086e096c15b809d0b520c0c2828d810cb618a41028f2088bb0aec14c44218c7e03f21cfc33f0b2503e617480ad0b6611bc1e986a11db203e422d845d073e370423e84208cd7100c76d40a5814a0332333c01f18bd18de2a78cc08237149c08d45938382164a1f8c3f11eb5189e0e68e3688f702fc30c43a987520082227c2bb08620bfc2278636817b10c46f982470cce027436d86df0c52384c05e807708f5113e2248626883f390420f8ed2889b113c22643f183a60fc2334c2a101a637aa333cdf3048e3a1a226c44d1dc1198e331898b0a56243a331c5291099195e080810312220dbc09786e50e520eec39540999b5a0262328c275007d193e24984a30b3207ee080810703f50936095824f049a1fea324c43119111906095891a8c4305fc646461d96c22ce40bf8b7686db0db431081850c3918863108c2289cb139467a8c15041e341a31ec219195d18ee4da89f5040a27fa319c9f7136e0814500417182e224a2318cbd504322b92272c4e5183e080c68a41718abe07dc0b8462d830a319a0d0cc8b03422aea310c36d0302300230ecc8502fe32fa30dc61b0c3a06140c58b4e8c3b2c940c08b228c372cac5aa817f16d1186679286191e92332230cce310302302a1d0c32706520e84010427590c209d430c8181031e2fba30ccc0503122f8213ac86110c6064413a46179b2a0e82308c611182e31f40bf8cb28c231844630818b17c918460c2818117f117ee5eb8bd903022f722dec5bd188a05fc62545bd8316061461f44dd89ba3caa0b8c2d102e216de2db8ae88abf16f42af45f5839a3a6a2c0c00f171d157e2af8bf8838f042c0e38bf880bf017c2c045e1801e17ac2f08b728bd7003c5ae45e182fe2cd22eec14f021d163e2c78da28b87045470a45818b022ff22decc5717ca060c60d45b785a2060c5784475961e11d457a45a58a2e117a2c0cccb030e31920b8c17102fe16022cec219160205fc57c4591963e1644107821115e9164658b8219183d163e246817a80bf017c616817f1921017e0c1805e8b03157c1068af70aeb061c581455f98a23182168cafb15ee0634573420997862ecc1aa8bba840f35340bc41ff8b9e16042fd41f392462fa404b417582ea07cc29f8dab041107ce168817582ea07cc5be820704162c9c79b8b8283e707d40fc81f317423cdc5954175970e2dec0ba81ff1e6e2e42104c209170e2cac1068ad884130824594821315ad08261038209159914fe719853f042a082c594453f9722081c59c42d185a23cdc55742d19ee6123c08842cb848a33ba163cd0918420b1c107820d1a3236ac58c42c79a1230840fa8cf685870b0c44a8897058e227a161c2d105960b0c45242d191420b44455453d8072294a297c607090914661e484848a0f174c14e4505837a0adc73844f78a96154c5b944ef9c222ca41018b9089cb07d40fc8c3c89a72c845968225164d0e4e1c980bc80eb01cc52a8aa900e22dba039c07300ea01dc5204073949601cc55144bd897a0afc1608856897b23cc15e887a897717ec2b485f4895f08a47b98396895b346c64781a318b111e668d8d0104ee323a23acc1f03ee3052234c32700420ebc29c83a888cb095c04785951629118e25e84bb1c29090e121892e885b10bc2128992884f10e43e6441d887a1f3220dc2b711d110261f18850880b0f241bd8ec6880328dc51e85bb14510fae2848e9e87bf106420580cc87b7057c6cf4131895a04c426884f087b30f841ee84bb0b390f461ef83e309c90f162058f408787134c45386310a5d0f06245848d0a790ece1ee845e875f001c033429190ee00e43f9413b908a04ec48642298d560a441148aef041e2c6a1cbc3971d32342a1ccc00300cd0e5e756842685231aac114820704162bca147c291051d0cc6234805913ad0c7e1ac8a9085f3067475542e186b20cc216fc2c1080107be21a86d081f7005c07d40b9886e02e205bc435016d059e16c831e828f0aa4687401b8a12006a062c1670189050e49b8020827b282c01041399962008209bc1bd0372232a091c231024504ce218866282570944357411b8bba391c6b740fb896e18f407d40998236026409b81330272300a08dc12b023604f40a18c4c82572f6c5ec814717bd02660958131013106ee238845f083203d209ac201083501be5e98bc10a962f3a034ce41083e386a010c13503de0084072879d0f02001c0dd82df00d21e3c037834f011210bc38286f900b60ed405b8aa915661df41ea860485bf07bc01080e50f3a1e0400380690df212842488f1d0b2e32e41e141bb83de0aa43ce849d0942125c24883d1096a174c2cb81bb0d72118c65c853b17422f441c48da30e722f340c88b38837712d40f782a901b2002c63d40b7876202da09ac7730042))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc0b4836509b6362a1e6c825073e2012141c1cd00720a0a1d3c0d906f60f24030808b0a5e17a41e2422d85e2176c30341eb83d60bc403c8d7c83d707ac11681bb074d08b60f583cd045a0ffc1d38de312a624bc15787e71bc624bc0e982991d2e25ea19ec7eb067a1f3a1ffc22d07fd07ae1e6822d049e1f9c44681eb12150ffe03c899e879b08b442143c383ba2d9a1c0c25b09d200e41de83fe811b02343db422d874e01e4235829f078603642e9803f037608b41d983811b2106ee2e980d905ce03ac1c081ba845b3a5c1e684d904a2101c0e483050cb61a3c314822d08aa19c4553808f12e511565528881011e1b3a116c88b045a2642203c7b70fba1f8c04d808f0d950f36128884110721fd47b087ab039610a425584071f610f0e17882aa86f3210441087f50f5620cc06983788353166c3e48ca303521f3a1afc8210fea0d7c36c43a785e20d8e03c86068593173416441ad87ae04e42b083a080f30e4403c413784ae079203cc1ad00f2180c75388290faa258447681371c7506b61c881ad00f2210c75387e712f60d8c01f41ad8bfa180c19681ac866739546ac41ad835a01e430183d71b220944155803f1bda09a41994363839238ea046c7ab011a1f3a0d6c391035a17f41b187ea835b06b41c8c3d70d7106b62fe8079007e3a9c14f81ad072207245b88a4b07ae36442cd8b7716de27f41ad86d5105d0e4603e87aa8667166c5b38b910392328a12ec25107860974448808d12ad097672e8e3510dd06b614f84e3035a096c03e81c9060a196c34786290b8a101c2d38e4504ba15744bf41ad8f56211c3fa81c90ca901f612d87b70fd6026c2e3407980f215ec2b886030902102c6c8846b119609cc2cd8295001e2f3203cc07d0ad215ec2fe80791d4e1ae40d687e9108a25f401c8a550116188a0d6c057053e242c3f383330116261a0a8c2e31d9501e62bd85770ae215a42fe80790d723a9c0a887eb12fe211c01c8a550762022c4c5415183663a9c01f85a70902102c07582ad1b221ae4235829f0602196c3478295001e2f0c5dd8a5706b620bc4b9825b1c3101e62bd86b900fa015c2bb81b30bfa0a7c03683cd02a206b400087f710f6096c01c83050cba187c03c4363921e2244148c233108d06b614f81ad0b4e216c43c87f5057e1a24219803904b6360432d858d0c5227f463880b482a31ae40a840eb9aa6104c240407d8af615a42fe860301d625b44b787d502761ae441485a711da21d47288455106a01f44b2413b9c521202075c57b0ad206cc2fe829f0d7203ac75383a70902104c6bb83630fce04ec14843638bee00041b187f7007221ea1b1c6e3007221e209dc13b053e1a94180865907f6242a0d6c6d505820c04350865882a31edc35487ea81d715ec35c85e70ae215a40d985fd0a8e0e9c24084131aee054414f8a5514821bbc1b180ea82a317dc0948a5914aa295c52083910a0606b45238151149e096c28988088ddf0a7c37786f1121a211402c82bd1c3e345a378c29f0d4a0c0432c83fb07fa203a377c29f0f521fa41fec24f07f91b8e37187ed06661fc21c9c43704b6026c1c946a98daa1eaa1fec09b05820c0432d862907f9188e4be898907621fa21fec3fd1bd103ae3ec87e90f6a03ac1c88a408bef00043db43a79bfe0e9a2f9c00f14ad179e30181d685c312dc2f3401380260b822f3cd21151617461ac8d1c8b270c9c19486a8828b3794781413f827e164a098c13117f629ec0a28cc08a8b00e452845178c7e3ac2270cd950bee05da25bc4b71a3e0d6c54444b786aa0d5c546432f865e348a129c12b049a094c413448b8be63adc28b44718662216a197cc85030e308a0e2ca11026e071444c41a1891612342a18544833311c479d41978c4635da0a4c5e70edd012e74e804a8283103c20884e10ba104fe0d08199032e2b12098c13114ca05246124131828204fc5464017896e005c197886702611bae261874e8dd3094441646e7885608b201dc7a7104600ec3fc46e39ae61e9202ec05d0f82016403187d280bb1ebc439805d10a9021e043845e8dbb07342dbc2cd172915d62478db885a316dc168817f0ae91b6e0078ae08daf003c5ce45ef8216071459245279aea045407f407d85aa01f42968f3c88ff1f6c22687d686ef21e4226887e86bf3d84421403d9f0a2e1a01bc0370f7200f43e84037807200dc456433f81de101c6df41f18c0611fa08dc5ef06ed01c62748433077a169c08d81f1067e04b4337807106bd11362d385270dae0cfc22646d78b4e119c27481f1067e38e2369c59513491b46187831119651b2e0e58e6e8d8305fc7968b2a844f089c36046c987821012096c4e9025909261248e8d1b851ace0de885a873f0edc274839e8abb13ec45f44ab9cd21702096c5270aba1acc3398df502590a2e2ea828a849b0bc412642e189560b8206dc5d301b50fae2b083ea8d0f0944747428b851605e21b3c2bf1dbd05560aa836689d70bc41348251170d0f0e4238e5d104106b61c881ad0785135e361887888c7118c26b44a5808223a2228cd7509d50ea6223836390b2017443e43338a5a0afc0de86890d0e0ccc32c840308a23e32090c32706520ea2027c363009d02be0578121046d0dd61ba80cf09491b1604d824f1b991aee15f885a867b0cf43e246af9096241a356c0870a211aae1ba8cfe8d53) (ReplayFast.packedGroup 6 0x14ac6b7867b0cc23b2c17e40e9873e204205bc05d004e02dc0748091106503a60e983b7004a35a407480f30362211a079c7f7025a1fca074c83103621fba05bc05d004e00942428de101aa0f2420980f510660a7c15681d306020ab432c8117108d01760138025090a0f5c4204027816e009c01280e9007202440e8859b04e62a6c5f9805d159503a60128d6912be10dc04881d101d102de0128de1087205a401380b70072166c1398a9a816f00940138d6912c1009e0dd80f3023a0a7c013809103b221f405b885883b3026c1278039086a37e47d64027807210d412d802683a3009449141bb804a35a408e86e90376074c2a382ab1cbe09a41e141bb81e600946b481bb12fd03ce0128169023a3dfc0128de10826035407a82ad01e6015c24283ab03a635a414f86e91d0a0bea0e3c2691d963452074c87112be25644ad809b0b2a0cd412b808f089639d46b280e88377258443c8e3512f505be44889a5026e262a0aac96d12ca04dc43a411d804a12141eb8de10872034e6138f86816f0704295811c8123009428c4071908e20844208071105d01e64bd8987016e223202fc4c90f89009e1de8fad01de13a4335865a804b017c0488025004e03044144061805235e2013c02700be009404883d70d7220a202fc079016205a402f8025012200d44b587d510ea3a5c4b0809b12da018412b8439067d017e1eb8091004a17f44b7896d0b4e02c403c805f10ea026c6c8853312cd00960aa80c1004a1eac14f8079006a05bc0dd80250fce1edc7498392804b071c0dd81d302de0554060802500f200d414f87f510860944182865d0c3e034c41983c903a236441af41d181220e9a0e3c1bb02de01e401a829f049e3eb432d8629016a023c7d6865b0c5202d4044866f0d1e071c446899301361b0c722897a838f074c1c9838109ae11520ddc02502de07b40aa80c1004a2104012816f00f200d414f888b133e0e4c0e4803e82df0554060807902d33a5c08641558122181c012c3910049017e753810c804b17f40128847134a01e401a829f007e055444887eb03920e4a013c0910c0d0096013805f004a01e401a829f007e1f9c421888d03920ff202fc079021a3a9c1164025804a009e22085db01220742012c02502d2176c14f825c804b02442ed86071d4e01e406c83ef0822102c0268025004e001c001805302d211ac01f829502de017c13f82ed002a38840b1815d0bc1017e12880530cfe08e411d816302ba0a246db805e82df0b0435d41698bb6024419680910bb6181c0aacea700f2043608680070099043602680050046065a069c3b71ba101860308e9712ca258421984e903b1024618583150c02180c1548091133e268c4a884670b4e034c420843704ae0434775892b11163a5c11a82cd01363bec4bc8985144a0d42069c9a312a21104755888b00c20b3434240918552180c3008315062e0c2c03c829f01a6269401f8091108e095c2fa87ea812326944ab86b91d563f4c44889950b361b4c1f689331d2e2c1c05387eb12fe02440e684e90b5e055467140d38552180c3008315062e0c2c03c829f007e034c0b7846b1d2e090c0b481eb128e20e4789888082d33a5c12183e502d2166c1a4846482d310a41f28e97038e05a20b7c953108604344978dfd0375034e069816f0d720eac2208e971fa601844b9844d130105be06986b907560c2c755803f0552180418b83e50b36110474b806102de07342ca8ccd06ee0b3449d844d127d034e1858eab007e0aa418a831700f20a7c4a987e7111a073416680d3196a1e244978e63160e029c2cd80910b5e33342ee820f17f907ae21c845103d5090e6a98025009907ae1ee8053009a3bbc012846282d3208441784db059101e60f58243048a05a403c8d7d04ae20a2122c24303d625b2121c60105520c2c0b48079048a095c1858243161a01e40b482a90c02091474b82830fc225dc1b2853c85070c2c1218b0d00f205a415483170c02091474b829f06c61f9c141888c86c71fa44be88db00720734525428386c600e414185b712710d8e5298a4b059a231a121c07902d20c2c1548601048a095c03c816906160aa43008243048b08f42038e97038e10e4030884310821eac423882f104201c60388832838f3a5c0e38b0d108613644208847105e20847df87f4846b11ac030808b08161044209823504721ab426f41c79086091440b41bb933e254c3f3888d0dba26920b7c47f0fd505a60e3816f02d206ec15541c782d207ac03c896b02de03040b481eb12da21d43ea88291d2e071c4b08d91067f09cc19f40718b9a01c20f2c48d0c99071e74b83c912c225940f287d482df0d8c0b4c07908d60c2c1548317062a18040e3816901aa0bcc25584b31ef505a603c830b062e0c5430081c7055213bc228816902de235c3f285ef117505be445816f12a113be03c830b062e0c5430081c70957166c6138b9086cb26844a782cd1111071e15484ab096a071c6fe836509673e24054436588a23e7c04484ee838f12ac0b48451080e0a7c25983651002071c3fe44b3895611440b4829f09660d9601f81c706ca1eea259c4070552136c5c4416988a236440b484b28957101c25544db90420b343fa44ab853e166c2558b911ec20d9465144ab8fce0d94421440781c2031a1ffc2731f410d9674d8283149d05be1668b8882d3)) (q (ReplayFast.packedGroup 6 0x840908479181e061c6d2827081e7001c08281070526128c24f81010012040c24981390e9203cc18c82c702461d7c110827881e7041408184ac809700fc082810100961862061c2a50ed5012e0828101007e09d4249849f07120db41c2838b0a4627c408380f90526128c2b585ff0b0e17640fd84af01ba03cc1d980c3003e012a07cc03f094604140808107028609d407c830f0b0e0e5a07cc03f0926127c2518499000a03e4152876b05b21bdc03389e30e3601640dc8aa28287050c01f84a30202124c0838311061a03e41cb82a50b3e1e2c3b58f1d028e0b6c16b87030e361e8416987648287128c0808493020e04f418683970b3e0c44491413d807e127c0828101092609d465d852281f300fc0828101020e30ac6808c8f0c3207d40bf830d01f104e608281070526040c67b8c77137a313a090c021007e0a9408281070526040413b82c70632346a010c03f054a0414080810718ee2f9c0fa8c7d063211e2005c0250f19001e0058007093a124401f852302f201c2005c00702421d1c209802108da0ca419384910ea60f2c30b803f02860ebc1ae80d51dea0bcc6ae82851b461862003c121096a001c01083270c1a1d4c3044007800e048425a878e800f04843a3843b0efa001c53086f8800f04843a3843b0efa0c945068705007e1e7424e800b092e1244003869102721d9c6fe8e0f027a1e8c0bc8469001e1e5c29184fd1f4d04f66fa879d0ace1d6209cc1210e8e10ec3be8325141a1c143ce89130df10486090849d092204e429181ad1ec904863ac8121007e04f40dc81b70dd904f6010814907960fe478c813c82933c64090860d094212442cb803f029229aa09ec121094212442cb813d06be33aa09ec6090ade04f2090c78f02de0484010846d0796164c1d083f9075e0d742b0816682df04843d187870f3a008424e84910a461e5c37c83bf18721a5c35b83f9078e1df42748f510eb104863c383650f2e1274248852308c21e7401f80210df207341df8c390d2e1adc1fc83c70efa18bc292812100ae05ba1b2c5db06c90dde1688929040a250a1b2c021064e1d4c3d143638322302a1afc5730ac60e821aec021064a0c9c2a18563116d091612286d682cf03540b382f286a32fdc604820515d105260a481cd03961bb2166c2cd09e631cc0c48ce8828700840a183cb0b250d260078b9d16aa1b045b4433f86fa14341c64227847e078c150859506ba089c124427d855e078c17f86590cbe194c709827d08ed0cf604882c105fd0cd67888b3a85fb109423084770d2a18a437342fb8c6a18e433b86e1073509f6225844904f90bb65bf860885bf358422942538366094c12e42cd89e606040c78ca4859316e41648c3b03122fd2164c1850322329214bc0950f190a0e1db83b112b904b60968cd719be152c670412d825a15542a78ce4825b04b466c425d98fe154c2ac8d4284a715442ad8d40835306a456b4245824e06042f542438486062c0c88b7284872c940c78b348473331c61481770c4108d679985d508bd08b66ba85c281ff044c79b80fe844704047c4839483db263c4cc41eb8aaa33020f4c0471e71029602180a483b3009474541d1811e19220e3c86f12ae20844a582d3122d07066a5811c837702fc1c641b1964e07dc59441af8a1214ea07cc0f91a1906a61078acc82df0efc313416985c6168a0aac529111d05465c98b8504462d32096c54919b5047620885ad0f99045e0948252817b0aec05e40f986161b4207ac0250c1903ce1d58656819f175c06740f1841e1672074c5bd0bf50266094809881a7198c35789a2816f0b0405b40c5801e2eaa048c2c1012102de18080918cb20b7c6c68df50896112463c408d85d23aaa03ccdeb089636ea038c00f179d017e02f896080b7016c6ed405f8faa0554414405d8b36328c5ea40279bda24ba012c02517d2009a02dcdcb1cf1009e0128d69004e32ec24283c900b61eac154805d0f6e1f5c3e787db0fc6026c02f405d804a248c6f08413055237f406a80f51aee3c5c62181e90fce095c0d4405b804a009c24283c907560aa465d8d6900e2017410d882f0fea20cc421803f1042016c07888170eaa14946b7867b0c8a06bc408405d804a378402e821b004a248c01f81cd011a264c0478078811b166c2118411011a095c0488039026e13a45d48bc71722031452d409192e225cc42f808f0c4a39d2046c59b154a2ddc12b851c80bb086c02e888a80e30094013848507920aa465d8d69011a01c4421408d804a009c24283c9197635a40128de10826248c15480d3011a0094491859b053e2f54552803f039a3cbc04882cd02de25fa048c93b12a604dc49f408d853e035407a82ad033a0704797405d92f2267c09b8984804f017401387d480fb1edc72787ce80bb009c3d5809100ba009c14f807d011a1f9a03ec027004a397c0e8807c812300946f08439090a017407c802700fb166c65181c680bb009c02e829f00fa1f9a02ec025004e12141eb87e300ba0a7c19e405d804a378420980d501ea10e46f68151194609a47134027804a35a401380911046209c02e848507920f32048c027108600946b4802700ba02dc0748091105e151c14f8379004a397c0e8859b1d9609a468a8aa5052e2482074c0251ad212146f080d501f20f2420980f51aee20bc15680571066074c14f80e9101e) (q (ReplayFast.packedGroup 6 0x252a02bc29f032e3f0415c81c7032a122432c865f08963634709860f044a088c1f8805b0d3e241402b84470cfa23ba111c2f1044a382c1118197038e0a7c244844b01a208fc23782b91b7637ec2118a1f0fb908960cb81c70572065404887eb032e0ae40e381950cb2363430780570cbe384c14f84890896024402d8e2f0d3e262c6b688f28447065c0e3829f1f82088c02d890a8447065c14f8fc113e61ea20e3c29f032e3f0433c4197804a240c0db829f00b61f7a017c3dd0126065c017819880f306f403c41b98b1a381c552419d8986148a0cdc4c31b6104b609682530aae09720b4cdad022212fc2be411b9aea0e32065cdd707d102ee7d78e66814b1f8c4cb80a50176210401e8be881773a5c4bc80cb133e222c21a80391bfa3bac005892d013a092c04483870176185436685c10b1a1cec61340cb80723a5c2428481082602c401f888b133e3bac6a9810d04960674188830f037229e2052c997014a120421f80cb133e25e409b89851b2205a2065c997014a1ae442040a5932e00944cf819b038e21043ca84411fa60f244c28c27023622e413280a5000d028605080ca838f071c4cb419b932e066c0e3c3d312f1066e4cb899f026e0f244c24195854e39e202dc2b700b5057e1528950807b222c01e80fd9afa183201ec0a31c4600240ca8604803b0814494401382ae057c0ae814d0252007c12f81c71aea364c1f28223061e08b45cd823d007a0f9452880fd197a312c009801d044a145c33240fd87ca2e5c00986650c7e2d0c0cd80fc845b32a467b8cf9150a313c67d80130336108433241c782ae099400f825f04460c3c11e810108a20a944a980a9045a10ec410894b038e24ec2ff83b912a1088e79681770599037606e8db68443088c1108cde844706040c78c9e8443062463541fb801e2cd20a2c243173a2cac0c68b68800f001c0a24141800e05020ccc0070331065e003819683eb001c35541ef800e0dd20f6c0071d79028600380a083c7001c1a341b5800e14820d8c007068906b600385308103001c0404093800e024a0d4c0071e050656003848282e3001c2d8416f800e35c2006c007001905ae25b8a8a82d3022c1e08db10809059e140827f02e10546249850082933de41e2414786fe00fa0a1c143028e083417a4147972208645944135828e04d40d8414795aa2b5c0fa8acc828706a4571412b8256093445740f1804a07b2043c0bf1e5a050c0438e9f01c200fc0a38b2516ce03c41068b04828f00fc0a3817f029203c4640414982fe08340788afc828f00fc5948acd04221872043c50b091a3cb41c281430aea00fc15480e10b322734043839482873cb42ba81431e4e0c5c272859105523dca054c0070151050e2ba838b01c2161c1fb40878812021a09ec14b022104e659d818516c504861028b90820f041c0908cf1040a3442090c107042207dc6824107963a2c2c0fc8b1282070aa405640f984022e02079c2111285030e0708394815b365c06f85a4813301c401f4021801e2eea004c0090ee2128c04c876b00421c0c05680c30e36050c06c8105020e0ab416085070f41030e05680210e06128c755841d055a0482056c0e10271008609c80e1004202b43c286b50f3502b6056871b0136093c0108f891b3a1de40f786f6815b02643b58139053e00842518103020e030c227876505c602b411d84110f99026609c829f004203e438184311c9e093c13e871b0eca026407987a081f302c40a3871b01f204f42518142828f128c159813d02871074090c139053e008425181010926041c2cf878502420e5209ec021011202543c28e4b0f3504e625181010926041c09c864f0ed6050c38d8e4f027a1c0a0a1c64f0112008423980090202041c7c4879b1a5a0e5c30480990eca09a425380950f0904f604a859f1ed504e6010813d0272168c15684a3093e1264249871b012200fc1538301036e278a09ec139053617240b487651bba0a9c01f413980961e82091c42f05821372090c23d1bf503e615682af05620ad407c8eab0e0d03e604c874481e73a443cd40db96762e141018bd48187041408380db0f410086010878a813316cc081810705d202b411d404b8ba60a6a010c0250946040424981070b323daa00ac2a106650026004849f0042005418a849309460c5c01f81050202041c2ff85230b32157c49481f912850026003849f0012008400a83150926128c1858123062e040408181070552012c291856b02d60264397872705860b2c391404b8042005418a8317007e041408081070abe24a407081f705a1005600a804b0042128c24980f3003e166406180e1161103ce010810701c2088a00ac0f3007e04040818107002a03e408584d281f30054079804b00421c840ca81e305521c9a00ac0f30096008401f8307002a1c8407c81b90dc903e601083070096041c4a44015820a0404081810702160904475855f082e2fe44fc81e3036a00543a440f3804203cc1838101020e038423a40f38eca012c01f823104be040439885ef0ded030e010803f020a040408389291286081407082d08097001c01084a3093e002424983090626048c3b280210626040c08381508043128c08080090926041c010804b124607cc12c404b804204f425181010926041c18c8599072d008601f8105020e03e414980c3093e0404249804b01e6) (ReplayFast.packedGroup 6 0x5e414a81e5145228ac2a48a2682270204005411182ee0b22086cf33051e05da075c5351aad03a612280e9031606047968b2281d32d3c0c28f2d164902d605a861881bb123c6a540bb82722e8a04dc2d5013502d679682cc81370fec34889190896112405d407585760c0c32c865f1bea384c7b88df280bf2e8c5e781911675014e2d681c0809b39ac181403982f61942009c013007d009e00481e2803300947b5401587521f6471e87b48023004400a8cbb0fa9005600887e700320054008803f004e1edc26786d4804f006400a8fd1002200fc1eb802501d63a9c6c883ef054e0ab4058810d01aa10dc12d802705c61f242678ca30491009e3eb87cf009a173430984e302d612dc2e840199fa200443f5401587ae1ae43d580119fa232ec1968015105200541eb8fd1002232ec00c8e9712c23644005803f12de25b423385a7004e24746f68ba6804f259c4b6808904960274139834c8033005474b8fd1002232ec1968025021a15144b040159eca0fbc211840b1d2e0f5c6c88fd1002232ec1968547004a11ac01f801901d603540e48129055a00540138b690ae208d436b402783920a8c013895712fe37b414c8932804f002c044803912f6254c22e80268073096c2d383031b0a360432c865b1bea18a464985df016a13342e580390eee1dec1918972802b072415380151bda210c40b8f61049100564218847002a2082026c38302920cea016c9c7005a06040c48a1c805b283c0c18a308023014c1eb86b91eca0f5c1bd802500220e942b485610a8600fc6ca8d7504e900461eb805f009a0dec0088e5b073215a42b08565005a150c00c8d7502d9017e1eb843f1ada0d040e58a0306e5014e029803700da0f5c03a805f11da23dc30181f115920ec447840759fa20f5c4b7898b0c0607c456483b112fd017e0298037197621d44b689650b4e0b5429682df0bc5014e1eb8fd100a600dc35c805f10862234485898701360bec7a1405f806e017c03a81c7102101d62d382bf0a5a06942f286df04b6373c22987f480bf23dc43f8233106500de01b847080a7243c44889a50d720a4201dc4fb02b235d41b740378662275200cc3ef087e014c2078cbb07ae00947e88485007e075c101803b0ca2158445b80750ad600646f6805f006e04c203ac02504d61904308405f83ae014c03680750f7500ee08981111b5a06840b44019807e32ec0eb802507ae0fbc21f8203090a3f44029840f0816151c235865113360db428f838b0ac222dc01d800b027603ac06e8c4300d6288c01682eb1ec60064074812f043e134408f86430d1a017c45a806186aa0d6c538818514cd017e25b8239095213c201dc1d700a601b402f813f026212dc44d403780a6018413681c3054e00dc01d405f80be0a8c43787cf12a6208449f81371275080e235829508160fba0e5c83b0aca35a20e3ce3510b5070e531818b14f106de5d28adb07ce2eb2016c02d001904ae50c8a1b08bd045e150827c80c3045c095404d809a008c03041b1804a11bc30489c082170d440858aff04062c12085c2010c79033e3188b3a80e701cc189803f001e033c031810f021603c614380f08217043c08580ad0812065e4e189b10402273a085c9c513b2042c4244063807e018c0078195855205da07ec59b083a28342c18db480c700fc031800e81e301e414680cf01be00240bc8f33091a125424d83b303de167c4e189b10432279203cc9c5136608044e84073807e003c103807280c7033c0318079040e04d2068c48d02f1033e140817680f3058c0ab8d9501be009403c828b02f23ccc0bb85d50976123424d83c50b320fd430489e9019d01e601280791c16281c2fc8f0b04d101e60128078819f033c40d89b306d2274203cc60b066901ce01f800f026a018e143817680af0bc402b826f0555016e10886da80af015c01280011331015e02b8063007e01cc0db81c300b6098c000889c80b7018c02d805700f203847154079814e01e4731859b016e177420340b781c2050a03ccd63046d01ce14f80b700e6016c01f805700c60bc4012807901a218247be86750ac2365409340d180c6016c02b829f016e00fc17880251cbe269412883050b42197c1318e13117e355408589950a4e2cea03cc2f101fa397c00089a080e7016c01f805700c60bc414f8547039602dc07e8e5f00e6098c5c98251134901ce17881df16f1015e02b8001125d016e02d829f12a61f3c21788e9057a01e2031c06300e603c40ca82bd01a2000447d40f181a2000441b40d180e600fc14f842508c21a8c17e881080e703c40008025107a24044c682bd0d05018e0cb802500e63e440cb81c700e6018c0128073107d018e14f824f05fe19646c68d170d8a034400480250362260c0318902838f01cc02b8025124e0094039883f004a01cc178860d1cbe00944cc8e351339024606c8ee880e702440ca82bd053e093c19e82f1004a071c48780730c1a397c17b4073832a0af43e2803f0ba60bc40ca82ad049e026c21880e5004a0a7c0e48e49072639bc32f80350112384c08e8ef31da23c5425d807305da01b20e3c091032a0af448540918122211c23783dd00ae0bc401288171efa397c01f860d10220a5433a85610d15024614f82c101220c04222803e832f00944a58001103e39fc0cac29f0862026c1278f5680af015c01f405b804a)))) (q (q (ReplayFast.packedGroup 6 0xa4796802900ae05740a680e1025200ec00e803f022a081c6ba86db001e049c2f5812f0be62d1c5e68bb30672064c26886bd1d0500a601f803b0052009415580d901c201cc02789c51386018c01d80e100e6013c4e189c5055603640d082891b6d013e07082ab01b200a4012804f00f2065c031c60904d2382c17282950539013e03f817f01c20aac01d827f050e0684031804e80ff0384155803b164a2b4c100821916ca2ddc13f81a100c70fac0314057807e015c01d80e1021e01ce0a181350b120682027cb6104322b4201dc03f01c200ec02780f50ad20aac031c0250c12166c08e8f14807700ec031810f016d015e014826c807703d42b880290076015c13480f50556009433a860880c703d41558029004a182433a826880af0384031816b171e0834570403b81ea15ec2b48571009e00a400e8d751262052c0ab803b01c201cc5e58bab04122d1c7a781ab100d013e155827f01c2013c02b8281005201fc0398ecf150d01fe02b806303f603e436d4057821e04540ab8063020d013e2b881dc805300943048029014639041554029804a01fc02b888500fe013c02b888d0052219478386cd0cc2094402b87b71c9200fa014c0250c12015c04880291101024602b888d04a20a7c3db8d550d3a1984359830480ff0094304846f014e025420e85cf00fe025420e85cf087a25b423788750052247432380911269029e4b68d51004a25a4304860d003a166c4b380a7011a21d435887d50112032411e81f704aa050c0638b83116224c4043814f16ee2d845a5819311d903264b38d550d2613d41f4832b0d2a1a3c34886731b1a166c5e3896d1d921a641ff840304c622c42768961088609ea053c02512d2259c4b68ea51239013e2c68e07037100a605383dd012a2834731843d117a098c0648029009d01fe06a807f076502b6218811681172dec0908ad6810f0a1c2c7405b80b62f32019c6010065007600e803e80a7328c08f401d810e014c0708daf01160e5400e84b9015a05941bb40ad8116034400e408b9b5e038406f808700a6009475783d901160aac0d886090c1a034c2b28f7d03fe059c07e8268803b36bc070808700a60e540b28daf00a603841ca80df010e0024012810b027e146c0c6863b0c660074304860d0b1615940d6806901e5007607080ad03860074168413f9b5e014c070839501be021c0048025055606c4304860d0b1615942b581ad00d204fc079c26704d213e470381ef03720a044a140c381b207d2045c087004a139a043cdaf010e0aa418a805301863d7c0bd808a80a71afc029831505521024079858f01c2069405640f380a6021c00a8315007e1afc0794053807e07040b283db03461afc07a85650ad60aac143827f1efa01a44a18f1504d2014c0dc41c3815a250a0b2c57702ca077a079cdaf01e507066d786bf016d06e60dc805704e506960d28a2d140208344df41a5834a083c10c89b8834b26dc10889fa8347009430440f381c2157c07982d0810f0c542b5808683430aac14385e083230404082865083070a0c4b183bd12b105f61538ba680eb109403a416d88c207420b5cb3501c201ca0a0c015162100ce09e8033007e0094270837f1246007c0874033879e00cc09e848d01323bc40bd413d87121212019c00900220094190816b006604f450481411bc100ce0b6816b0e9e025c10d846f1bc212140ed8e57029600cc0b78f3e82db17c40ec416b82d600fc012848507120b220b5cef102fa122a02cc8e90f9e01644374169863a005418d411f8d621f72066c0230019025e20c840b1b3224c4066811f1b320f8405982a908123b1404b81691e5a041a04bc3dd07c6025a08fc9311b320f741f183df012e36641ef8a091e5a0f7408d8da1023e05a408a8a33145228dc4d3840106b220b20b4c063021d052626a87b2823735d408d414783d2003209fc9bb147a0814510411f88b6038a08dc10107c6102c0878da3097e0dc40064109802a2e8a07bc229010a0e5a075ca69030a29d2074cf2d0235034e2608f1b1b6d03162ad854f075a33140c28c06814b03a41a4408b802a01b62f0803e802b00fc0628317002a02fc0364015862200fc18b80150bfe031418c837f0aea3c242c384ae802b031418c8317002a00fc0a3817902ee03642ea8f330d360ecc40d853e80db0dfc34d8295006f27844e1819113a5005600a85710c0900563018601002a00dc70083c90116364436440378a6a16d404540158c06029430080c506220c5c01f8e9700da03dc00a80bf071203ac01b85410212047c0c280d31589047e55c8ab70a9e2ad2084cac1157e153c55e406d80da288c0544015862e0c44062846b007e03dc1bf811f052a00544d789ab032226b201bc03706621eda062c03f040e043c0ac8f2d0be60c5c18c8311040e043c796813f029600fc0a48169031216045a3803f031235d406281a30212082c08a8d3482d33cb401f8317040e1b5a0a4c2071e5a17ac01f413f82b600fc2f5803f0dae00fc0c48bc282772a54546818914e904e67828015155904de5ac8b99030a2cc2052c4730c020292019c40f082600ca098c32f026206240c88bea8263326c0c28c34825f003c5e1411f817e36540458e97002211cc30080a508d6047c0bc8295091a126c0f285990cc628e42dd8a3e823f0c6474b801108e61804052846b1b2a) (q (ReplayFast.packedGroup 6 0x4c4b541478026182a0a2c01311d9050e0098934824b004c134411f806e00fa068c56b01a1043e0098608806f35d41c5806b006e049414a410d81c6047c06b80d91b3503e608680dd01fa086407c410d821a2ce410b8acc821b08541098ae2810f021c01940d3817e034a081cdaf00d9030600981d681330dbc013408d97922f041aa8bb680cb1b0c013405f86f63c3c013c027127623c402f808d02060194150882f12f60ac43438de3123d01960328878811b019443c802712763aac1568103011a12c402f80c112ea10b44bd897311e2089c48f406580ca017a013c02712fe017c04c897a8207009c4bf40a5858a344a013c05f004e029402f40278022009c4bd405f80262582013c05f12ea3a4401382bf11c9009e3e582510b7e009c18140a592f225ec1288ddf11e1017e04c805f12ea1f5c4bf80a5123e304c417825b11e203b615f81bd1d4102964ba80990fae25fc1b388f0813302641738eab105e378c48f87d708fa23c204cc00110f1017e02f897b12ea01943d884bd10ae16fc0de8bbe80cb00044bd405f92f6000443d405980260772013c1bd11c9009662e835918b5007e00989688033004c133401581a20062009c015007e004c03c803f002602fc05d40198032007c0328102803f03b47b6401980b203b46744013821e00fc0438013003e006404b846b021a005404c401f840e075400a803f004e036404b89ed00e2130c35340138026081c052805f04be007a009c01300bd007600e8024827f0074170404f803a013a01dc01d0075015e00e8056827b00740c840c5803a031207bc01d01ed00de00e8036805b0074016413b803a04ea098c01d0261004e00e8012800f0074003404b803a012a09cc01d09d504de00e836c826b0074557412f803a359a093c01d1985049600e869a824300744cd4039803a00e208fc01d0439047600e8f28823300740d44117803a37c208ac01d1979044600e8b96821700746924109803a3312083c01d1a51041600e8b9e8207007461540fd803a2caa07cc01d15b103d600e8a2e81c7007407140f3803a3482078c01d1981037600e8ba081ab007465f40b5803a2da2059c01d14a1029600e829281470074647405f803a05a202cc01d1991007e6ba8115021e007c1fb80dd1b45009e00e803f004e015402c805f002a30ac30c8cc91b7a01960c680ae80bf007402c810f002602ca02cc01d004e00fc0848055854a252a028c01d0169012600e8110804f007402a80f510421f3c024886f00a20994059802700b206cc0ea894712a2109423083bf0695014600e87cf115205d411e826112a6245c2d4806511d1012600e805501ea208400a803f1bfa0be477e8eab122e05dc02488a9024a0464120894d061a02d2024c01d01ea01544108297128e11842128dfd122e035402889570b563aac15680a305f21f3c00a82650092199c078815512a1015600a801d1746017c00e803f054a1f3c02a8dbd014901561528dbd01e60ed41df83bb070a24fc49d805502bd017e07c801d00be00fa07cc03f054a00740bb803f021e004c4a982570ead03d600e803f054a00545d140f3803a3cb41c4813681e30efc34040ed831e0d8a02ac56300a902ee00e80ba81c300746908c99030a30ca06fc01d1731036e00e813681a7007405240d1803a11ea067c0cf01a20d5c53b81811505034666a8181192d033e66e81811939032600e8b42818f00745d140b7802a181a059c01d002a0c82057c01d1739029e04e81bf01da0adc7294091803a30dc69381851939022e00e8b9a810f00746d1848d02f20292042c01d0489020e00e861a80ff0074166405b803a01fc00880790066075c2bb857b00d604140bc81771e66175424680d903760f14304846f1ace016c1d983e3028e0cea03fc01500f3007402f4073803a0b22035c01d06fd00ce0a2801d803a0384019402986b2328200ec2ab01c2007457280290b36022400e806b1e5a033a014c089003a00a41fb8d75019d00a61ee8089007e0364014801d00e60fcc20680d300e101ce08a83dd01b20aa42628da91e3606c46da406b807e00740148070806700fc014801d00e23cb429b831300520074018cb63167605fc5bc4029832a00c401482aa8063038408a819501e20aaa014c207003a0a1c06d4025997e18dc6624003890e00fc0018da3002a0064012805e8033005409e400f8a1e148a001c015007e00642288029021e007c01984c7098612fc246800908d607cc00183e3010605e42428f3f07923de403581ed001e04e2014c033004a0064228848f00122fa46f084110052002c1a7810f0352007c05782ef02d1006600c80730982123c018801517d20094014401980e6130400c4073802a01e4491802517d202cc2cd84cb002201ca03cc387090901ce00a89231ad200fc012846b09fe007c0b4810d06fd018e6178a5480b70a3c2d2405798d2062465f404f807608840c781890aaa31a201dc03b0ab207aa01dcd210aae32fa00ac03b002a00fc00e80bf040e051201dc015007e007405240299b12038c0428c7a803b038400e831500523cb40a18589026900a600e8315002a00fc0148143026a178450285851bce0f8c0814029822a00ec043800f009d007601480e1003a00fc08a803b010e003c796804f80b6160201dc08b00762b8c0fb8b82807707e41088ad4803b) (ReplayFast.packedGroup 6 0x60401980bf16ad00ce1aa80bf16b500be0b0856b14ba0d5c5db400b810600cc287838b0016042403e8355021d0066020815f007d004607484f716ea15645e5400b81a2385a001c12d0afa00f2000c1430006000401740038102245c0018143005e096c00c85a910de0104008803d03a603bc0b5825b0016120404483ab017218ac314861f0cb601ec1b08302805f02040a1807500061da448a8019048e012c4368011001600bc01e8089128a239c21585048097050c04089150082012c001408192a602040a1800110dd02066f18075828601d44a58957002200f400184a512a501d6001895312ae096c02080ed11d1004e1bd809e80072084009800312950136008803c8027004c41040238012001a009c009004602042cd800902860104009807501f204d44a98d9904c616545bb81cf1151004e0a18013009902062398143003224543af8001010101d604480748103004c42e4023814e381c04a80ff0219004e77e8007007e008c00940759c96254a009c01300b5006600c8013007d006603a801909622084020895308fa23a200cc86f0032252c4f98fc1103d006610f80750012025421e80a70032028203ac23f128e252c20d8dfa809b21a400089448097091c04e8f9c807b013401e8997029a01044d1804b1082093c48380ed133d012e025892b009a00f40a3814d0136304c05180c6809700f40a68041009a265c04d823f1346012c42084b11322135403a404b857616ac11f8431089e02f40b48f70807b053404d80e5010200f4063804b05ce028a040c09b00960ba449582e701522542025c09b1bc6012c4a8814d01363aac420892b009a0202054c04d10820534040c0ad132d012e02580a901350136065809b001602240a6804101020ab401f824f03920a9c02d8035009900be01781128137026c0a6409f811e0e8a04dc09b12a2222c0208669120d026e04d8123013e24ac0ab8e5e813f222c020809f1cb2241a091c1230299046e0b5811b09010426084808a809f146c027402786d6009a095c4fb004d049e19b8026808b011401341258686009a040c0090101048e091888a81370534445809b02471f8c0018841049e3e9204dc997133e222c4d180410136241a078c0f1152504762a3815682370f4c013403b807602ba07ac161082a046c4e383d10746009c08e81c90302059c07a411d88b611645098a1506aa04aa067c0cf00b5045e539835506b629c208acc99192a0d5c53a407786de009c08a811700ee29fa08bc35506b629f208ac36f004e335c540835719a5043e0c58b2e82132ccc0c58b7080d304dc090835500d218b45ff40e1806e3ccc0dd406380b603841b7802714e6061403140f19a7e0d6469840e381c6016a075cd45152e0d6469b40b3993234ec0c480f280c3016c03080b306ae30c40c28c94816703ac02d406180c2016a055c05b015604ec059835703123252029c36f00a5015e02b812681d32eec5de854d16dd039e0bc806c81c729cc0c4831f1a5d02ce54a83571a6502ae1ad8355151e062453840a385422542012c02514dd01de668835919ad016e03b805900ee016c05580c080b701dc05180bf00b60162051c0a30166016403b40a381fa01dc057818701460504057818700ee00dc051805d0aee0162059c03700ee15cc2b6805c8157056c055407780ee021e1c4808680ef010406f80b300ee02d206ec45701d103561ea80268197000c42040b18bd2051a055c0ab070e0f5401380b301160d6408840ab823e0172052c0a50ab2152c08440a581aa1534085407d81be04441aa808a80d303540788355022901761b7813f004d014e1ac8026808f011c01340418fce010411e80530fd6057402e87df00221f8c6ef87c480bb01740588041024a014c3f5815d00ba08bc3db8473021e031c6f680e680bb010411e80530fd605743d580030fbe1f9c08780690f6e048c2c68e0700b901a60298003096201f2020c0530fce05743e280a50fc60044020825b02c9010602087e700a605743d584b100d102963f380530fd63e540ae40418fce014c3f5815d0f8a029400880030fc601043d540a582ba014c3f587b70fce1f7c08780a5045e1f243d58e6300b9014e0ae80530fcd023e1a0802680d301a4239807d821e0172034c7df0022014c05b892300b9014e03e812f01b2023c06580530f56038c044806904b60ab409987b680d3107c720806905ce055c055853906a5032e04787de80a7036408b859b19461f740018e950fbe1edc052805301961b1c3e2808906560b9415e81b680fb039c03e80dd012a047c1ce40dd9946166c06e407d81ce1eac09c8de300f9039e15087ce814f025421e8f0d0231023e0088009011e1f8a052c7b701ce1f7a047c0a50226000c3d580110fce05743db808f02ee1f3a047c0030f5605743f3825b023a078405387c903ce023c55386290cb60b3c3e2408f8112023c21387dc814f057412d85a9014e1f12052c7e700061eac00882ad02ba05d43db81770f9e0b943e48149014905de26a8caa82eb1f9c156815d00061eac17482e7005e1f7421b87cf0f8a089c3e4416b887e009a017c00b0872248c2f6802e82d3027434886950c9618a411581fd071d02b612380ac8027004c0be41678026060a0a4c0130291059600985a082bf004c0e2415d80261f520abc0130c1905560098964829b))) (q (ReplayFast.packedGroup 5 0x73400a8057009e0edc674800f011e006200ac0010052002c6ca8002800302fc0148041039a002c1c58097012a00040188069139a19b409b8121018a003c092808f014a17a40b78db6801f002c0148027023900060148041039a002c1c58077070a023404b8095013602746d684c301ba028419f801d029e000406b82a3019a067c0a2400b801e00a4005400f801e0054020802900a5005608e800f801e00a400a801b00b600fc01b838d06fa36bc01c401b802a00f400a8029023e006c01f809f02c2033c0178dac807b00a4038803f1b2a01fa00ac06301022824024803e801f00fc01e800f005200dc00a805b071a0df46d780e6802b36bc00a403d801e00a40318081141200fc0708072803700f401f400f807e010405383bd076e00a400d800f004201ac6ca806080d73654014805f0031006e00d81030182056c035401b80820ef41db83bf0052006c02f811b1305029e0148041007e07340108a17142a029c09b8057020212fc04680950001003e25c800e814f00fc02081cd0052008450a8a170529009e0b58026805300a401f40a58a8e06ba051c5470161019e2a380668143151c07a405584de0152000c0c3000100e61378038809309bc024403d81a200f2007c547001d027e1378dbc813b151c0cd409b8a8e067204bc54702a102562a38534811b151c2ba40898a8e2baa043c03d036a0002042c12f0001020e2a1803c810315dc01e407b8ae200f203cc563007901d62b0803c80e315fc01e40638ada00f202dc56b0079016606c8000800b00147a54029810e01642b9857b00f2021c02c803701aa15e42bd8573012e24c402d80eb031200a4031807106b228d414a407193520a52031ca3b052900a664b802914ed0076031801d0ab6154c083406782e202da015c02b00cd01be04c81170229018e00e80f30aa2042a030c0a5015d014e2408011077a05aa025c0ab01c602ca019c06300c20262010c54700b10066153815480170064005803e8033010401f848513da27a40638011018204a4010803d077a0efc02a80d9006614d46db82dd0716174c5e480190a9e14545e9403380de365403840218182008409480e1006e023400c4021801615b4060815b00f1002e0058b7880332edc04c8159167602ec07d40118032004406d803e80230064008803f00421bac504838b177229540298bb0803327744ef829480232dbc01f800b81a6002c00c80851b2a0044001802f825600f2005c00b01be063c0c08bbb017e2d62005c00b005e00dc019818f00fa058402d403384122ecc0b0835714ad00be005802f098600f4007819b0aa604140c08b5e805f002c1c5802f00fa) (q (ReplayFast.packedGroup 4 0xdc001807d0002008400180c1005200dc005805d02b2054c00580fd0116032400b811080070004060802901c2001c0b181590006011c004800d023203dc049859a800700a4000802101c2030400381590022000c002800e8023024403d8130801f00dc026804107760ec402a8059010e260a003c00300020104010804d006e03040058029013200cc037804b029601e403d80f1004a2a641dd81a71efe2032001c0010082008402680370182002c01480e1000600cc03780990296012c03c807b01e2009454c83bb034e240a001c0010182010c0114001800201340208003000e072400f83b50776003c0aa400780020134003801f054e02d2007c029000200dc00740078052000401b800300820eec003800f86f6017c0478617010601d40284007800601041dd83b5000e00a401b800b00ee00d40aa8833049e39240b6865b130218a47448064800f00dc00180090052002c03b800716e22db41aa8044800700a40084001801600a402081cd0002000c00783bd1b2a015a007c029001600040018d95008200a400580010006003c01681cd009e33a400a813d00da03740098bed01120212009c1270052004c04780591b6a1444051806702d606640154015808200a40e680010016013c636803b054605cc0a2400f8052002c000803b0082) (ReplayFast.packedGroup 0 0x1f800b0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21278 : (runProg 6 (evenMask 217) (s21278,get4 s21278 0) p21278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21278 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4965 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1315 26),Z6344,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2221 43),Z7428,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3300⟩,⟨⟨(R u65 Z434 65),(R (R Z5301 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z6824,Z1494,Z1494⟩,⟨(R (R Z2483 u80 80) u110 110),Z7595,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5578 u87 87) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z7228,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2680 u124 124),(R Z7704 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(R Z4112 u124 124)⟩,⟨⟨Z1097,(R (R Z5841 u62 62) u126 126),Z1097,Z1097⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R Z7349 u16 16) u80 80),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,(R u113 Z2921 113),(R (R Z4668 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5010 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1361,Z6518,Z1361,Z1361⟩,⟨(R u107 Z2241 107),Z7453,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3399⟩,⟨⟨(R u107 Z542 107),Z5352,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1520 26),(R (R Z7055 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2518 113),(R Z7626 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3773⟩,⟨⟨Z970,(R (R Z5696 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1677 u80 80),(R (R Z7293 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u102 Z2772 102),Z7782,(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R Z4258 u87 87)⟩,⟨⟨Z1158,(R Z5870 u124 124),Z1158,Z1158⟩,⟨Z2043,(R (R Z7368 u16 16) u80 80),Z2043,Z2043⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨Z165,(R (R Z5052 u62 62) u126 126),Z165,Z165⟩,⟨(R u26 Z1415 26),(R (R Z6732 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2275 107),Z7490,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3500⟩,⟨⟨Z599,(R (R (R Z5428 u86 86) u87 87) u124 124),Z599,Z599⟩,⟨Z1582,Z7104,Z1582,Z1582⟩,⟨(R u113 Z2553 113),Z7655,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3858⟩,⟨⟨Z1002,Z5738,Z1002,Z1002⟩,⟨(R u107 Z1815 107),(R (R Z7310 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2837 u87 87),Z7837,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R (R (R Z4364 u62 62) u86 86) u126 126)⟩,⟨⟨Z1211,(R Z6232 u64 64),Z1211,Z1211⟩,⟨(R Z2070 u38 38),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2070 u38 38),(R Z2070 u38 38)⟩,(R Z3075 u64 64),(R (R Z4816 u72 72) u87 87)⟩⟩,⟨⟨⟨Z318,Z5253,Z318,Z318⟩,⟨Z1445,Z6781,Z1445,Z1445⟩,⟨(R u45 Z2330 45),Z7568,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1608,(R (R Z7184 u16 16) u80 80),Z1608,Z1608⟩,⟨Z2626,Z7679,Z2626,Z2626⟩,Z3886⟩,⟨⟨Z1031,(R (R Z5759 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1863,(R (R Z7330 u16 16) u80 80),Z1863,Z1863⟩,Z2868,Z4492⟩,⟨⟨Z1254,(R (R Z6278 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7411,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3235 u64 64),(R (R Z4898 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4972 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1319 26),Z6404,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2225 43),Z7432,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z459,(R Z5307 u124 124),Z459,Z459⟩,⟨Z1499,Z6849,Z1499,Z1499⟩,⟨(R u49 Z2505 49),Z7601,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨Z883,(R Z5583 u87 87),Z883,Z883⟩,⟨Z1653,Z7239,Z1653,Z1653⟩,⟨(R u113 Z2708 113),Z7733,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4120⟩,⟨⟨Z1104,(R Z5851 u124 124),Z1104,Z1104⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z7354 u16 16) u80 80),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,(R u113 Z2937 113),(R (R Z4701 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5019 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1382,Z6554,Z1382,Z1382⟩,⟨(R u43 Z2245 43),Z7459,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3434⟩,⟨⟨(R u107 Z551 107),(R (R Z5371 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1548 78),(R (R Z7062 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2524 49),Z7634,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3799⟩,⟨⟨Z989,Z5701,Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7297 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2796,Z7788,Z2796,Z2796⟩,Z4278⟩,⟨⟨Z1164,(R Z6028 u64 64),Z1164,Z1164⟩,⟨Z2048,(R (R Z7372 u16 16) u80 80),Z2048,Z2048⟩,(R u43 Z3009 43),(R (R Z4748 u72 72) u124 124)⟩⟩,⟨⟨⟨Z187,Z5197,Z187,Z187⟩,⟨Z1420,(R (R Z6766 u16 16) u80 80),Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z7502,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3564⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5462 u62 62) u86 86) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1586,(R Z7162 u64 64),Z1586,Z1586⟩,⟨(R u113 Z2558 113),(R Z7659 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3862⟩,⟨⟨Z1008,Z5742,Z1008,Z1008⟩,⟨Z1833,(R (R Z7317 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2841,(R Z7848 u64 64),Z2841,Z2841⟩,(R Z4378 u87 87)⟩,⟨⟨Z1215,(R (R Z6244 u16 16) u80 80),Z1215,Z1215⟩,⟨(R u102 Z2077 102),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3105,(R (R (R Z4847 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5262,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6788,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7572,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3635⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5540 u62 62) u87 87) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,Z7190,Z1617,Z1617⟩,⟨Z2645,(R Z7684 u64 64),Z2645,Z2645⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨Z1036,(R (R Z5781 u62 62) u126 126),Z1036,Z1036⟩,⟨Z1883,(R (R Z7334 u16 16) u80 80),Z1883,Z1883⟩,Z2875,(R Z4542 u124 124)⟩,⟨⟨(R Z1301 u90 90),(R (R (R Z6290 u16 16) u64 64) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2176,Z7415,Z2176,Z2176⟩,Z3239,(R (R Z4902 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1323 26),Z6460,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2229 107),Z7440,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3325⟩,⟨⟨(R u78 Z486 78),(R (R Z5312 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1507,Z6870,Z1507,Z1507⟩,⟨(R u113 Z2509 113),Z7608,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5657,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1660,Z7248,Z1660,Z1660⟩,⟨(R u113 Z2718 113),Z7764,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4208⟩,⟨⟨Z1113,(R (R Z5858 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2006,(R (R Z7360 u16 16) u80 80),Z2006,Z2006⟩,Z2960,Z4708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,Z6586,Z1407,Z1407⟩,⟨(R u43 Z2249 43),Z7469,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3460⟩,⟨⟨Z565,(R (R Z5380 u62 62) u126 126),Z565,Z565⟩,⟨Z1574,(R (R Z7066 u16 16) u80 80),Z1574,Z1574⟩,⟨(R u49 Z2528 49),(R Z7642 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3825⟩,⟨⟨Z993,(R Z5706 u124 124),Z993,Z993⟩,⟨Z1755,(R (R Z7301 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2815,(R Z7822 u64 64),Z2815,Z2815⟩,(R (R Z4306 u62 62) u126 126)⟩,⟨⟨Z1173,(R (R Z6170 u16 16) u80 80),Z1173,Z1173⟩,⟨Z2056,(R (R Z7377 u16 16) u80 80),Z2056,Z2056⟩,(R u107 Z3042 107),(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5223 u87 87),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u26 Z1426 26),(R (R Z6770 u16 16) u80 80),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2309 45),Z7514,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3578⟩,⟨⟨Z618,(R (R (R Z5497 u62 62) u86 86) u126 126),Z618,Z618⟩,⟨Z1590,(R (R Z7175 u16 16) u80 80),Z1590,Z1590⟩,⟨(R u49 Z2579 49),Z7667,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3868⟩,⟨⟨Z1020,(R (R Z5748 u62 62) u126 126),Z1020,Z1020⟩,⟨Z1843,(R (R Z7321 u16 16) u80 80),Z1843,Z1843⟩,Z2847,(R (R Z4412 u87 87) u124 124)⟩,⟨⟨Z1219,(R (R Z6252 u16 16) u80 80),Z1219,Z1219⟩,⟨Z2083,(R (R Z7395 u16 16) u80 80),Z2083,Z2083⟩,(R u109 Z3145 109),(R Z4859 u72 72)⟩⟩,⟨⟨⟨Z359,Z5268,Z359,Z359⟩,⟨Z1467,Z6811,Z1467,Z1467⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7576,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3656⟩,⟨⟨Z750,(R (R (R Z5557 u62 62) u87 87) u126 126),Z750,Z750⟩,⟨Z1625,Z7198,Z1625,Z1625⟩,⟨Z2651,Z7693,Z2651,Z2651⟩,(R Z4032 u72 72)⟩,⟨⟨Z1042,(R (R Z5800 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1887,(R (R Z7338 u16 16) u80 80),Z1887,Z1887⟩,Z2881,(R (R Z4582 u62 62) u126 126)⟩,⟨⟨Z1306,Z6300,Z1306,Z1306⟩,⟨(R Z2202 u110 110),Z7420,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3252,Z4930⟩⟩⟩,⟨⟨⟨⟨Z88,Z5001,Z88,Z88⟩,⟨(R u26 Z1327 26),Z6474,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2234 107),Z7448,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3390⟩,⟨⟨Z512,(R Z5330 u87 87),Z512,Z512⟩,⟨Z1516,(R Z6882 u64 64),Z1516,Z1516⟩,⟨(R u113 Z2514 113),Z7618,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩,⟨⟨Z941,Z5662,Z941,Z941⟩,⟨Z1669,Z7257,Z1669,Z1669⟩,⟨(R u113 Z2726 113),Z7774,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4244 u124 124)⟩,⟨⟨Z1152,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1152,Z1152⟩,⟨Z2021,(R (R Z7364 u16 16) u80 80),Z2021,Z2021⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4720⟩⟩,⟨⟨⟨Z159,(R (R Z5045 u62 62) u126 126),Z159,Z159⟩,⟨Z1411,Z6678,Z1411,Z1411⟩,⟨(R u107 Z2269 107),Z7484,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3467⟩,⟨⟨(R Z588 u16 16),(R (R Z5413 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,Z7079,Z1578,Z1578⟩,⟨(R u113 Z2549 113),Z7648,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩,⟨⟨Z998,(R Z5722 u124 124),Z998,Z998⟩,⟨(R u102 Z1774 102),(R (R Z7305 u16 16) u80 80),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2821,(R Z7831 u64 64),Z2821,Z2821⟩,(R Z4344 u86 86)⟩,⟨⟨Z1204,Z6196,Z1204,Z1204⟩,⟨Z2066,(R (R Z7383 u16 16) u80 80),Z2066,Z2066⟩,Z3054,(R Z4789 u72 72)⟩⟩,⟨⟨⟨Z308,(R (R Z5232 u87 87) u124 124),Z308,Z308⟩,⟨Z1431,(R (R Z6776 u16 16) u80 80),Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R Z7538 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (R Z5506 u62 62) u86 86) u124 124) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1601,(R (R Z7179 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u113 Z2604 113),Z7674,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3882⟩,⟨⟨Z1027,Z5754,Z1027,Z1027⟩,⟨Z1853,(R (R Z7326 u16 16) u80 80),Z1853,Z1853⟩,Z2856,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩,⟨⟨(R (R Z1249 u86 86) u87 87),(R (R Z6264 u16 16) u80 80),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2092,Z7399,Z2092,Z2092⟩,(R Z3153 u126 126),(R (R Z4886 u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z5283 u62 62) u126 126),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1487,Z6819,Z1487,Z1487⟩,⟨(R (R Z2459 u16 16) u64 64),Z7580,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3686⟩,⟨⟨(R Z775 u80 80),(R Z5573 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1636,Z7217,Z1636,Z1636⟩,⟨Z2661,Z7698,Z2661,Z2661⟩,(R (R (R Z4044 u62 62) u72 72) u126 126)⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R Z5812 u62 62) u126 126),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨(R u45 Z1905 45),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2885,(R (R Z4614 u62 62) u126 126)⟩,⟨⟨(R u26 Z1311 26),Z6310,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2211 43),Z7424,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3262,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4967 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1316 26),(R Z6348 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2222 43),Z7429,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3310⟩,⟨⟨(R u65 Z437 65),Z5302,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,(R Z6828 u64 64),Z1495,Z1495⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7596 u64 64),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7234,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),Z7708,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z1099,(R (R Z5845 u62 62) u126 126),Z1099,Z1099⟩,⟨(R u102 (R u70 Z1976 70) 102),(R (R Z7351 u16 16) u80 80),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,(R u113 Z2924 113),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5012,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,(R Z6532 u64 64),Z1362,Z1362⟩,⟨Z2242,Z7455,Z2242,Z2242⟩,Z3403⟩,⟨⟨(R u107 Z545 107),Z5358,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1521,(R (R Z7056 u16 16) u80 80),Z1521,Z1521⟩,⟨(R u113 Z2519 113),Z7628,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3793⟩,⟨⟨Z982,Z5697,Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7294 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7783,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z4266⟩,⟨⟨Z1159,(R (R Z5871 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2044,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2044,Z2044⟩,Z2999,(R (R Z4732 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5054 u62 62) u124 124) u126 126),Z175,Z175⟩,⟨(R u26 Z1416 26),(R (R Z6748 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2277 107),Z7491,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3506⟩,⟨⟨Z605,(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),Z605,Z605⟩,⟨Z1583,Z7109,Z1583,Z1583⟩,⟨(R u113 Z2555 113),Z7656,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3859⟩,⟨⟨Z1004,Z5739,Z1004,Z1004⟩,⟨(R u107 Z1819 107),(R (R Z7311 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2838 u87 87),Z7843,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4368 u86 86)⟩,⟨⟨Z1212,(R (R Z6234 u16 16) u80 80),Z1212,Z1212⟩,⟨(R Z2072 u38 38),(R (R Z7388 u16 16) u80 80),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z3076,(R (R (R Z4823 u72 72) u87 87) u124 124)⟩⟩,⟨⟨⟨Z320,(R Z5255 u124 124),Z320,Z320⟩,⟨Z1447,Z6783,Z1447,Z1447⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7569,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3620⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z5531 u87 87),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1610,(R (R Z7186 u16 16) u80 80),Z1610,Z1610⟩,⟨Z2628,Z7680,Z2628,Z2628⟩,(R Z3984 u72 72)⟩,⟨⟨Z1032,Z5770,Z1032,Z1032⟩,⟨Z1867,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1867,Z1867⟩,Z2870,Z4496⟩,⟨⟨(R u26 Z1255 26),(R (R Z6280 u16 16) u80 80),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7412,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3236 u64 64),(R (R (R Z4899 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4973 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1320 26),Z6416,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2226 107),(R Z7433 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u26 Z462 26),(R (R Z5308 u62 62) u126 126),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1500,Z6850,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z7602,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨(R u26 Z894 26),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1655,Z7244,Z1655,Z1655⟩,⟨(R u113 Z2712 113),Z7739,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4196 u86 86)⟩,⟨⟨Z1106,(R (R Z5852 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (R Z7355 u16 16) u80 80),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,Z2942,(R (R Z4702 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5023,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,Z6558,Z1383,Z1383⟩,⟨(R u43 Z2246 43),(R Z7460 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3436⟩,⟨⟨(R u107 Z556 107),Z5372,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R Z7063 u16 16) u80 80),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2525 49),Z7635,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3800⟩,⟨⟨Z990,(R (R Z5703 u62 62) u126 126),Z990,Z990⟩,⟨Z1731,(R (R Z7298 u16 16) u80 80),Z1731,Z1731⟩,⟨Z2797,(R Z7793 u64 64),Z2797,Z2797⟩,Z4294⟩,⟨⟨Z1166,Z6110,Z1166,Z1166⟩,⟨Z2049,(R (R Z7373 u16 16) u80 80),Z2049,Z2049⟩,(R u43 Z3018 43),(R (R (R Z4749 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z5198,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1423,(R (R Z6767 u16 16) u80 80),Z1423,Z1423⟩,⟨(R u45 Z2301 45),Z7503,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3572⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5471 u62 62) u86 86) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1587,(R Z7172 u64 64),Z1587,Z1587⟩,⟨Z2574,Z7663,Z2574,Z2574⟩,Z3863⟩,⟨⟨Z1016,(R (R Z5745 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1837,(R (R Z7318 u16 16) u80 80),Z1837,Z1837⟩,Z2843,(R Z4398 u87 87)⟩,⟨⟨Z1216,(R (R Z6246 u16 16) u80 80),Z1216,Z1216⟩,⟨(R u102 Z2078 102),(R (R Z7392 u16 16) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R u45 Z3119 45),(R Z4850 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),Z5263,(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨(R Z1464 u124 124),Z6794,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7573,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3639⟩,⟨⟨(R Z747 u16 16),(R Z5544 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1620 u87 87),Z7191,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2646,(R Z7687 u64 64),Z2646,Z2646⟩,(R Z4004 u72 72)⟩,⟨⟨Z1037,(R (R Z5784 u62 62) u126 126),Z1037,Z1037⟩,⟨Z1884,(R (R Z7335 u16 16) u80 80),Z1884,Z1884⟩,Z2877,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R Z1302 u90 90),(R (R (R Z6291 u16 16) u64 64) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,Z7417,Z2178,Z2178⟩,Z3241,(R (R (R Z4903 u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4978 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1324 26),Z6466,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2230 107),Z7442,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3337⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5325 u62 62) u86 86) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1513,(R Z6873 u64 64),Z1513,Z1513⟩,⟨(R u113 Z2510 113),Z7612,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5658,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1662,Z7253,Z1662,Z1662⟩,⟨(R u113 Z2719 113),(R Z7765 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4220⟩,⟨⟨Z1149,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1149,Z1149⟩,⟨Z2017,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2017,Z2017⟩,(R u26 Z2961 26),(R Z4712 u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5040 u62 62) u126 126),Z139,Z139⟩,⟨Z1408,Z6638,Z1408,Z1408⟩,⟨(R u43 Z2250 43),Z7474,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3463⟩,⟨⟨Z579,Z5381,Z579,Z579⟩,⟨Z1575,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1575,Z1575⟩,⟨(R u49 Z2529 49),Z7643,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3826⟩,⟨⟨Z994,(R (R Z5707 u62 62) u126 126),Z994,Z994⟩,⟨(R Z1756 u38 38),(R (R Z7302 u16 16) u80 80),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2816,Z7823,Z2816,Z2816⟩,(R (R Z4308 u62 62) u126 126)⟩,⟨⟨Z1201,(R (R Z6172 u16 16) u80 80),Z1201,Z1201⟩,⟨Z2057,(R (R Z7379 u16 16) u80 80),Z2057,Z2057⟩,(R u107 Z3044 107),(R Z4780 u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z5224 u87 87),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u26 Z1427 26),(R (R Z6771 u16 16) u80 80),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2310 45),Z7522,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3589⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5501 u62 62) u86 86) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,(R (R Z7176 u16 16) u80 80),Z1591,Z1591⟩,⟨(R u49 Z2588 49),Z7668,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3875⟩,⟨⟨Z1021,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1021,Z1021⟩,⟨Z1847,(R (R Z7322 u16 16) u80 80),Z1847,Z1847⟩,Z2850,(R (R (R Z4413 u62 62) u87 87) u126 126)⟩,⟨⟨Z1221,(R (R Z6258 u16 16) u80 80),Z1221,Z1221⟩,⟨(R u102 Z2086 102),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u109 Z3147 109),(R Z4861 u72 72)⟩⟩,⟨⟨⟨Z360,Z5270,Z360,Z360⟩,⟨Z1468,Z6812,Z1468,Z1468⟩,⟨Z2435,(R Z7577 u64 64),Z2435,Z2435⟩,Z3680⟩,⟨⟨(R Z772 u80 80),(R Z5558 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1626,Z7200,Z1626,Z1626⟩,⟨Z2652,Z7695,Z2652,Z2652⟩,(R Z4036 u72 72)⟩,⟨⟨Z1044,(R (R Z5805 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1888,(R (R Z7339 u16 16) u80 80),Z1888,Z1888⟩,Z2882,(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R u26 Z1308 26),Z6304,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2203 u110 110),Z7421,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3258,(R Z4934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5006,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1330 26),Z6476,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2236 107),Z7449,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3392⟩,⟨⟨(R u43 Z519 43),(R Z5331 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1517,(R Z6883 u64 64),Z1517,Z1517⟩,⟨(R u113 Z2515 113),Z7619,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨Z958,(R Z5669 u124 124),Z958,Z958⟩,⟨(R Z1672 u80 80),Z7263,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2734,(R Z7775 u64 64),Z2734,Z2734⟩,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z1153,(R Z5867 u124 124),Z1153,Z1153⟩,⟨Z2022,(R (R Z7365 u16 16) u80 80),Z2022,Z2022⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z4722 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z160,Z5046,Z160,Z160⟩,⟨Z1412,(R Z6688 u64 64),Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z7485 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3488⟩,⟨⟨Z589,Z5414,Z589,Z589⟩,⟨Z1579,Z7098,Z1579,Z1579⟩,⟨(R u113 Z2550 113),(R Z7651 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3831⟩,⟨⟨Z999,(R (R Z5723 u62 62) u126 126),Z999,Z999⟩,⟨(R Z1781 u66 66),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2834,Z7833,Z2834,Z2834⟩,(R Z4356 u86 86)⟩,⟨⟨Z1206,Z6218,Z1206,Z1206⟩,⟨Z2067,(R (R Z7384 u16 16) u80 80),Z2067,Z2067⟩,Z3067,(R (R (R Z4797 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z309,(R (R (R Z5233 u62 62) u87 87) u126 126),Z309,Z309⟩,⟨Z1432,(R (R Z6777 u16 16) u80 80),Z1432,Z1432⟩,⟨(R u109 Z2324 109),(R Z7551 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3616⟩,⟨⟨(R u109 Z660 109),(R (R Z5507 u86 86) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1602,(R (R Z7180 u16 16) u80 80),Z1602,Z1602⟩,⟨(R u113 Z2605 113),Z7675,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3883⟩,⟨⟨Z1028,Z5755,Z1028,Z1028⟩,⟨Z1856,(R (R Z7327 u16 16) u80 80),Z1856,Z1856⟩,Z2859,(R Z4418 u87 87)⟩,⟨⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z6269 u16 16) u80 80),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7401,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3211,(R (R (R Z4887 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),Z5284,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1488,Z6820,Z1488,Z1488⟩,⟨(R (R Z2460 u16 16) u64 64),Z7584,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5574 u87 87) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1646 u16 16),Z7223,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2673,Z7700,Z2673,Z2673⟩,(R Z4048 u72 72)⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7343 u16 16) u80 80),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2886,(R (R Z4615 u62 62) u126 126)⟩,⟨⟨(R u26 Z1312 26),Z6312,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2212 43),Z7425,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3263,(R Z4949 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4969 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1317 26),Z6356,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2223 43),Z7430,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5305 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,Z6830,Z1496,Z1496⟩,⟨(R (R Z2485 u80 80) u110 110),Z7599,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5581 u87 87) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),Z7236,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2688 49),Z7728,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z1100,(R (R Z5848 u62 62) u126 126),Z1100,Z1100⟩,⟨(R u102 (R u70 Z1979 70) 102),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,(R u113 Z2928 113),(R (R Z4686 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5014,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1371,Z6537,Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z7456,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3432⟩,⟨⟨(R u107 Z547 107),Z5362,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1524 26),(R (R Z7058 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2521 113),(R Z7629 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩,⟨⟨(R Z983 u87 87),(R Z5699 u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7295 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2787,Z7784,Z2787,Z2787⟩,Z4268⟩,⟨⟨Z1160,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1160,Z1160⟩,⟨Z2046,(R (R Z7370 u16 16) u80 80),Z2046,Z2046⟩,(R u43 Z3002 43),(R Z4734 u72 72)⟩⟩,⟨⟨⟨Z176,(R Z5055 u124 124),Z176,Z176⟩,⟨(R u26 Z1417 26),(R (R Z6764 u16 16) u80 80),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2297 45),Z7492,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3543⟩,⟨⟨Z611,(R (R (R Z5452 u62 62) u86 86) u126 126),Z611,Z611⟩,⟨Z1584,Z7142,Z1584,Z1584⟩,⟨(R u113 Z2556 113),Z7657,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3860⟩,⟨⟨Z1005,(R Z5740 u124 124),Z1005,Z1005⟩,⟨(R u107 Z1827 107),(R (R Z7312 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2839 u87 87),(R Z7845 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4374 u87 87)⟩,⟨⟨Z1213,(R (R Z6236 u16 16) u80 80),Z1213,Z1213⟩,⟨(R Z2075 u38 38),(R (R Z7389 u16 16) u80 80),(R Z2075 u38 38),(R Z2075 u38 38)⟩,(R Z3077 u64 64),(R (R (R (R Z4824 u62 62) u72 72) u87 87) u126 126)⟩⟩,⟨⟨⟨Z323,(R (R Z5256 u62 62) u126 126),Z323,Z323⟩,⟨Z1456,Z6784,Z1456,Z1456⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7570,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3632⟩,⟨⟨Z724,(R Z5533 u87 87),Z724,Z724⟩,⟨Z1611,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1611,Z1611⟩,⟨Z2636,Z7682,Z2636,Z2636⟩,(R Z3986 u72 72)⟩,⟨⟨Z1033,(R (R Z5772 u62 62) u126 126),Z1033,Z1033⟩,⟨Z1875,(R (R Z7332 u16 16) u80 80),Z1875,Z1875⟩,Z2871,(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z1270,(R (R Z6286 u16 16) u80 80),Z1270,Z1270⟩,⟨Z2155,Z7413,Z2155,Z2155⟩,Z3237,(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4974 u87 87),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u26 Z1321 26),Z6456,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2227 107),Z7434,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u26 Z473 26),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1501,Z6851,Z1501,Z1501⟩,⟨(R u113 Z2507 113),Z7603,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3724⟩,⟨⟨Z906,(R (R Z5585 u87 87) u124 124),Z906,Z906⟩,⟨Z1656,Z7246,Z1656,Z1656⟩,⟨(R u113 Z2713 113),(R Z7740 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1108,(R Z5854 u124 124),Z1108,Z1108⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z7357 u16 16) u80 80),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,Z2946,(R (R Z4703 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5026 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1385,Z6564,Z1385,Z1385⟩,⟨(R u43 Z2247 43),Z7464,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3437⟩,⟨⟨(R u107 Z557 107),Z5373,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,(R (R Z7064 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u49 Z2526 49),Z7639,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3813⟩,⟨⟨Z991,Z5704,Z991,Z991⟩,⟨(R Z1752 u38 38),(R (R Z7299 u16 16) u80 80),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨Z2807,(R Z7796 u64 64),Z2807,Z2807⟩,Z4296⟩,⟨⟨Z1167,Z6134,Z1167,Z1167⟩,⟨Z2054,(R (R Z7375 u16 16) u80 80),Z2054,Z2054⟩,(R u107 Z3037 107),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5207,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u26 Z1424 26),(R (R Z6768 u16 16) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2306 45),Z7507,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3574⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5479 u62 62) u86 86) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1588,(R (R Z7173 u16 16) u80 80),Z1588,Z1588⟩,⟨(R u49 Z2576 49),Z7665,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3864⟩,⟨⟨Z1017,Z5746,Z1017,Z1017⟩,⟨Z1840,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1840,Z1840⟩,Z2844,(R Z4400 u87 87)⟩,⟨⟨Z1217,(R (R Z6248 u16 16) u80 80),Z1217,Z1217⟩,⟨Z2080,(R (R Z7393 u16 16) u80 80),Z2080,Z2080⟩,(R u45 Z3121 45),(R Z4853 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),(R Z5265 u124 124),(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6801,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7574,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3641⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5549 u62 62) u87 87) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1623 u87 87),Z7192,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2648,Z7688,Z2648,Z2648⟩,(R Z4012 u72 72)⟩,⟨⟨Z1038,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1038,Z1038⟩,⟨Z1885,(R (R Z7336 u16 16) u80 80),Z1885,Z1885⟩,Z2879,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨(R Z1304 u90 90),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2179,Z7418,Z2179,Z2179⟩,Z3244,(R Z4923 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4999 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1325 26),Z6470,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2232 107),(R Z7443 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3339⟩,⟨⟨(R u78 Z498 78),(R Z5328 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1514,Z6874,Z1514,Z1514⟩,⟨(R u113 Z2511 113),Z7613,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3760⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z5660 u124 124),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1664,Z7255,Z1664,Z1664⟩,⟨(R u113 Z2720 113),(R Z7768 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4236⟩,⟨⟨Z1150,(R (R Z5862 u62 62) u126 126),Z1150,Z1150⟩,⟨Z2018,(R (R Z7362 u16 16) u80 80),Z2018,Z2018⟩,(R u26 Z2962 26),(R (R Z4714 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z5042,Z141,Z141⟩,⟨Z1409,(R Z6652 u64 64),Z1409,Z1409⟩,⟨(R u43 Z2251 43),Z7475,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3464⟩,⟨⟨(R Z586 u16 16),(R (R Z5388 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,Z7076,Z1576,Z1576⟩,⟨(R u49 Z2530 49),Z7644,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3828⟩,⟨⟨Z995,(R (R Z5715 u62 62) u126 126),Z995,Z995⟩,⟨(R u102 Z1768 102),(R (R Z7303 u16 16) u80 80),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2818,Z7828,Z2818,Z2818⟩,(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z1202,Z6174,Z1202,Z1202⟩,⟨Z2058,(R (R Z7381 u16 16) u80 80),Z2058,Z2058⟩,(R u107 Z3045 107),(R (R Z4781 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5225 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1428 26),(R (R Z6773 u16 16) u80 80),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2311 45),Z7526,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3591⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5504 u62 62) u86 86) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1592,(R (R Z7177 u16 16) u80 80),Z1592,Z1592⟩,⟨(R u113 Z2602 113),(R Z7672 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3880⟩,⟨⟨Z1025,(R Z5751 u124 124),Z1025,Z1025⟩,⟨Z1849,(R (R Z7323 u16 16) u80 80),Z1849,Z1849⟩,Z2852,(R (R (R Z4414 u62 62) u87 87) u126 126)⟩,⟨⟨Z1245,(R (R Z6260 u16 16) u80 80),Z1245,Z1245⟩,⟨(R u102 Z2087 102),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u109 Z3150 109),(R (R (R Z4866 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z363,(R (R Z5275 u62 62) u126 126),Z363,Z363⟩,⟨Z1471,Z6813,Z1471,Z1471⟩,⟨(R Z2457 u16 16),Z7578,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3683⟩,⟨⟨(R Z773 u80 80),(R (R Z5569 u87 87) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1627,(R Z7201 u64 64),Z1627,Z1627⟩,⟨Z2653,(R Z7696 u64 64),Z2653,Z2653⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨Z1045,(R (R Z5809 u62 62) u126 126),Z1045,Z1045⟩,⟨Z1889,(R (R Z7340 u16 16) u80 80),Z1889,Z1889⟩,Z2883,(R Z4612 u124 124)⟩,⟨⟨(R u26 Z1309 26),Z6306,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2204 u110 110),(R Z7422 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3260,(R (R Z4935 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5007,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1331 26),Z6478,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u107 Z2238 107),Z7451,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3394⟩,⟨⟨(R u43 Z522 43),(R (R Z5337 u87 87) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1518,(R (R Z7053 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u113 Z2516 113),(R Z7622 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩,⟨⟨Z959,(R (R Z5670 u62 62) u126 126),Z959,Z959⟩,⟨(R Z1674 u80 80),Z7288,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R (R Z2760 u38 38) u62 62),Z7776,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z1154,(R (R Z5868 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2032,(R (R Z7366 u16 16) u80 80),Z2032,Z2032⟩,(R (R Z2996 u90 90) u124 124),(R (R (R Z4724 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z161,(R Z5048 u124 124),Z161,Z161⟩,⟨Z1413,Z6694,Z1413,Z1413⟩,⟨(R u107 Z2272 107),(R Z7488 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3496⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5415 u62 62) u124 124) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1580,Z7101,Z1580,Z1580⟩,⟨(R u113 Z2551 113),Z7653,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3832⟩,⟨⟨Z1000,Z5732,Z1000,Z1000⟩,⟨Z1784,(R (R Z7307 u16 16) u80 80),Z1784,Z1784⟩,⟨(R Z2835 u87 87),Z7834,(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z1209,Z6227,Z1209,Z1209⟩,⟨Z2068,(R (R Z7385 u16 16) u80 80),Z2068,Z2068⟩,(R Z3073 u64 64),(R (R (R Z4810 u72 72) u86 86) u124 124)⟩⟩,⟨⟨⟨Z310,Z5247,Z310,Z310⟩,⟨Z1433,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1433,Z1433⟩,⟨(R u109 Z2327 109),(R Z7560 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3617⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z5508 u62 62) u86 86) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1604,(R (R Z7181 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u113 Z2613 113),(R Z7677 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3884⟩,⟨⟨Z1029,Z5757,Z1029,Z1029⟩,⟨Z1858,(R (R Z7328 u16 16) u80 80),Z1858,Z1858⟩,(R Z2865 u64 64),(R Z4420 u87 87)⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z6270 u16 16) u80 80),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7402,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3232 u64 64),(R (R (R Z4892 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z5295 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1489,Z6822,Z1489,Z1489⟩,⟨Z2478,Z7588,Z2478,Z2478⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1647 u64 64),Z7225,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2675 u124 124),Z7701,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4056⟩,⟨⟨(R (R Z1094 u69 69) u87 87),(R Z5815 u124 124),(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7344 u16 16) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2889,(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R u26 Z1313 26),Z6316,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2213 43),Z7426,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3298,Z4951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4970 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1318 26),Z6364,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2224 43),Z7431,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u65 Z449 65),Z5306,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z6837,Z1497,Z1497⟩,⟨(R u49 Z2490 49),Z7600,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,Z7238,Z1652,Z1652⟩,⟨(R u49 Z2694 49),(R Z7732 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4118⟩,⟨⟨Z1102,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1102,Z1102⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (R Z7353 u16 16) u80 80),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,(R u113 Z2934 113),(R (R Z4688 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5018 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1381,Z6550,Z1381,Z1381⟩,⟨(R u43 Z2244 43),Z7457,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3433⟩,⟨⟨(R u107 Z548 107),Z5363,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1530 26),(R (R Z7060 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2523 49),Z7633,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3795⟩,⟨⟨(R Z988 u87 87),(R (R Z5700 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7296 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2795,(R Z7786 u64 64),Z2795,Z2795⟩,Z4270⟩,⟨⟨Z1161,Z6014,Z1161,Z1161⟩,⟨Z2047,(R (R Z7371 u16 16) u80 80),Z2047,Z2047⟩,(R u43 Z3005 43),(R Z4741 u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z5056 u62 62) u126 126),Z177,Z177⟩,⟨Z1419,(R (R Z6765 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z7501,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3563⟩,⟨⟨(R Z612 u80 80),(R (R Z5461 u86 86) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1585,Z7149,Z1585,Z1585⟩,⟨(R u113 Z2557 113),Z7658,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3861⟩,⟨⟨Z1007,(R (R Z5741 u62 62) u126 126),Z1007,Z1007⟩,⟨(R u107 Z1828 107),(R (R Z7316 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2840,(R Z7847 u64 64),Z2840,Z2840⟩,(R Z4376 u87 87)⟩,⟨⟨Z1214,(R (R Z6242 u16 16) u80 80),Z1214,Z1214⟩,⟨(R u102 Z2076 102),(R (R Z7390 u16 16) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z3078 u64 64),(R (R Z4825 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),Z5257,(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6786,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7571,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3633⟩,⟨⟨Z741,(R (R Z5539 u87 87) u124 124),Z741,Z741⟩,⟨Z1614,Z7189,Z1614,Z1614⟩,⟨Z2642,Z7683,Z2642,Z2642⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨Z1035,(R (R Z5777 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1882,(R (R Z7333 u16 16) u80 80),Z1882,Z1882⟩,Z2874,(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z1293,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1293,Z1293⟩,⟨Z2175,Z7414,Z2175,Z2175⟩,Z3238,(R (R (R (R Z4901 u62 62) u72 72) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4976 u87 87) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1322 26),Z6458,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2228 107),Z7435,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3317⟩,⟨⟨(R u26 Z475 26),(R Z5311 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1506,Z6865,Z1506,Z1506⟩,⟨(R u113 Z2508 113),(R Z7604 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z5586 u62 62) u87 87) u126 126),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1658,(R Z7247 u64 64),Z1658,Z1658⟩,⟨(R u113 Z2714 113),(R Z7747 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4206⟩,⟨⟨Z1110,(R (R Z5855 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1996,(R (R Z7358 u16 16) u80 80),Z1996,Z1996⟩,Z2949,(R (R Z4704 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5027 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,Z6578,Z1388,Z1388⟩,⟨(R u43 Z2248 43),Z7468,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3439⟩,⟨⟨(R u107 Z558 107),(R Z5379 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,(R (R Z7065 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u49 Z2527 49),Z7641,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3816⟩,⟨⟨Z992,(R (R (R Z5705 u62 62) u124 124) u126 126),Z992,Z992⟩,⟨(R Z1754 u38 38),(R (R Z7300 u16 16) u80 80),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2810,Z7819,Z2810,Z2810⟩,(R Z4302 u124 124)⟩,⟨⟨Z1172,Z6154,Z1172,Z1172⟩,⟨Z2055,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2055,Z2055⟩,(R u107 Z3041 107),(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R (R Z5220 u62 62) u86 86) u126 126),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u26 Z1425 26),(R (R Z6769 u16 16) u80 80),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2307 45),Z7513,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3575⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5492 u62 62) u86 86) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1589,(R (R Z7174 u16 16) u80 80),Z1589,Z1589⟩,⟨(R u49 Z2577 49),(R Z7666 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3866⟩,⟨⟨Z1018,(R Z5747 u124 124),Z1018,Z1018⟩,⟨Z1841,(R (R Z7320 u16 16) u80 80),Z1841,Z1841⟩,Z2846,(R Z4408 u87 87)⟩,⟨⟨Z1218,(R (R Z6250 u16 16) u80 80),Z1218,Z1218⟩,⟨Z2081,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2081,Z2081⟩,(R u109 Z3143 109),(R (R (R Z4857 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),(R (R Z5266 u62 62) u126 126),(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨Z1466,(R Z6805 u64 64),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7575,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3654⟩,⟨⟨(R Z749 u16 16),(R (R Z5556 u87 87) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1624 u87 87),Z7193,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2650,Z7689,Z2650,Z2650⟩,(R Z4016 u72 72)⟩,⟨⟨Z1041,(R (R Z5788 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1886,(R (R Z7337 u16 16) u80 80),Z1886,Z1886⟩,Z2880,Z4576⟩,⟨⟨(R Z1305 u90 90),Z6296,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,Z7419,Z2201,Z2201⟩,Z3246,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5000 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1326 26),Z6472,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2233 107),Z7444,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3359⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z5329 u87 87),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1515,(R Z6880 u64 64),Z1515,Z1515⟩,⟨(R u113 Z2513 113),(R Z7617 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩,⟨⟨Z936,(R (R Z5661 u62 62) u126 126),Z936,Z936⟩,⟨Z1666,(R Z7256 u64 64),Z1666,Z1666⟩,⟨(R u113 Z2725 113),Z7772,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4240⟩,⟨⟨Z1151,(R (R Z5864 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2020,(R (R Z7363 u16 16) u80 80),Z2020,Z2020⟩,(R (R Z2993 u124 124) u126 126),(R (R Z4716 u62 62) u126 126)⟩⟩,⟨⟨⟨Z158,(R Z5044 u124 124),Z158,Z158⟩,⟨Z1410,Z6674,Z1410,Z1410⟩,⟨(R u43 Z2252 43),(R Z7478 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3465⟩,⟨⟨(R Z587 u16 16),(R (R Z5410 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,Z7077,Z1577,Z1577⟩,⟨(R u49 Z2532 49),Z7647,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3829⟩,⟨⟨Z996,Z5719,Z996,Z996⟩,⟨(R u102 Z1769 102),(R (R Z7304 u16 16) u80 80),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2819,(R Z7829 u64 64),Z2819,Z2819⟩,(R Z4324 u86 86)⟩,⟨⟨Z1203,Z6176,Z1203,Z1203⟩,⟨Z2059,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2059,Z2059⟩,(R Z3047 u124 124),(R (R (R Z4782 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z300,(R Z5226 u87 87),Z300,Z300⟩,⟨(R u26 Z1429 26),(R (R Z6775 u16 16) u80 80),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2319 109),Z7527,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3613⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5505 u86 86),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1599,(R (R Z7178 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u113 Z2603 113),Z7673,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3881⟩,⟨⟨Z1026,(R (R Z5752 u62 62) u126 126),Z1026,Z1026⟩,⟨Z1850,(R (R Z7325 u16 16) u80 80),Z1850,Z1850⟩,Z2853,(R (R (R Z4415 u62 62) u87 87) u126 126)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z6261 u16 16) u80 80),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u102 Z2089 102),Z7398,(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R u109 Z3151 109),(R (R (R Z4874 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z372,(R Z5282 u124 124),Z372,Z372⟩,⟨Z1477,(R Z6817 u64 64),Z1477,Z1477⟩,⟨(R (R Z2458 u16 16) u64 64),Z7579,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3684⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5570 u62 62) u87 87) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1630,Z7215,Z1630,Z1630⟩,⟨Z2654,Z7697,Z2654,Z2654⟩,(R (R (R Z4042 u62 62) u72 72) u126 126)⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R Z5811 u124 124),(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨(R u45 Z1904 45),(R (R Z7341 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2884,(R (R Z4613 u62 62) u126 126)⟩,⟨⟨(R u26 Z1310 26),Z6308,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2206 u110 110),Z7423,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3261,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5009 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,Z6482,Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R Z7452 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3395⟩,⟨⟨(R u43 Z531 43),(R Z5339 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1519,(R (R Z7054 u16 16) u80 80),Z1519,Z1519⟩,⟨(R u113 Z2517 113),Z7623,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3767⟩,⟨⟨Z960,(R (R Z5678 u62 62) u126 126),Z960,Z960⟩,⟨(R Z1675 u80 80),(R Z7292 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u102 Z2763 102),Z7777,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z4252⟩,⟨⟨Z1155,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1155,Z1155⟩,⟨Z2041,(R (R Z7367 u16 16) u80 80),Z2041,Z2041⟩,(R (R Z2997 u90 90) u126 126),(R Z4728 u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5049 u62 62) u126 126),Z164,Z164⟩,⟨(R u26 Z1414 26),Z6702,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2273 107),Z7489,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3498⟩,⟨⟨(R Z591 u16 16),(R (R Z5417 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1581,Z7102,Z1581,Z1581⟩,⟨(R u113 Z2552 113),Z7654,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3854⟩,⟨⟨Z1001,(R (R Z5736 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R (R Z7308 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2836 u87 87),(R Z7836 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R (R Z4362 u62 62) u86 86) u126 126)⟩,⟨⟨Z1210,Z6228,Z1210,Z1210⟩,⟨Z2069,(R (R Z7386 u16 16) u80 80),Z2069,Z2069⟩,(R Z3074 u64 64),(R (R (R (R Z4811 u62 62) u72 72) u86 86) u126 126)⟩⟩,⟨⟨⟨Z314,Z5252,Z314,Z314⟩,⟨Z1444,Z6779,Z1444,Z1444⟩,⟨(R (R u109 Z2328 109) u110 110),Z7567,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3618⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5526 u87 87),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1605,(R (R Z7183 u16 16) u80 80),Z1605,Z1605⟩,⟨(R u113 Z2614 113),Z7678,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3885⟩,⟨⟨Z1030,(R Z5758 u124 124),Z1030,Z1030⟩,⟨Z1862,(R (R Z7329 u16 16) u80 80),Z1862,Z1862⟩,Z2867,Z4470⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R (R Z6272 u16 16) u80 80),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7406,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3234 u64 64),(R (R (R Z4896 u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨Z429,(R (R Z5296 u62 62) u126 126),Z429,Z429⟩,⟨Z1493,Z6823,Z1493,Z1493⟩,⟨(R Z2482 u110 110),Z7593,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3694⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5576 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7227,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2679 u124 124),Z7703,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4088⟩,⟨⟨Z1096,(R (R Z5816 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u109 Z1930 109),(R (R Z7345 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2890,Z4620⟩,⟨⟨(R u26 Z1314 26),Z6342,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2214 43),Z7427,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3299,(R (R (R Z4964 u62 62) u86 86) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21278 ok21278)
