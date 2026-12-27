import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s41536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849851) (lf 9003074048749571244070) (lf 57349)) (node (lf 15637815433) (lf 12885450816) (lf 15637815433) (lf 15637815433)) (node (lf 15503777927) (lf 9150485864056349065240) (lf 15503777927) (lf 15503777927)) (node (lf 876647) (lf 950356289807319082) (lf 876647) (lf 876647))) (node (node (lf 1188989884648439812) (lf 3547567) (lf 1153055656837546032) (lf 1188989884648439812)) (node (lf 1974449) (lf 918841538581725238) (lf 1974449) (lf 1974449)) (node (lf 121509793800333) (lf 9371954882630858309662) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205487820872) (lf 129749620613180) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10268876933) (lf 3326265) (lf 1153051262549065832) (lf 10268876933)) (node (lf 1405189058732695576) (lf 131954482577520) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 679955) (lf 8265096210403906191418) (lf 679955) (lf 679955)) (node (lf 132507192090831) (lf 6051171644292049518604) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960982613777399830) (lf 3211625) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911309471) (lf 136352864600136) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711885001) (lf 950356287525617672) (lf 16711885001) (lf 16711885001)) (node (lf 16846315699) (lf 1153049057351761932) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1204359) (lf 14020088513050675216444) (lf 7674674290458467172394) (lf 1204359)) (node (lf 7315267627) (lf 15033172035) (lf 7315267627) (lf 7315267627)) (node (lf 99135754527527676485861384) (lf 1080947481775046680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 1071979318270083114) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3277077) (lf 8560226100085774745656) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1116999922454822970) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197523471) (lf 7527136373262611120182) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638241481) (lf 950373883738456132) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671562903) (lf 3195205) (lf 10671562903) (lf 10671562903)) (node (lf 136902151184537) (lf 139648178307096) (lf 136902151184537) (lf 136902151184537)) (node (lf 8117540287063797563540) (lf 8265060184905422045248) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 747674507984289804) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507288) (lf 3195253) (lf 123158188507288) (lf 123158188507288)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 950357387305697292) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 8707655917696434176020) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483200005) (lf 140204310388927) (lf 801737494722134064) (lf 2483200005)) (node (lf 7315365901) (lf 878301993096364056) (lf 7315365901) (lf 7315365901)) (node (lf 5167996939) (lf 7527109338470707314718) (lf 5167996939) (lf 5167996939)) (node (lf 6778560549) (lf 1004417077924724784) (lf 6778560549) (lf 6778560549))) (node (node (lf 1215988393071165446) (lf 3195173) (lf 1044949469739221052) (lf 1215988393071165446)) (node (lf 1499191) (lf 1144021520621748288) (lf 1499191) (lf 1499191)) (node (lf 8781650092016033906830) (lf 8265069186607118663734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 140753864745076) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893321) (lf 3457359) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 112162400469046) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 1080969472007602240) (lf 1777875) (lf 1777875)) (node (lf 141303419363565) (lf 6567833600744187363340) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1324114369164140578) (lf 3416479) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1614019) (lf 6862900447727854010392) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 1004403881503293454) (lf 6510321741) (lf 6510321741)) (node (lf 16712130791) (lf 7010555471708161441828) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617319431) (lf 1157564758855778496) (lf 140749300006960) (lf 2617319431)) (node (lf 16040583339) (lf 837759151492251678) (lf 16040583339) (lf 16040583339)) (node (lf 100344237589254090412032012) (lf 8855337962174994251806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 1004417078461595704) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3244337) (lf 8781695118660283990078) (lf 12013707411)) (node (lf 105015642841239) (lf 954876383787122766) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595533) (lf 8855301948771138011194) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080994218402152652) (lf 8707655911099364409352) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671579283) (lf 3490139) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 12483264570) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288981) (lf 9150593983432754987092) (lf 6510288981) (lf 6510288981)) (node (lf 141303419117745) (lf 7010591487311040937996) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11208532105) (lf 10939990040) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 7379535382582227583000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827023) (lf 1004396186398179364) (lf 1827023) (lf 1827023)) (node (lf 13872496543863466033208) (lf 1153035864822644772) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 90119) (lf 8523833451) (lf 792726996932493354) (lf 90119)) (node (lf 1044931881714614408) (lf 13422362691) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 40136939708425) (lf 8855355973274968883224) (lf 40136939708425) (lf 40136939708425)) (node (lf 876611) (lf 116009885728810) (lf 876611) (lf 876611))) (node (node (lf 10268778631) (lf 3293449) (lf 140749434224690) (lf 10268778631)) (node (lf 11289668611578869858322) (lf 1008913531129298998) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8117504253868195217548) (lf 1116979577328959518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860044872) (lf 134154579509308) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14295441557) (lf 3522875) (lf 1153055660864077932) (lf 14295441557)) (node (lf 16711622839) (lf 86871619387416) (lf 16711622839) (lf 16711622839)) (node (lf 1728659) (lf 9150593969139103825978) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 666609714691473420) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546511) (lf 3342697) (lf 10671546511) (lf 10671546511)) (node (lf 140200551866527) (lf 116561923440716) (lf 140200551866527) (lf 140200551866527)) (node (lf 761939) (lf 950373879711924232) (lf 761939) (lf 761939)) (node (lf 66528306159701) (lf 738668408241160206) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1335435) (lf 69826975227967) (lf 936842186350624810) (lf 1335435)) (node (lf 4093992973) (lf 16107724912) (lf 4093992973) (lf 4093992973)) (node (lf 114912455598217) (lf 1143997876692549656) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 140752455024682) (lf 1597603) (lf 1597603))) (node (node (lf 13624270987) (lf 3375385) (lf 1153051259327840312) (lf 13624270987)) (node (lf 12013838485) (lf 900827140743299136) (lf 12013838485) (lf 12013838485)) (node (lf 100949364644900102929432590) (lf 8855301946572114755638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712016073) (lf 1071972723750453328) (lf 16712016073) (lf 16712016073))) (node (node (lf 12282159251) (lf 3342661) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 109961766567966) (lf 34638710399019) (lf 34638710399019)) (node (lf 729171) (lf 9150512907644345892928) (lf 729171) (lf 729171)) (node (lf 62129856913489) (lf 6494019602851450667020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 417827) (lf 3252619) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 139652204838996) (lf 12953575609) (lf 12953575609)) (node (lf 1827019) (lf 122604942229516) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 140747420958740) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 9445881518900173848766) (lf 828759092486406192) (lf 10000343173)) (node (lf 11879669903) (lf 900827138058944536) (lf 11879669903) (lf 11879669903)) (node (lf 13758980235) (lf 9150422816960100646942) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 1071972721602969648) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593097067773902854) (lf 3326245) (lf 140751447654460) (lf 9961593097067773902854)) (node (lf 65425170178103) (lf 1080973872671359048) (lf 65425170178103) (lf 65425170178103)) (node (lf 62127843434573) (lf 9371900852629469298742) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 7674476113383164837896) (lf 1941613) (lf 1941613))) (node (node (lf 12416393353) (lf 3424597) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998013082) (lf 131953610063926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777815) (lf 8265096218100487585864) (lf 1777815) (lf 1777815)) (node (lf 132507192074449) (lf 7231916387398939181068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1499303) (lf 3539325) (lf 1499303) (lf 1499303)) (node (lf 46734412161093) (lf 8264852997332330070040) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 950352989795991572) (lf 8389369933) (lf 8389369933)) (node (lf 17114783975) (lf 9002803831672416895012) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8781505959779352690736) (lf 9597689991)) (node (lf 16040386703) (lf 900827138461597726) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114897932) (lf 8855355976573503766558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 140752455139384) (lf 15638257863) (lf 15638257863))) (node (node (lf 46730922074131) (lf 3227955) (lf 8707800059272789360708) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 1008922877850550356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556937) (lf 7600959380553625829434) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 936823494652952584) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 3440993) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 113262583201856) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288969) (lf 1117009264142909524) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464107209818288) (lf 882782497342455820) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15637815463) (lf 10603749406) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172895966150788) (lf 8855274908481676066840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 122606552842276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956283625) (lf 9003074047650059616292) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 548875) (lf 17114816699) (lf 8560081977201117233194) (lf 548875)) (node (lf 10994736881380117200906) (lf 13825064995) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535120437257) (lf 9150539907251877609496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 950367284923760682) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3244301) (lf 936849882932019256) (lf 13490004101)) (node (lf 12550856883) (lf 900822190994817082) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898083468) (lf 7379535399074901999670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145191) (lf 17180647484) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295408773) (lf 3350935) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 109961363914776) (lf 16711622839) (lf 16711622839)) (node (lf 102762089264516544363790356) (lf 1080966173472718906) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485263) (lf 738667308729532428) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302681) (lf 3285391) (lf 1302681) (lf 1302681)) (node (lf 17114325151) (lf 13691224140) (lf 17114325151) (lf 17114325151)) (node (lf 680011) (lf 140752454746120) (lf 680011) (lf 680011)) (node (lf 66528306045013) (lf 1062927584633257998) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1089541) (lf 14093884494345342271550) (lf 1098971775351881770) (lf 1089541)) (node (lf 3288637453) (lf 1015843) (lf 3288637453) (lf 3288637453)) (node (lf 7969930299079227113608) (lf 7527091324072197799966) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852597349) (lf 96762593771568) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3522841) (lf 1062953972912341052) (lf 1155085)) (node (lf 16443187365) (lf 954870336271843392) (lf 16443187365) (lf 16443187365)) (node (lf 114912858267791) (lf 7527172402059630149686) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 1099005866588143720) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 3457353) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 123155906297886) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 9150539929242110165056) (lf 680007) (lf 680007)) (node (lf 62129722695729) (lf 7010528436916257636364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1466531) (lf 3449251) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 139653010145376) (lf 12953526449) (lf 12953526449)) (node (lf 2056403) (lf 1044951121422778380) (lf 2056403) (lf 2056403)) (node (lf 8121147447) (lf 1153051256911921172) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074117765) (lf 141304358969537) (lf 1153022671488221232) (lf 11074117765)) (node (lf 16040468647) (lf 1008913529116033048) (lf 16040468647) (lf 16040468647)) (node (lf 1679437) (lf 7600923336363444011038) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 140751649767472) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3260711) (lf 140753058463804) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 109964250021960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395977) (lf 9372026953419035902006) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389533805) (lf 1153011673687425032) (lf 8389533805) (lf 8389533805))) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827015) (lf 9371954905720602493000) (lf 1827015) (lf 1827015)) (node (lf 141303419347177) (lf 8781442889593360089100) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15503646887) (lf 3441023) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 6863008534118911098904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 116008409333780) (lf 14832804045) (lf 14832804045)) (node (lf 2039929) (lf 1044925280483246116) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 1153029268558086192) (lf 10134610055)) (node (lf 1071953479747289230) (lf 1008913529518686238) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 112713566560397) (lf 8855364983772758523934) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 122608700391484) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981044251920580612) (lf 3359031) (lf 1153049061109858372) (lf 10182981044251920580612)) (node (lf 1515577) (lf 1080987068958376032) (lf 1515577) (lf 1515577)) (node (lf 1008921229322191048) (lf 900822188377571386) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826572574799) (lf 7674728314962298044424) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220749) (lf 3539297) (lf 1220749) (lf 1220749)) (node (lf 106115691405495) (lf 136352327729216) (lf 106115691405495) (lf 106115691405495)) (node (lf 5973286937) (lf 1117015861212676192) (lf 5973286937) (lf 5973286937)) (node (lf 8255348851) (lf 1071933684510588940) (lf 8255348851) (lf 8255348851))) (node (node (lf 12416589989) (lf 12214362166) (lf 12416589989) (lf 12416589989)) (node (lf 6912860231) (lf 7379562404179991855128) (lf 6912860231) (lf 6912860231)) (node (lf 1585320401457315920) (lf 140751649669156) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956054201) (lf 792724797909237798) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 1204357) (lf 68727329366077) (lf 1153018273038991402) (lf 1204357)) (node (lf 1053944578863022218) (lf 14228414548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874249) (lf 9150593950447406153752) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 1044951123436044330) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3293455) (lf 8707718987882426777656) (lf 1006739467)) (node (lf 16308986035) (lf 1008908582051905594) (lf 16308986035) (lf 16308986035)) (node (lf 44535523106831) (lf 9150422830154240180278) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789388489) (lf 1044957721847988286) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080563219) (lf 3506497) (lf 2080563219) (lf 2080563219)) (node (lf 1515673) (lf 123155503644696) (lf 1515673) (lf 1515673)) (node (lf 134705007206597) (lf 1144016568390221882) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114718439) (lf 8707601870102859120652) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100797081) (lf 3457393) (lf 15100797081) (lf 15100797081)) (node (lf 35738356260913) (lf 131955220676686) (lf 35738356260913) (lf 35738356260913)) (node (lf 614427) (lf 950352989259120652) (lf 614427) (lf 614427)) (node (lf 13724936103172250566740) (lf 765693304540315668) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 4630585349) (lf 141304358953199) (lf 8707800044979138199594) (lf 4630585349)) (node (lf 7315267597) (lf 17046986878) (lf 7315267597) (lf 7315267597)) (node (lf 8560262142083443753096) (lf 819742001921966110) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693637) (lf 1004407182319927344) (lf 7315693637) (lf 7315693637))) (node (node (lf 112159649513604) (lf 3473695) (lf 1044942872669356092) (lf 112159649513604)) (node (lf 134152768077988) (lf 1116999922857476160) (lf 134152768077988) (lf 134152768077988)) (node (lf 8781650092566125297862) (lf 7600977392753112088630) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 140753327775852) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573011789929414664) (lf 3457357) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 139648580960286) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 9150593972437638709312) (lf 974919) (lf 974919)) (node (lf 13577312605488510795824) (lf 8707628891700623392780) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1876133) (lf 3187075) (lf 1876133) (lf 1876133)) (node (lf 1597507) (lf 16644014200) (lf 1597507) (lf 1597507)) (node (lf 2056347) (lf 140752454778892) (lf 2056347) (lf 2056347)) (node (lf 8523800631) (lf 7674611236765148987428) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 141303956250817) (lf 1044931877553012784) (lf 13221798021)) (node (lf 12819194023) (lf 107212585271320) (lf 12819194023) (lf 12819194023)) (node (lf 44535388872717) (lf 864777998195752990) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 116010825252920) (lf 1892455) (lf 1892455))) (node (node (lf 927828394254614662) (lf 3244331) (lf 140753461166140) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 1008918479804039244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716465226540220488) (lf 7379562422871689527354) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873101) (lf 7674611221371986198536) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1302683) (lf 3539287) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 1630359) (lf 1008918475039309900) (lf 1630359) (lf 1630359)) (node (lf 141303419347121) (lf 7010564465713276665868) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15503515783) (lf 1597475) (lf 15503515783) (lf 15503515783)) (node (lf 112713432342661) (lf 8855256894083166552088) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 950373880517230612) (lf 778319) (lf 778319)) (node (lf 66528306077753) (lf 140748494700580) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1122313) (lf 3293443) (lf 1153049059767681072) (lf 1122313)) (node (lf 1450033) (lf 1144021518340046878) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 954849990743326750) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454243913) (lf 127557509644348) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10268876947) (lf 3178809) (lf 9003074071839315427408) (lf 10268876947)) (node (lf 66524816023577) (lf 123153624596547) (lf 66524816023577) (lf 66524816023577)) (node (lf 1080987069898653896) (lf 9371864826031473524794) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503584177088541573198) (lf 9002947931467330224136) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 120956615032972) (lf 3260771) (lf 120956615032972) (lf 120956615032972)) (node (lf 12953575607) (lf 113263120072776) (lf 12953575607) (lf 12953575607)) (node (lf 16711885013) (lf 9372063014101892137072) (lf 16711885013) (lf 16711885013)) (node (lf 16846332147) (lf 1153025967607234572) (lf 16846332147) (lf 16846332147))) (node (node (lf 15637880997) (lf 12482797626) (lf 15637880997) (lf 15637880997)) (node (lf 15503794375) (lf 9150449835259330035736) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005191888) (lf 116009617293350) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9187586568371679461560) (lf 140748628918310) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 90117) (lf 8389615731) (lf 1153051258119880742) (lf 90117)) (node (lf 15637880969) (lf 13087801408) (lf 15637880969) (lf 15637880969)) (node (lf 8486430125394151096454) (lf 900803496679899160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 1004399485335765034) (lf 942183) (lf 942183))) (node (node (lf 9740205143286557491204) (lf 3178761) (lf 7674674294856513683506) (lf 9740205143286557491204)) (node (lf 16174817457) (lf 927848737836482614) (lf 16174817457) (lf 16174817457)) (node (lf 130305886822541) (lf 9150666011339979096094) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282196226605860044900) (lf 129757338239036) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1253525) (lf 3359035) (lf 1153052362060709992) (lf 1253525)) (node (lf 12953526455) (lf 1144046259834699888) (lf 12953526455) (lf 12953526455)) (node (lf 1745107) (lf 9150539925943575281722) (lf 1745107) (lf 1745107)) (node (lf 16175194347) (lf 8707502790911056789516) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960982613777399822) (lf 3228009) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866551) (lf 13422788680) (lf 140200551866551) (lf 140200551866551)) (node (lf 14564270233) (lf 116007604027400) (lf 14564270233) (lf 14564270233)) (node (lf 9224480056519836713138) (lf 9003074034455920082956) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335431) (lf 14020088513050138345532) (lf 8707691958588081111082) (lf 1335431)) (node (lf 4093992997) (lf 15033983072) (lf 4093992997) (lf 4093992997)) (node (lf 110514274869385) (lf 9372026936926361485336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1098994318964588586) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3293461) (lf 8707800052675719594040) (lf 11476770955)) (node (lf 12416606373) (lf 107214866972730) (lf 12416606373) (lf 12416606373)) (node (lf 100949364644900102929465414) (lf 7600923349557583544374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 1062965523690389572) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10268893319) (lf 3227973) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 100066161770526) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406036) (lf 8855355995265201438784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 7010510422517748121612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 303139) (lf 3228021) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 131955623329876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810635) (lf 950360685840629772) (lf 1810635) (lf 1810635)) (node (lf 16712114389) (lf 1153018271562596372) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630683653) (lf 9445881521099734106334) (lf 7010564485504485965872) (lf 4630683653)) (node (lf 11068532865974057385996) (lf 837759151089598488) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 7181295691) (lf 7822257243650597011486) (lf 7181295691) (lf 7181295691)) (node (lf 15906709733) (lf 1044951123838697520) (lf 15906709733) (lf 15906709733))) (node (node (lf 1216014781350232070) (lf 3227941) (lf 1062963868517138492) (lf 1216014781350232070)) (node (lf 34638441930803) (lf 918844288233209928) (lf 34638441930803) (lf 34638441930803)) (node (lf 1712209) (lf 927841587118587958) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876937) (lf 3293521) (lf 10268876937) (lf 10268876937)) (node (lf 855786745484361882) (lf 113261912113206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827033) (lf 9372026958916594040896) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 6789194529629104635916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1324114368157466630) (lf 3441021) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1630403) (lf 7379409281792660979736) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 116008006680590) (lf 8389402717) (lf 8389402717)) (node (lf 16712130743) (lf 7674638258362913259556) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2617368583) (lf 1157564758318907584) (lf 7674701315354766327856) (lf 2617368583)) (node (lf 16040419471) (lf 878304192522305566) (lf 16040419471) (lf 16040419471)) (node (lf 100344827885064449117683724) (lf 9150485867354883948574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 1062965522885083192) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013756563) (lf 3309873) (lf 8781713133058793504830) (lf 12013756563)) (node (lf 135802505322675) (lf 1008919579315667022) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573321) (lf 9150449853951027707962) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957302051020) (lf 1153018270757289992) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10671579275) (lf 3318163) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956087) (lf 139650460008506) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973385289) (lf 1008922873085821012) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464107210014928) (lf 8707691942095406694412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15637733541) (lf 10201096216) (lf 15637733541) (lf 15637733541)) (node (lf 7822338331541218279556) (lf 7527109335172172431384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2089183) (lf 950356289404665892) (lf 2089183) (lf 2089183)) (node (lf 13872496543862660726840) (lf 8707908128071660404772) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 155655) (lf 8523833403) (lf 7010555475006696325162) (lf 155655)) (node (lf 1044936280432230536) (lf 13423370312) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874311) (lf 918817895189413912) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 122606955495466) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3326217) (lf 8707718984583891894322) (lf 110511187370119)) (node (lf 11289920815357227327522) (lf 107214598537270) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8707800064226900869260) (lf 9372062969021915398174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282196226605860028488) (lf 134155384815676) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1220741) (lf 3195197) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 100065759117336) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 1008908579434659898) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 8707529812508821061644) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12819095695) (lf 3195245) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 123158993305676) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 936823495659749384) (lf 761931) (lf 761931)) (node (lf 68727329415253) (lf 8707601871202370748430) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597579) (lf 14093884496544902529118) (lf 1044928579018129450) (lf 1597579)) (node (lf 7315365931) (lf 16644333688) (lf 7315365931) (lf 7315365931)) (node (lf 128106595131529) (lf 6863008537417445982238) (lf 128106595131529) (lf 128106595131529)) (node (lf 8929278100447367282850) (lf 950357389721616432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3408153) (lf 882809985133166652) (lf 11476885643)) (node (lf 16443138213) (lf 918841539252813888) (lf 16443138213) (lf 16443138213)) (node (lf 100949364644899552838074382) (lf 9150449851752004452406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 1098994321514725456) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671546503) (lf 3211591) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399003) (lf 112160789856286) (lf 34638710399003) (lf 34638710399003)) (node (lf 729159) (lf 927847084676726848) (lf 729159) (lf 729159)) (node (lf 62129856913457) (lf 6567806579146423091212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351843) (lf 3375481) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 131956428636256) (lf 12953575601) (lf 12953575601)) (node (lf 2056415) (lf 950363984375562252) (lf 2056415) (lf 2056415)) (node (lf 8121147507) (lf 8707800032884510294036) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 7674674293757002055728) (lf 11074084997)) (node (lf 16040468651) (lf 918841536568459288) (lf 16040468651) (lf 16040468651)) (node (lf 15772278987) (lf 837756400431480862) (lf 15772278987) (lf 15772278987)) (node (lf 16443613413) (lf 1071979318672736304) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3162407) (lf 1062977062656868412) (lf 10671480971)) (node (lf 31339772698647) (lf 1080973874818842696) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412361) (lf 9150593966940080570422) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478797) (lf 7674485120582419595272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14563877001) (lf 3473749) (lf 14563877001) (lf 14563877001)) (node (lf 1126002723126591642) (lf 136351656640566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728711) (lf 8855392028460266979400) (lf 1728711) (lf 1728711)) (node (lf 141303419363537) (lf 7674638245168773726220) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 55531042086981) (lf 9150296712871999160344) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 1004396185324437524) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 1153018272636338212) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1153025970023153712) (lf 10134560903)) (node (lf 16040583311) (lf 918841536971112478) (lf 16040583311) (lf 16040583311)) (node (lf 114912724082885) (lf 9150503881753393463326) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 116011227922492) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074117) (lf 3277107) (lf 9002947964452679057476) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 1080980471888609364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579145) (lf 8265042167208377647162) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 1062924286098374664) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269909) (lf 3473761) (lf 1269909) (lf 1269909)) (node (lf 69823216705567) (lf 116561118134336) (lf 69823216705567) (lf 69823216705567)) (node (lf 8120967257) (lf 1144030862041382996) (lf 8120967257) (lf 8120967257)) (node (lf 9445818464106941382832) (lf 936825693676208140) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416508041) (lf 13087522846) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 9150422813661565763608) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 1004407181514620964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956283609) (lf 1153051257985663012) (lf 141303956283609) (lf 141303956283609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846315707) (lf 8707655929791062081578) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 13825065027) (lf 12550758539) (lf 12550758539)) (node (lf 57730333745221) (lf 954846692208443416) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 1004410480452206634) (lf 1876163) (lf 1876163))) (node (node (lf 13490135177) (lf 3162383) (lf 1062950674377441336) (lf 13490135177)) (node (lf 12282388627) (lf 900827140340645946) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 7527109351664846848054) (lf 1695823) (lf 1695823)) (node (lf 16712016103) (lf 17181696060) (lf 16712016103) (lf 16712016103))) (node (node (lf 1237015) (lf 3375425) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 112160387203096) (lf 136901614297241) (lf 136901614297241)) (node (lf 102762974726248130400632852) (lf 9372026955618059157562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718443) (lf 7010501415318493364236) (lf 17114718443) (lf 17114718443))) (node (node (lf 1581215) (lf 3342703) (lf 1581215) (lf 1581215)) (node (lf 9371810785588751548574) (lf 139651667968076) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1007699) (lf 950349690724188172) (lf 1007699) (lf 1007699)) (node (lf 68727329300565) (lf 140747018305550) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 872488965) (lf 141304358985975) (lf 140748897353770) (lf 872488965)) (node (lf 7315267621) (lf 1335420) (lf 7315267621) (lf 7315267621)) (node (lf 8560226109437932765320) (lf 7822239229252087496734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258181) (lf 116010288382000) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006482449645572) (lf 3359007) (lf 1071961172301299772) (lf 1207006482449645572)) (node (lf 16443187349) (lf 1008911880586788928) (lf 16443187349) (lf 16443187349)) (node (lf 131405666967695) (lf 7822320307239519846454) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960491) (lf 140753059438696) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 3375437) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 131951999451166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974931) (lf 954868682440998976) (lf 974931) (lf 974931)) (node (lf 62129722499121) (lf 7231889365801174908940) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 136355548954736) (lf 17248559289) (lf 17248559289)) (node (lf 1728667) (lf 1062965519932293132) (lf 1728667) (lf 1728667)) (node (lf 8523800691) (lf 747687702123823140) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221601413) (lf 141304358904033) (lf 855780690384879664) (lf 13221601413)) (node (lf 12819243151) (lf 1080971123154092056) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162635) (lf 7822284265248361283614) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547813) (lf 140752455073840) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955783) (lf 3309863) (lf 1071986461069115452) (lf 113810124955783)) (node (lf 93696104730989123407855654) (lf 1144024264971190307) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418185) (lf 1116992771468492854) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 7674593206973476683784) (lf 7584194637) (lf 7584194637))) (node (node (lf 2080595987) (lf 3408215) (lf 2080595987) (lf 2080595987)) (node (lf 8389107771) (lf 109963645616186) (lf 8389107771) (lf 8389107771)) (node (lf 2023647) (lf 1117002667073142856) (lf 2023647) (lf 2023647)) (node (lf 132507057856721) (lf 9002803818478277361676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15503515783) (lf 3473791) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943859833552900) (lf 7084369463003828371480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1810645) (lf 122605479100436) (lf 1810645) (lf 1810645)) (node (lf 66528440393833) (lf 1062939679261163556) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 8707800048277673082928) (lf 11208351879)) (node (lf 1071961176731369614) (lf 1080971123556745246) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130305886871693) (lf 927828392979054622) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 114354779979836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1243039678052057092) (lf 3424567) (lf 1153051260133146692) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 1117015865977405536) (lf 35737953558553) (lf 35737953558553)) (node (lf 1080978823360118984) (lf 8265060181606887161914) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826438324303) (lf 8560226073697495678984) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1810581) (lf 3162467) (lf 1810581) (lf 1810581)) (node (lf 12953575611) (lf 12885917760) (lf 12953575611) (lf 12953575611)) (node (lf 8120901657) (lf 9372063005305799114848) (lf 8120901657) (lf 8120901657)) (node (lf 7852679219) (lf 1098955282677465100) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879620745) (lf 13087719478) (lf 11879620745) (lf 11879620745)) (node (lf 5302181895) (lf 7527136356769936703512) (lf 5302181895) (lf 5302181895)) (node (lf 15101272273) (lf 140752454975524) (lf 15101272273) (lf 15101272273)) (node (lf 9445854497302812360920) (lf 7674638259462424887334) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1335429) (lf 68727329235005) (lf 801734196187250730) (lf 1335429)) (node (lf 3288686629) (lf 14227767363) (lf 3288686629) (lf 3288686629)) (node (lf 99135754527527676485877828) (lf 1008889887736987672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 1062965521945559082) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3326223) (lf 1153025970560024632) (lf 2885787659)) (node (lf 16308920467) (lf 1008913531397734458) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806735) (lf 837769594571014198) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175145189) (lf 1062965523287736382) (lf 16175145189) (lf 16175145189))) (node (node (lf 3691241495) (lf 3522881) (lf 3691241495) (lf 3691241495)) (node (lf 2039993) (lf 131951596797976) (lf 2039993) (lf 2039993)) (node (lf 134705007206549) (lf 900825486912454720) (lf 134705007206549) (lf 134705007206549)) (node (lf 16040911055) (lf 1153011673955860492) (lf 16040911055) (lf 16040911055))) (node (node (lf 1581209) (lf 3482023) (lf 1581209) (lf 1581209)) (node (lf 35738356228145) (lf 136353267253326) (lf 35738356228145) (lf 35738356228145)) (node (lf 1007643) (lf 1004396184787566604) (lf 1007643) (lf 1007643)) (node (lf 16712114419) (lf 8707628896098669903892) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1409392645) (lf 141304358887615) (lf 1153049059365027882) (lf 1409392645)) (node (lf 4093943821) (lf 17046683715) (lf 4093943821) (lf 4093943821)) (node (lf 1663051) (lf 9371765731446508404766) (lf 1663051) (lf 1663051)) (node (lf 7315693605) (lf 950367285326413872) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3490079) (lf 1062957271447273532) (lf 1171471)) (node (lf 134152768077972) (lf 105564056027200) (lf 134152768077972) (lf 134152768077972)) (node (lf 8191291231262545068174) (lf 8265060179407863906358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 140753327874156) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 3490125) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 102266795671606) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 1008911877969543232) (lf 581655) (lf 581655)) (node (lf 13577312605488242360368) (lf 8781415867995595816972) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15369281669) (lf 3219847) (lf 15369281669) (lf 15369281669)) (node (lf 565315) (lf 139654620758136) (lf 565315) (lf 565315)) (node (lf 9224371956932425629850) (lf 950352989393338382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986798647) (lf 8707628904894762926116) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 7231862348606289805445) (lf 141303419248833) (lf 1062946276330930224) (lf 7231862348606289805445)) (node (lf 11476983951) (lf 1144021517937393688) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162573) (lf 9371810767442782191646) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944167) (lf 122607895019576) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3260715) (lf 140753863868476) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1080976073842098252) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12396716473473078755400) (lf 7527136375461634375738) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 8707628889501600137224) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269907) (lf 3359067) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 123157785346106) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023575) (lf 9371954907919625748556) (lf 2023575) (lf 2023575)) (node (lf 132507057660081) (lf 7674647252368028483596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 127005875298439) (lf 1335363) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 9150404799263056248856) (lf 117111478853765) (lf 117111478853765)) (node (lf 1040479) (lf 1062965520469164052) (lf 1040479) (lf 1040479)) (node (lf 66527500640313) (lf 8707718976887310499876) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 40133852209157) (lf 3318163) (lf 9003074054247129382960) (lf 40133852209157)) (node (lf 7583834161) (lf 864791194952532022) (lf 7583834161) (lf 7583834161)) (node (lf 121510062301325) (lf 9371900839435329765406) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642341) (lf 127558314950716) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220755) (lf 3211577) (lf 1153051260938453072) (lf 1220755)) (node (lf 1405158271937331224) (lf 123158389555296) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 696403) (lf 8265069188806141919290) (lf 696403) (lf 696403)) (node (lf 13503584177088541540430) (lf 1153035862943596552) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302559) (lf 3309923) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 116561655005256) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564368537) (lf 1144046255204171888) (lf 14564368537) (lf 14564368537)) (node (lf 16443662515) (lf 8707745985290935238668) (lf 16443662515) (lf 16443662515))) (node (node (lf 15637717129) (lf 13087752250) (lf 15637717129) (lf 15637717129)) (node (lf 13490512007) (lf 864774699660869656) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 1062965521677123622) (lf 843877) (lf 843877)) (node (lf 9445854497302006923448) (lf 8707718977986822127654) (lf 9445854497302006923448) (lf 9445854497302006923448)))))) (node (node (node (node (node (lf 155653) (lf 8389615723) (lf 6567833617236861780010) (lf 155653)) (node (lf 828759099600830600) (lf 13422362659) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 9371846792941266337816) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 950357389318963242) (lf 843843) (lf 843843))) (node (node (lf 1188989885655097350) (lf 3211529) (lf 936846584397135922) (lf 1188989885655097350)) (node (lf 16174817457) (lf 954870335600754742) (lf 16174817457) (lf 16174817457)) (node (lf 130306960629901) (lf 1080950780309930014) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960349040712) (lf 130856044576828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14295441557) (lf 3391803) (lf 1153055660595642472) (lf 14295441557)) (node (lf 1515703) (lf 136352529088632) (lf 1515703) (lf 1515703)) (node (lf 1728707) (lf 9371900854828492554298) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 6272559594774731063308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960982613777367054) (lf 3260777) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 139651399532616) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 950363984107126792) (lf 16711884953) (lf 16711884953)) (node (lf 2007157) (lf 1153051256375050252) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597575) (lf 14020088509751603462204) (lf 855777391849996330) (lf 1597575)) (node (lf 2885984269) (lf 16107044899) (lf 2885984269) (lf 2885984269)) (node (lf 128107132035271) (lf 1116976278794076184) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3326229) (lf 8707908139066776682552) (lf 13624254603)) (node (lf 12416606357) (lf 1144021520219095098) (lf 12416606357) (lf 12416606357)) (node (lf 100948774286038799349235726) (lf 7822284278442500816950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712081641) (lf 140751649931332) (lf 16712081641) (lf 16712081641))) (node (node (lf 12282175639) (lf 3260741) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 102265185058846) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 918839885421969472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 8707610877302113878028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 319523) (lf 3277173) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 136353669906516) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056413) (lf 76971384471564) (lf 2056413) (lf 2056413)) (node (lf 16443547861) (lf 1044916484390223892) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 9445881521099733975230) (lf 8707664940288851722288) (lf 4630814725)) (node (lf 11879669927) (lf 878304192119652376) (lf 11879669927) (lf 11879669927)) (node (lf 13893214411) (lf 8264979101420431556638) (lf 13893214411) (lf 13893214411)) (node (lf 16443580645) (lf 1062965522348212272) (lf 16443580645) (lf 16443580645))) (node (node (lf 1216014782356905994) (lf 3260709) (lf 1071971067906097212) (lf 1216014782356905994)) (node (lf 31339772796967) (lf 954873085252239432) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523156041) (lf 8265096208204882935862) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187))) (node (node (lf 12416393365) (lf 3375445) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078634) (lf 116560447045686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777863) (lf 1144019866925105216) (lf 1777863) (lf 1777863)) (node (lf 132507192107185) (lf 792710504258076684) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10847144912192639614982) (lf 3473789) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 7526983234382605828120) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 122605076447246) (lf 6241820749) (lf 6241820749)) (node (lf 17114783987) (lf 8560081973902582349860) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764852231) (lf 9482770504547611443392) (lf 8560145030894435418160) (lf 4764852231)) (node (lf 12819161231) (lf 878307491057238046) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114947084) (lf 900806795214782494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 1062972119954849848) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3162419) (lf 1153051259730493502) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 113262784905294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178595529) (lf 864793391358541882) (lf 132505178595529) (lf 132505178595529)) (node (lf 130307833233612) (lf 7674647250169005228040) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12550660251) (lf 3375457) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 109964048269376) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901717) (lf 9371954912317672259668) (lf 8120901717) (lf 8120901717)) (node (lf 9445818464107210014896) (lf 1153022669072302092) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416589991) (lf 13087473688) (lf 12416589991) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 7822257240352062128152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 1004399484933111844) (lf 1826975) (lf 1826975)) (node (lf 13872496542763149099064) (lf 1153049058962374692) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 548871) (lf 17114816755) (lf 7231916403891613597738) (lf 548871)) (node (lf 1044936280432214152) (lf 13690830915) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259986953) (lf 8265096191712208519192) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 950363986388828202) (lf 1892581) (lf 1892581))) (node (node (lf 13490004103) (lf 3178765) (lf 8707800049377184710706) (lf 13490004103)) (node (lf 11289920813158002606098) (lf 1144021519950659638) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854109071898132620) (lf 1144001175227432990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 17180549180) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295408773) (lf 3244349) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 102264782405656) (lf 136902151184567) (lf 136902151184567)) (node (lf 64327135043605) (lf 9371954898024021098554) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 6272631652368769122316) (lf 17114734831) (lf 17114734831))) (node (node (lf 105014032031887) (lf 3162479) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 131955086458956) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 1004417075240370184) (lf 1007709) (lf 1007709)) (node (lf 68727597867109) (lf 1153011674090078222) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 1062942977796046890) (lf 1597587)) (node (lf 7315218445) (lf 16643981379) (lf 7315218445) (lf 7315218445)) (node (lf 128107668971721) (lf 7084369466302363254814) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876069) (lf 950360688256548912) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3424537) (lf 936853181466918972) (lf 13624500363)) (node (lf 16443138197) (lf 927847087293972544) (lf 16443138197) (lf 16443138197)) (node (lf 131405666967755) (lf 864791192335286326) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 1062977069569114216) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3408201) (lf 12282224791) (lf 12282224791)) (node (lf 67624193466427) (lf 113260301500446) (lf 67624193466427) (lf 67624193466427)) (node (lf 974937) (lf 8265096213702441074752) (lf 974937) (lf 974937)) (node (lf 62129856716849) (lf 6789167508031340363788) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368227) (lf 3408249) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 136354475212896) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826971) (lf 1004407179904008204) (lf 1826971) (lf 1826971)) (node (lf 8523817079) (lf 8707908119275567382548) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 141304358969585) (lf 8560118009296671146032) (lf 13221568645)) (node (lf 12819243175) (lf 954870333587488792) (lf 12819243175) (lf 12819243175)) (node (lf 13893197963) (lf 9371783745845017919518) (lf 13893197963) (lf 13893197963)) (node (lf 15906676933) (lf 1098994319367241776) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955787) (lf 3211559) (lf 1071984262045827132) (lf 113810124955787)) (node (lf 65424767508519) (lf 1117002671837872200) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843434569) (lf 1008906380411404342) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389501035) (lf 7674512142180183867400) (lf 8389501035) (lf 8389501035))) (node (node (lf 14564139161) (lf 3490133) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 12214829110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 954873080487510088) (lf 2023635) (lf 2023635)) (node (lf 141303419363505) (lf 8560081960708442816524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1892519) (lf 3383707) (lf 1892519) (lf 1892519)) (node (lf 46734412128261) (lf 711652312329994264) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305037) (lf 950356288330924052) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 855774093315112996) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 8560172052492199690288) (lf 11208302727)) (node (lf 855780697633505422) (lf 927848736225869854) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912724082829) (lf 918821193724297246) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 122608297689148) (lf 16577847527) (lf 16577847527))) (node (node (lf 1243006692703223812) (lf 3309875) (lf 1153035866970128452) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 1117009268907638868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353741) (lf 8855337977568157040698) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 140746615652360) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269901) (lf 3490145) (lf 1269901) (lf 1269901)) (node (lf 69823216672799) (lf 123158187999296) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288921) (lf 1080987064193646688) (lf 6510288921) (lf 6510288921)) (node (lf 9445818463007429755056) (lf 1044912086343712780) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15637880999) (lf 12214255651) (lf 15637880999) (lf 15637880999)) (node (lf 5302198343) (lf 837753101896597528) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348696) (lf 1062965521542905892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956283577) (lf 1153052357497307172) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1106053) (lf 16846250171) (lf 8781442906086034505770) (lf 1106053)) (node (lf 15772115115) (lf 13826023502) (lf 15772115115) (lf 15772115115)) (node (lf 48933166948361) (lf 9371900836136794882072) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 950373881993625642) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3211535) (lf 1098979471933276216) (lf 900803497552822404)) (node (lf 16308953267) (lf 918841538850160698) (lf 16308953267) (lf 16308953267)) (node (lf 44535523139599) (lf 7822257256844736544822) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638257865) (lf 950367286265937982) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080579607) (lf 3408193) (lf 2080579607) (lf 2080579607)) (node (lf 1581241) (lf 113259898847256) (lf 1581241) (lf 1581241)) (node (lf 134704738771141) (lf 1116994970491748410) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040943823) (lf 7674584201973245181964) (lf 16040943823) (lf 16040943823))) (node (node (lf 1843359) (lf 3375473) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 116562057658446) (lf 1581121) (lf 1581121)) (node (lf 679963) (lf 1004392886252634124) (lf 679963) (lf 679963)) (node (lf 13724936103172250681444) (lf 8707610881700160389140) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1409359877) (lf 141304358985967) (lf 8707718980185845383210) (lf 1409359877)) (node (lf 4094042125) (lf 1015875) (lf 4094042125) (lf 4094042125)) (node (lf 8560262138234951729288) (lf 8264961087021922041886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258149) (lf 122607358148656) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472331) (lf 3408159) (lf 1098982770468175932) (lf 13758472331)) (node (lf 16443023509) (lf 1008913531800387648) (lf 16443023509) (lf 16443023509)) (node (lf 131405532717199) (lf 8265042165009354391606) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 1071986467847127148) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 3391821) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550600218) (lf 136350046027806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679959) (lf 9371900858127027437632) (lf 679959) (lf 679959)) (node (lf 62129454063665) (lf 7674611223571009454092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1315106069256880132) (lf 3506553) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 17248559281) (lf 16107143280) (lf 17248559281) (lf 17248559281)) (node (lf 2056395) (lf 1098994316951322636) (lf 2056395) (lf 2056395)) (node (lf 7986896951) (lf 6494019616045590200356) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074183301) (lf 141304358904001) (lf 882802288551755824) (lf 11074183301)) (node (lf 16040583345) (lf 1116999920173121560) (lf 16040583345) (lf 16040583345)) (node (lf 59928551710789) (lf 8265006123018195828766) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 116010422599730) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706439) (lf 3326247) (lf 1099008059235991612) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1144024264971190339) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192781) (lf 9372062982216054931510) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501005) (lf 6494019600652427411464) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080595979) (lf 3424599) (lf 2080595979) (lf 2080595979)) (node (lf 8389140541) (lf 112162668904506) (lf 8389140541) (lf 8389140541)) (node (lf 1826967) (lf 1144024264971616328) (lf 1826967) (lf 1826967)) (node (lf 132507057856689) (lf 1153018271025725452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282290311) (lf 3506559) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 7379517368183718068248) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810637) (lf 950363984912433172) (lf 1810637) (lf 1810637)) (node (lf 66528440393785) (lf 1071946878650122276) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13355835527) (lf 3260675) (lf 8707908134668730171440) (lf 13355835527)) (node (lf 1071961176731336846) (lf 89620801880094) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 121510062301381) (lf 8265096195010743402526) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 116012436029500) (lf 1908841) (lf 1908841))) (node (node (lf 1243039678253408260) (lf 3506487) (lf 1153055658179723332) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 123153624596515) (lf 66524816023607) (lf 66524816023607)) (node (lf 1080987069898670284) (lf 8855355991966666555450) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13503584177088541573222) (lf 8707800026287440527368) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1810573) (lf 3195235) (lf 1810573) (lf 1810573)) (node (lf 106115691405471) (lf 139650862661696) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272277) (lf 1144037459111149664) (lf 15101272277) (lf 15101272277)) (node (lf 7986896947) (lf 140746884087820) (lf 7986896947) (lf 7986896947))) (node (node (lf 15637815461) (lf 12482723875) (lf 15637815461) (lf 15637815461)) (node (lf 98531217785703672605851654) (lf 7822284261949826400280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248821465) (lf 950352991003951142) (lf 17248821465) (lf 17248821465)) (node (lf 9445854497302812360888) (lf 1044926379994873894) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 8707664936990316838954) (lf 1597573)) (node (lf 4094042155) (lf 14228676692) (lf 4094042155) (lf 4094042155)) (node (lf 99135164195684672269221896) (lf 9371954879332323426328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 1062972119015325738) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3178773) (lf 7674728341350577111096) (lf 2885804043)) (node (lf 102816619585683) (lf 1080966176089964602) (lf 102816619585683) (lf 102816619585683)) (node (lf 61028197556295) (lf 9371783759039157452854) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899593) (lf 1062972120357503038) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84022336846697872777953286) (lf 3547567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622809) (lf 136349643374616) (lf 16711622809) (lf 16711622809)) (node (lf 134704470204565) (lf 9371846814931498893376) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718415) (lf 6272640659568023879692) (lf 17114718415) (lf 17114718415))) (node (node (lf 1843353) (lf 3506545) (lf 1843353) (lf 1843353)) (node (lf 35738222010417) (lf 13825441870) (lf 35738222010417) (lf 35738222010417)) (node (lf 104576584825608356753915930) (lf 950356287794053132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662549) (lf 792714902304587796) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483134469) (lf 140204578889919) (lf 1153051258388316202) (lf 2483134469)) (node (lf 7315365925) (lf 17047249022) (lf 7315365925) (lf 7315365925)) (node (lf 5302231115) (lf 7084387480700872769566) (lf 5302231115) (lf 5302231115)) (node (lf 7852564549) (lf 1004410480854859824) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 3522847) (lf 1098986069003108412) (lf 43432789794827)) (node (lf 134152365310100) (lf 107215269625920) (lf 134152365310100) (lf 134152365310100)) (node (lf 8781650092566125297806) (lf 918834387863830582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 140753462091886) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573028832560988168) (lf 3359055) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 105565330604086) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 9371954901322555981888) (lf 974871) (lf 974871)) (node (lf 13577312604388730732592) (lf 9002776796880513089548) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 17046683772) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 1004396184921784334) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 1153014974101405732) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1105927) (lf 1157564758855909600) (lf 1071953475719888944) (lf 1105927)) (node (lf 16040419495) (lf 819744752982736926) (lf 16040419495) (lf 16040419495)) (node (lf 59928551661581) (lf 7527172388865490616350) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 950363987328352312) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3391789) (lf 8707800055974254477374) (lf 1543675923)) (node (lf 105015777091763) (lf 1117004870861127756) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 7822284280641524072506) (lf 114912858317001) (lf 114912858317001)) (node (lf 1080994218402152652) (lf 792708305234821128) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1269899) (lf 3391835) (lf 1269899) (lf 1269899)) (node (lf 35738356244511) (lf 131953878499386) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076798002143725928598) (lf 9372026965513663807564) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419314385) (lf 8707664920497642422284) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11879637157) (lf 107212987195422) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 819738703387082776) (lf 125908377247941) (lf 125908377247941)) (node (lf 778271) (lf 140751649538068) (lf 778271) (lf 778271)) (node (lf 13872496543863466164312) (lf 1153029267752779812) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 1153051258790969392) (lf 1188963496369373188)) (node (lf 167133284139057) (lf 878307492667850806) (lf 167133284139057) (lf 167133284139057)) (node (lf 130306155323533) (lf 9150593953745941037086) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738633) (lf 129749620514876) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408787) (lf 3277113) (lf 1153055658985029712) (lf 14295408787)) (node (lf 1405189058732695606) (lf 1144037463741677664) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 680003) (lf 8855364999165921312826) (lf 680003) (lf 680003)) (node (lf 13503584176538450182222) (lf 1153051256106614792) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 34636696870927) (lf 3342691) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114341567) (lf 123158724870216) (lf 17114341567) (lf 17114341567)) (node (lf 15101272265) (lf 1144050653250683000) (lf 15101272265) (lf 15101272265)) (node (lf 16846348531) (lf 8707800028486463782924) (lf 16846348531) (lf 16846348531))) (node (node (lf 12416589961) (lf 12885426211) (lf 12416589961) (lf 12416589961)) (node (lf 15503843527) (lf 7822320290746845429784) (lf 15503843527) (lf 15503843527)) (node (lf 876645) (lf 1098994318696153126) (lf 876645) (lf 876645)) (node (lf 9445854496202495295672) (lf 8707745999584586399782) (lf 9445854496202495295672) (lf 9445854496202495295672)))))) (node (node (node (node (node (lf 286725) (lf 8389615675) (lf 6789194546121779052586) (lf 286725)) (node (lf 1044936280432230564) (lf 13423108168) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259987013) (lf 8265060162915189489688) (lf 57729259987013) (lf 57729259987013)) (node (lf 942187) (lf 950360687853895722) (lf 942187) (lf 942187))) (node (node (lf 1188989885655097348) (lf 3227913) (lf 1062947375842558002) (lf 1188989885655097348)) (node (lf 1466419) (lf 1008906383028650038) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 9372026940224896368670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196222757368004680) (lf 130856849883196) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268876933) (lf 3506491) (lf 1153052362329145452) (lf 10268876933)) (node (lf 12416639129) (lf 139651063988348) (lf 12416639129) (lf 12416639129)) (node (lf 1990867) (lf 8855446063959214129210) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 6493920523659648335884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86441664369572064459407374) (lf 3309929) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325179) (lf 113263388508236) (lf 17114325179) (lf 17114325179)) (node (lf 9150593986187708924056) (lf 936823494854443016) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867123) (lf 1153055654421626892) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1204363) (lf 2089087) (lf 882798990016872490) (lf 1204363)) (node (lf 7315218469) (lf 16107044931) (lf 7315218469) (lf 7315218469)) (node (lf 128107132035269) (lf 9372062965723380514840) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 140751649718314) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3277079) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 16443187379) (lf 900825489529700416) (lf 16443187379) (lf 16443187379)) (node (lf 100949364644900102929465358) (lf 8265006136212335362102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145161) (lf 1062965524495695952) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671546515) (lf 3293509) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399027) (lf 105563719991326) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002017000365523092) (lf 9371864829330008408128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946225) (lf 1153012773467504652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 352291) (lf 3309941) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 14228095060) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810587) (lf 116007872462860) (lf 1810587) (lf 1810587)) (node (lf 1117027414004498644) (lf 1062930883168141332) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 9463472261) (lf 9445881521099197104318) (lf 1153019372953288752) (lf 9463472261)) (node (lf 12819243179) (lf 900809545872900120) (lf 12819243179) (lf 12819243179)) (node (lf 15772262603) (lf 8855274911780210950174) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 1062972119417978928) (lf 15638241477) (lf 15638241477))) (node (node (lf 1216014782356905990) (lf 3309861) (lf 1098992666072973372) (lf 1216014782356905990)) (node (lf 34638441930791) (lf 1008916280780783688) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412365) (lf 954863184882860086) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 630578718649188360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14563877013) (lf 3391829) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 123157516910646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023641) (lf 8855355999663247949896) (lf 2023641) (lf 2023641)) (node (lf 141303419363561) (lf 7010555458514021908492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10847144912192639614982) (lf 3506557) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 7822131139562495524888) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1062965520066510862) (lf 8389369941) (lf 8389369941)) (node (lf 16577880247) (lf 8707655926492527198244) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 1157561459784024256) (lf 8707718983484380266544) (lf 4765048839)) (node (lf 16040583335) (lf 900809546275553310) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939107644646129676) (lf 8265060166213724373022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 1071979319209607224) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3195187) (lf 8560226106682844512324) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1144027568137027662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353743) (lf 9371810782835944980538) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957302001868) (lf 7674674271766769500168) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 12550627475) (lf 3408225) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 112163071557696) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973385241) (lf 9372026969911710318676) (lf 5973385241) (lf 5973385241)) (node (lf 8892402629997261095088) (lf 855760899175579660) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879637129) (lf 10940039198) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 8264979098121896673304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 116009483075620) (lf 1843297) (lf 1843297)) (node (lf 141303956300021) (lf 8781713118765142343716) (lf 141303956300021) (lf 141303956300021))))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 7674638261661448142890) (lf 155659)) (node (lf 1400875) (lf 13691805772) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8855392002071987912728) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 1004407181917274154) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 3195149) (lf 855785088431390776) (lf 10268778629)) (node (lf 11289920815357025861650) (lf 878307492936286266) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8707854107422429315212) (lf 7084387493895012302902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 17181597756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1745045) (lf 3277119) (lf 1745045) (lf 1745045)) (node (lf 12416639129) (lf 105563317338136) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 9150666026733141884986) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194319) (lf 6493992581253686394892) (lf 16175194319) (lf 16175194319))) (node (node (lf 8191210140077751713934) (lf 3244399) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 136353133035596) (lf 140200551833759) (lf 140200551833759)) (node (lf 761883) (lf 1062965519663857672) (lf 761883) (lf 761883)) (node (lf 68727597867093) (lf 792711603769704462) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544365527102) (lf 1071950177185005610) (lf 7158066364012550996100)) (node (lf 4094042149) (lf 16644595832) (lf 4094042149) (lf 4094042149)) (node (lf 8560262142083443769540) (lf 7379517371482252951582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726437) (lf 1004403883784994864) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3490073) (lf 1044939574134423612) (lf 7453250302387237781643)) (node (lf 12416491669) (lf 954868685058244672) (lf 12416491669) (lf 12416491669)) (node (lf 114912858300559) (lf 9371810780636921724982) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976939) (lf 1062977070374420584) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3424585) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 116558836432926) (lf 33539064487979) (lf 33539064487979)) (node (lf 729111) (lf 8855392024062220468288) (lf 729111) (lf 729111)) (node (lf 62129722695761) (lf 765688906493804556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400995) (lf 3424633) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 15033401440) (lf 17248559295) (lf 17248559295)) (node (lf 1728715) (lf 950367282910494732) (lf 1728715) (lf 1728715)) (node (lf 8121147495) (lf 1153049057888632852) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000375941) (lf 141304358969569) (lf 8707691961886615994416) (lf 10000375941)) (node (lf 11879637135) (lf 1008895936929988632) (lf 11879637135) (lf 11879637135)) (node (lf 8634004080183119200394) (lf 7527136360068471586846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676901) (lf 1099000916437008432) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706443) (lf 3227943) (lf 1099005860212703292) (lf 13892706443)) (node (lf 34638307680295) (lf 109962102538312) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192783) (lf 9371954895824997842998) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 7674584199774221926408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969822186296669536392) (lf 3539285) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575931) (lf 139650191573046) (lf 4362575931) (lf 4362575931)) (node (lf 1728663) (lf 9371900862525073948744) (lf 1728663) (lf 1728663)) (node (lf 132507191877809) (lf 8707655913298387664908) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282290311) (lf 3408255) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 9371657641756916432920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843421) (lf 1004399483859370004) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363702) (lf 936838887815741476) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 8707746005082144538672) (lf 13355786375)) (node (lf 1071961176731369638) (lf 954870333990141982) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130305886871749) (lf 9371864810638310735902) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 116011630624828) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243039678253408274) (lf 3326259) (lf 8707908145663846449220) (lf 1243039678253408274)) (node (lf 9076653868811560468630) (lf 116561319788628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353737) (lf 9150485882748046737466) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897103) (lf 7674701293364533772296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403094669) (lf 3514795) (lf 10403094669) (lf 10403094669)) (node (lf 11732417495893935570974) (lf 131954281152576) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8120901705) (lf 9372026976508780085344) (lf 8120901705) (lf 8120901705)) (node (lf 1990771) (lf 1062926485121630220) (lf 1990771) (lf 1990771))) (node (node (lf 15637733513) (lf 12215148598) (lf 15637733513) (lf 15637733513)) (node (lf 4899528711) (lf 9371783742546483036184) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457348688) (lf 1062972118612672548) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956185273) (lf 765703200144965670) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1138821) (lf 1144052310303654074) (lf 9002803834970951778346) (lf 1138821)) (node (lf 15771984011) (lf 14227767331) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 8855446045267516456984) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1004417077522071594) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3244303) (lf 140749836877880) (lf 1138699)) (node (lf 12550824083) (lf 954870335869190202) (lf 12550824083) (lf 12550824083)) (node (lf 61028331806791) (lf 8264979114614571089974) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905372803301) (lf 1044951124778221630) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3691192343) (lf 3440961) (lf 3691192343) (lf 3691192343)) (node (lf 16711688377) (lf 116558433779736) (lf 16711688377) (lf 16711688377)) (node (lf 119311307415701) (lf 9372062984415078187066) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452495) (lf 8560027917512914272268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12953313433) (lf 3441009) (lf 12953313433) (lf 12953313433)) (node (lf 35738356260921) (lf 123159127523406) (lf 35738356260921) (lf 35738356260921)) (node (lf 1007691) (lf 950350790235832332) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798484) (lf 6494019607249497178132) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483101701) (lf 141304358985919) (lf 1153025969620500522) (lf 2483101701)) (node (lf 7315365937) (lf 1597564) (lf 7315365937) (lf 7315365937)) (node (lf 8560262142083443769480) (lf 9150404802561591132190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852630117) (lf 950363986791481392) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472325) (lf 3440927) (lf 140750239547452) (lf 13758472325)) (node (lf 101167016476820) (lf 1080971125838446656) (lf 101167016476820) (lf 101167016476820)) (node (lf 131405532684431) (lf 900819989354315830) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 1099008065611399276) (lf 16846266603) (lf 16846266603))) (node (node (lf 31337759285257) (lf 3440973) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178115550791936065562) (lf 10604216350) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778263) (lf 8855446067257749012544) (lf 778263) (lf 778263)) (node (lf 13577312605488510992464) (lf 8560054939110678544396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1351813) (lf 3539321) (lf 1351813) (lf 1351813)) (node (lf 1153027620231119024) (lf 139654083887216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1663131) (lf 140751649472524) (lf 1663131) (lf 1663131)) (node (lf 8523800679) (lf 765702100633337892) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221666949) (lf 141303956250849) (lf 936845484885508144) (lf 13221666949)) (node (lf 16040468623) (lf 89620399226904) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162629) (lf 8855301933377975222302) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074085041038983332) (lf 1062965522482430002) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13892837519) (lf 3195179) (lf 140753326932028) (lf 13892837519)) (node (lf 93696104703966975552176150) (lf 954875284275494988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192777) (lf 1144014369366966326) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623630630988) (lf 765686707470549000) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3959676955) (lf 3490135) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656265465914) (lf 113262180548666) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2023623) (lf 8855446073854818779212) (lf 2023623) (lf 2023623)) (node (lf 141303419347153) (lf 801717703512834060) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15503646887) (lf 3539327) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 8264961083723387158552) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 1004407180440879124) (lf 794719) (lf 794719)) (node (lf 66528440295481) (lf 1098968476816998436) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 9003056039848619868208) (lf 7305658333200028598407)) (node (lf 1071961176328683662) (lf 107212987924510) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 9150539910550412492830) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642343) (lf 122609505796156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268876947) (lf 3522871) (lf 1153049061915164752) (lf 10268876947)) (node (lf 66524279136281) (lf 123156242071648) (lf 66524279136281) (lf 66524279136281)) (node (lf 1080987069898670280) (lf 918836586887086138) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503521126143666995278) (lf 8781587002582412951560) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14832279693) (lf 3228003) (lf 14832279693) (lf 14832279693)) (node (lf 140200686117051) (lf 112163608428616) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564368585) (lf 1117024657305698416) (lf 14564368585) (lf 14564368585)) (node (lf 16577896691) (lf 8707718963693170966540) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416491657) (lf 12483584058) (lf 12416491657) (lf 12416491657)) (node (lf 13893181639) (lf 8265006119719660945432) (lf 13893181639) (lf 13893181639)) (node (lf 17248821457) (lf 950356289538883622) (lf 17248821457) (lf 17248821457)) (node (lf 9445854497302812229816) (lf 1062940778772791334) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347516) (lf 828755793951522858) (lf 1138823)) (node (lf 3288686605) (lf 15033720928) (lf 3288686605) (lf 3288686605)) (node (lf 99135754527527676485877768) (lf 9150666008041444212760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 1071972721200316458) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3195157) (lf 1153029269094957112) (lf 9597722763)) (node (lf 133603213631667) (lf 1080971125435793466) (lf 133603213631667) (lf 133603213631667)) (node (lf 43435743043599) (lf 7379562420672666271798) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712016101) (lf 140752455188542) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893331) (lf 3178821) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 10201563160) (lf 16711688377) (lf 16711688377)) (node (lf 9003002018649834406084) (lf 7822338327135587500096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762366017742) (lf 6494001588452941152268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1843393) (lf 3178869) (lf 1843393) (lf 1843393)) (node (lf 11806208975238779568176) (lf 139651802185806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827037) (lf 1004399483322499084) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 8560081965106489327636) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630618117) (lf 140204578824383) (lf 1153055656434892842) (lf 4630618117)) (node (lf 7315169293) (lf 878288798956634136) (lf 7315169293) (lf 7315169293)) (node (lf 7181279307) (lf 7379535385880762466334) (lf 7181279307) (lf 7181279307)) (node (lf 7852564517) (lf 950373882396278832) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794823) (lf 3178789) (lf 140750642249788) (lf 43432789794823)) (node (lf 134152767963284) (lf 1144019869408149568) (lf 134152767963284) (lf 134152767963284)) (node (lf 8781650092566125265038) (lf 9371864823832450269238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 140753864646772) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893333) (lf 3440975) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 9150666030031676768320) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 1153014972490792972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1324087979878400006) (lf 3391869) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 614467) (lf 6715326495137909162008) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 1004399483456716814) (lf 6510321749) (lf 6510321749)) (node (lf 17114800375) (lf 792723698397610020) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1006706695) (lf 1157564758855909568) (lf 1098975073886765104) (lf 1006706695)) (node (lf 12819193999) (lf 878301993499017246) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947140) (lf 7822320294045380313118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 1004407182856798264) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3178801) (lf 8707908142365311565886) (lf 3422724115)) (node (lf 105015642841255) (lf 112163273277516) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573325) (lf 8265006138411358617658) (lf 123709085573325) (lf 123709085573325)) (node (lf 131957302051044) (lf 7674638242969750470664) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1532059) (lf 3440987) (lf 1532059) (lf 1532059)) (node (lf 69823350956091) (lf 136351925076026) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777753) (lf 1144027563506499662) (lf 1777753) (lf 1777753)) (node (lf 132506789224625) (lf 828739301277106188) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416508069) (lf 10200834072) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 7084387477402337886232) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 950352990869733412) (lf 1843423) (lf 1843423)) (node (lf 13872496543863466164280) (lf 8707800041680603316260) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 1153052358302613552) (lf 9740205143286557491204)) (node (lf 1581233) (lf 900827140072210486) (lf 1581233) (lf 1581233)) (node (lf 130306960629957) (lf 1008893186271871006) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 129756532932668) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295408787) (lf 3309881) (lf 9003074085033454960744) (lf 14295408787)) (node (lf 1405189058262908952) (lf 1117024662070427760) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942163) (lf 9371873833230728282170) (lf 942163) (lf 942163)) (node (lf 140203907735787) (lf 1153055654153191432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960965571011592206) (lf 3178857) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325111) (lf 131954818023496) (lf 12819325111) (lf 12819325111)) (node (lf 16711950553) (lf 950352988990685192) (lf 16711950553) (lf 16711950553)) (node (lf 16577880243) (lf 8707908114877520871436) (lf 16577880243) (lf 16577880243))) (node (node (lf 15637881009) (lf 12886237248) (lf 15637881009) (lf 15637881009)) (node (lf 13893165191) (lf 8265042148516679974936) (lf 13893165191) (lf 13893165191)) (node (lf 942181) (lf 140752454991910) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 8781532975879558823974) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p41536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1677482cd1dbe08dc77a821d1db21aec0d582351d92028c10c832523163bc400280071dce077c0fc82a3055e3b4c2198ee51d9a06948be8d8a800f362405186bb0356086419280511b1a001c43588cb11ca1b9c7728341067e0a5c19c8eef231a3b4c0e5802f078a16ec24286e4a31b069416381c1037e19840318ef704c63b2a8c4c72b0d051b9e0d4877323120a2a003c6bb23163bc431e86e6800b001400380431d9a0ad415482af1df23b94773863d0ee60a3c472886b0dcf25fc36f8efb0e421d043a88ef71de61f64373518b89061b928c4c2c3058a3bbc12c8ed2a30f1b0c2dd49a1934226ec4c048d791ae09f28c2c9730dc9460e35b86e4a3030f041f4c48307d145d61dd863d0a1a0f4a8b7c47f08de16ea6c5c77301be362a8b4c64f1dea08dc7744d8b81e60a3c44e88b193722392440c8811161361e1308ef6934f16d424649a58f2e03cc8bb89a693470f041f4497d9372232a439c873119d21f6305887d12f925ce35b86b90b75235e46589b911bd076e315802f03b618ac01787cd114704bc176487f919a1dc64dd88d6859b0774166476f91ca21ac44e80f2859b0b3477443ad81be0a22166c76f1dde0b3477c8771064e0eb243bc87711d521ee0af83468ee33b4c0f88ee70ede3bbc16382cd1df206948b48ecd03ea0aac7798ee50cbe037c3b8476f8ede3ba23b8c28911ce21bc46681c08edf091c76c82cd1df20aac772832f1da606940f88ee7058a45a476680df0512239c43788cd03ea3bcc32f917488731d6477d441391ca26e447c43ad85563b92166ced308720b340fa8ef2859b07c477382c71dde3ba40d2865f059a206477a8efb0c9e1d6436f86ad0d763b641298ecb013a4574466886f11ae0d4c10842cd83e23b9c32f87d90c6245a4766876f0d0e10148be8799133e21ac46581f11dce1f6431891691d9a197c3b78687080a45f43cc89a710f6228c4d28877124a268c439890d0d060b3416582c722de3b943c283ad0dfa104c77846fd8782016432a83e4882745a4766840522fa18c46c58d870776010c209840707a614fc4aa887f127e274437e86d31de91bf64c689730e42197c31881a51b16193c37086ad0d6a1aec3058ef71db21dc48ae882d0dfa10f42525175a2ba094c76543ada2d23b3422883ad1de20eec02183d2875b1c840f88ee7058e3bbc8b48ecd035636241e080590caa0f9c2e885230af215d41d68ef522ea45fe30f86de875b1c843918efb1dee0eb441d8864a2fb142c2868ef112170f0402c865507cd1dbe0f88ee70fb218c41638eef22de3b948b48ecd035625fc4c0886b10de232c44f890b13421e643ca850b0a1a1dbc77883c100b219541f48ee922ea3bd411582471db145d677482c109063b248ba8357064a08a41508ed9004e45ee35d8218a2eb00ec773865f034a0bcc076800b038510e676981a522d23b340f88ee703ea3bcc31887d90cbe10e4285850d1de20f0402c865507ce1014343917512fd10e676981f51de6197c0f88ee70fb218c43c291691d9a36248bd8ef10782016432a84390d061a1c390840507ce0f942e885230af215d477d83b510cd10e60d2897f130221ac43788cb113e10e4000917ca2f707d4779865f03e23b9c3ec8631034a45a4766804322f61c84341897f130221ac43788cb113e10e48bec00b01e545ee8b48ecd008607d4779865f03e23b9c3ec81a522ea0eec318891f12fe267c1e986830f32114436786e31de945e60d281c0a2ef21ec451517590d6232c0e051738d761b7a8b8c6bb0dc145be0f88ee7058a06943b991691d9a037c14688e710de23340fa8ef30cbe07028b4c1f11dce45a477a864f03ba07d415482b51da63bcc7748ee51df2069432f82c50ee63bec3ac86df0d763b6419781c1051645b6466916b9376239a8b4d16902e23b228b4c2411dd112462a482ec891712442d1848aa2cf45140bc51658aee458e2e98522a2c32244491c9a91245230e4d488c2a2bf1b14056821892ef21cc4bb860a8dcf196c34146e38dc6183c373515d834e018c0e1515b939a22ca8acc6470d55455e29f88b7136225528aad15722aa134c2628b98a2af45545bf84c916f145565c38b8d099a2dda8a9c0610cbe070a8a8c0ad0b75453e3bd86450f4d45364d789b1122d17d62ef85f50be6210c2da84b8936726cc498c99b1261452e2ef84df088a12ea852c5e1226536ae6d58dad0ab9413682687350e664292826d04d0e5e413a3e7c6bd0e3d1df62ae85bb0efa18ac40787cea2932054409862a82c744840c78163005d10e632f81c4886710e42a284328d7f0f0428e865107d11af635f86bd0b75451e2c1814ea28b056c0ae802ea287259c345c9c1128d1a2634585fb0d1145064e08966a27f10f4230513d889a130289dc5e30aba20cc2dd5139863204240a745378a7a14dc41651378bc20fdc22284dd097544d62ef84e322670fdc25f513187ee177c27184baa25f2044423512d8bbe13a42e685f8a257178c3e58811109644a61318348a24f22cc4e688a8a24b20b41a2c8bb12de27521a1c3450b720d0a891c65b0d661bda890c12702c2063a88fc6450d5544762ab85472237024c21a51198ae60bdc3f0511786c2443288ac7290e4a432a889c55b0a8e024c08191118632053a887c5d70ac216fc2f6510d82360602885c56d0bd1029605080a50b75) (ReplayFast.packedGroup 6 0x4142bd8522a43f1e143f051bd8bbe13bc2be85f89237247448d496d92da0d448de521d93a625064cd8940a3af17741b691d6a437175c3d8880b06d2486641691b70bd9485e33f86cf219548468a492108bd315a426b85e8a42b0dfc76752138a0e16ea908c37f068e0d2414f91aca41f1f0c3fb520d900246ba905c5cd09da17e28fec53b0271475e40091fd221922ce4898919139a25bc459896d23ae06028d5d1ab022a25c40c088bd923a22f2904c2910f860dfc17448f3936223ca903c969240b26c445652038d9e4422900c7c10f7a18aa8ffc5cf23d53ba61d0880b02ae244c4e68ee8a3fb0d148d751fb81fa00ba6c5cd8b030146f68de83a0a3f327044df8822a3ef244c48c89cd12de22cc4b681810b1e17b28d3c363234e46c2475c8eb139547d638584b8a38f471c45951f3901e203431551f18a0e20343c148bb917646f41d151ef8bc620441c4884aa3db140c2e88522a3d7140c291451f87aa147a8f4c11b2281479e2e185d7122625944de83a30bde1ccc41151e58c861b7a8f1c43b091d4786281851ea3bf25bc4b651dda24e04ea8edc115228147662f183910e1a2122769c6971da5475e29785eca3ab1c4c38c862aa3a71e6c3d0862aa3a31c3442151cf85220d0a8e6c80706a220828e5c291068d472637f87050c5547162ed91c4a38f27344b24ee98bb63ba28e2c5ed12ca2734774c8b313963ba28d1c5db2345470e1bf83469ddf159c27d8eee91ef247447b51c1a21e0e848dfc96d237b25bc48c51bb8b021a8c3fd4ef39de6251a8dcc801221e46bc8dbc965236b27344e551b38f8604b4148830905d146c62ed87b906c620b28d7c5db0f720db441651ad842a18aa8d5c56d0bd946a641691a79396273448983a0a34b0d942ee91a38b86239c77a89bf0a5a27044b385ec82031ee41b18ef481ef040407b802ea3430fdc21b519f9db220828cbc9c1137d45062ee835d02ae060277cc94d12de271c410492d928e270449649499362252277bc4fb0ac2144c8a1910e9deb176c40088e7105a26fc779c9c1139d3bbe289813b128e27044554ee9830214f44164ee7870e2112772c8110f7e178c428837710893b7e41085ed1db345044df4ed38f7e178c346862b101e1bfc4214ecf85220ba2765c96f11753b263f08d8d92da25bc4da4d8b8742362645988eb939a244a474c1250f960ba2473c8011041236e2bb85d30a4123662e883d50a41233e17c85730279232e0408671919626e4441466f8ce219bc2ae48af9022068e3e58844800b001476781a31b1521b64da843992de22ba1f4c6430dc1071e0d7919e83473b2477784391dca3ba421c8ee507d23be43b980051d9e3b2477781a3038e3b644678ed3049e21b4765809d042223644d488e905160b0c0f28ee6919f071c76c84391dca0fa477c8773000a3b3c7648eef03460b3c14588eb1322234446d88cf1d96095c77b86b30cc23b7a467c09d00c6363410841c788723b941f48ef90ee600147678ec91dde068c124824504963b2c7698ef7059e018c330828b22da071a1f4c0051d9e233c1f4862d0c7618d477a8ef30eaa45cc8cb48cf8d5a233c77b8d891dea192c3a286de919f10e47728ec91dde3ba40028ecf034621b4769860108723b947648eef059e1acc76c82491d96018c0e388cd1376239c303828a90db0914128886d1db10fa67648eef08723b941f488cf059e3b4c1288ef70cb607a477948cf9d923bbc21c8ee5000a3b3c0d191a11dee092c12882571db23b4c765833100c6027410888d91352233c0df51a18c063b2477784391dca001476781a30cc23b4c122824f1db23b2c198809d042223644d488e9051536260028ecf049646821f4c3e91b123bd2774c3271dd136260028d891d9d46861138ed8836b068c0da43e987d23b2477784391dca001476781a31dd2088c76c8249048a3b2c7698063059e071c46589b9117e06d276fc1c700120842764cee91dbe3b2476c4edf800a3b3c1238d8b9b163b7a8cfc0a30431070616386610381467632586e4a33702ac2dd51958d6e464a2fac5450a8e17d28c6c8a1132223128b4c7c31de3160435487f88383068c0e04ec9800a088c7674d8d8c02071a21cc0051d9e10e477a8d89847a3ba221cd18d1b12057c21c4d89a31a00147678341232910e66c48d8d0872464c7788ec8924f258c4934ef1800a3b3c11d8ee88873465c35d9169000a3b3c0d18245049609247698ef71d96198403184390dc218b43268ef1008a06d40e1919992fa22fa8cbc0051d9e465676c82231dd1464e23984850b7546461fc8436a31f11c42dd518d836200147678ee90476088c11e8ec91db23bd48bdc0a322f545f61fd802e9d9b0eec28683d087d3192c0028ecf00620114020803d1de23b3476483c10a3a0fa28b4cedf000a3b3c6c5c22f1dd11ff62bb855c8d7f015c35f47f58fea151c3fe4d8791c2260e4d4898291cb1ad436f488f82d2059c017486f9376223a436c6b31ded21a6434801290d7059c1a346e7834a0b1414542cd90da004a003c64f0dbd00161668edf22d20b3476f81ab1dd208d410e82371d923b6477a80a30d76086419280051df20ad415882ab1d9a3b9c772839d0352037c0038ed303c6096412e8ef31dde3bdc161872b0512239443588df04f9001e0d482c50512239c43788cd231a070477786611b0d)) (q (ReplayFast.packedGroup 6 0x17ac8a18512a5b7049c07252d98a4e4b5e37e82bea5ab21e44ad52d3881a2542968c64707c94b3e0e48274a593072417648a3839e228a963d2c90fb94ace4b092b3258e0f1c3c2852690d321a444e52cd8d820862965c78f22314b2629c841aa58f19fc3f252b3925e258433f841b0a721f8a94bd17711c54a5621e84a2a4f30aa40f182eaa48b072490dc29105c947de2ab87f8a3eb072417251398c8e0f82895c1b9036e268a166c03501d2020416688849def0fdc2174ed38f0a20724e6c049009a14824e0c12f137701bc2ae49b98b9617e24d8c129005d26be367845e9353213494a499b8bb24aca4c9c585252d26462eb91f69167175c45941638bca058a4c6c1572489262e0ab927893132134769497b8b7e3bda4bcc56b243525d61bf912a92df13948fa43ad83520eb248ec57b2271060e2ee8182837f06940df45f18bae17c2146c1a905190a2e0d4828a851f06a4147428983520a220e1c1a5038508460d38210879f0eec1e743d187760f421e9c3bb07a512962ec84a48a2713ec289450f89f6143a2f7c5d70bdd20b62ed882c830f17740c3417f8bba05fa0c2c5dd030920be2ed882e9057176c41544ab8bb212aa254c5d90951128e2ec84a2894f17642534909923a24224abc96f12ad229e4b788a690e326a443848879352221a4acc9bb12b10b364dd82cc924326ec490489f9376227a460c9bb1181258e4dd898a9273266c49c492b936224aa4b0c9b1135d254e4e08952926b270449a48dd938223724aac9cd12a9240e4e68902922324444c9495f92222622494c9111251250e4b189429133258c44c488992c6222208ec9910239243e4c8890e91fb264447e48a193222282434c9b910d125764dc898c912726e4449460b92f2182a4adc97b0c1525664ba860a8b3b257c2ce495792c216724aac95b0b39254e4ae859c8a7f256429f492b92aa14fa453c9570a7d21d64a9853e87eb24ac1fa411d914e0472009c875002521c64388012a58b1eb492ec80b02ae4972961c65f038b06940e245e98bae17a2960c11b030317740c052bf8ada17ae2eb85ea8a3f15dc2e8851e9063176c41851198f62446288bc5dd222d49f62c2927ca267139489948db8a06236a8bac04322e945a61889168a25f178c897513d8bc244f21f0c3c107c10f9e1e083e68f07141c3c140e58a1203922fcc5df0bf1149e28185268a43140c29045258a061492227c3c5089d0f8e1e083e287cb0f041f244bb8bc212ea201c3c3080508660d78218897b178425e44b98bc212e225fc5e1097d13062f084c09097178c42548438bc6210a423c5e3108d0a860d882a0908b178c42248498bc62122929c38124a547c63e291f0a2f706bc8bd515f835e457a896c57d225944862f29120a57b160435187f8a57704b41c5818f8bca063a291c5790a454ae60ab83592519148e2e98503021e148a95bc3f90ab94ad626a86cf21f54ace0bf859909494ac621e845e8a471e8c291510b8ada175c09e920722154abe35187f2a55b489c3f052ab8bc20fdc2ae52a9904e200443188210d464a9e3c287f89dcf178c3df8ee6a54b241445a52a380f24a861e38430a53f1434726529d8cea10ba49dc96f12754a6e4a689c6a417177c90552998f7e21349495209863a049490452978f7e0c7494ac7f70ff61e6c76952938bc63b9e4088ee68bdb175c2f65291937e2082922c11524894a3e2e684df090d4a362ee8115030149ce2659272a51723ac1d2528981ce47aa943c913074524be4d8892e915b22b44d88917074144ce3879132a477176c405923aa50b1f8c4d589cb939a176c4e5882ca4eb178c3869274a3a3178c8e8528385e21fda940c80b0bb60da43dc882ca38b471493fc52f0a5a449293ec7c306261fea93dc31d0fe9478e36491e2a4f315ac405836b238949de3d887e2834717941c781a2a4eb0e4442351338bca035c899451189f6144291cc5dd247149ce1f6841e932f1cf44d789b1132d49c60d582b8a4df1efc3fb48798026258c43c51ab8bba46aa936c115027544362ee836d221948f62f1923ca3eb0fdc8fa494d92de253249ec9cd127949ae8da89948a3f140c28f48d98a062362934c91b074d26664cd8998a4cf15242ad87f6a4cb244c1d2526380f210da922c8070f5a49726c5c5dd1b1523a618388e8937f49144df526186ba04541d08d892281497e8cb8914a4972044925525d86d644962ed9124a4b748c43f051a98bb646a292cc25d05c9495e085802ea4ab47ec15d879d0f4a18aa8fdc11123f5494e2f2812d02ca063a928c5590aae0ba2457c7cb0bc622ba927c4450b7522be1c188af10224924425524d878e0fb433f841aa497057c8e552498e1a219a923c0b702f148662eb85c3100248624a3c5c7128d49164e089ac85cf0d0c12282e585ca156c173494790021eb427d85650f1e251a892d1250301490e2d285a7068d490627d878f0a2548fe1a883a0a47b0e0c457523b8f5a0d7c8d45239830236241d2523791d60e8a91ac291060e0aea4a3c513128e25344e0896f135a273c4e387dd105648ce391881ca4631a2c4d6522f8f5a3bd276fc5d70ad6170c76f51658a064592482c9c1120948b627d83c90a1d23c64e688f0a45726b43f052298e264892913d1b5135525464e689510a7d48963e287c90c55458e2819162a447166c8d752218a06) (q (ReplayFast.packedGroup 6 0x87c10e8f10a02f417c7a98229202d520e2b59482a90f04548ee928ca90b16342f654838aca15cc60646698b8a144a212c42d084a1572333c6690cce15726b0c5bf0a253046608856d1ac15206111822f203151fe3dc9467a8ce17aaa3ec7ad0f622d3a6b5c1170275331e6638c7906da35aaa3dcd7d06da322294dd29b11cd4ab640092ad105951e68ef85eaa8ef1f846c685eaa8eb1eb43d88ccea6cb1e3c9b254738ae6258490287e30a7a04eaa38c58f0b1a4492a37c5650f1e171c9b2546d86c2046c4c883a0a8d7057c9f253f185ca0aa410248dba7e217b2086c3db021a236aa34c7f50aae1e8421b9443a88610baa33c9cb12c951963c787e0a8c71604351842ea8c30c2c9ea545fa32e22d2a2ec0170129516e8cb8820a8b3029c0175457888a515606b84c0a8a709fc9eb544f86e2513aa28c6bb000d513e3e1830d1d9e0a443fc82e503c60ae2a26c7cb2875512e3c28961223151268879447a6622592a22c4e10979510e02689a2a8830f142dd543f856e204ca1ec6530f4d50ee3868848a87321541bb94378e1a44baa1ad2cb1b1a443aa19c3c7091150c642c830d05064f42a17c859237550b618b83b6a8570a0ca14c373076d509e2df85eaa84b1c2c25c5423a38e443aa10c37d108d5076186941c90db1e3c436541f86fa1c74424541d8f862144937837b28371fec42288490f4219948f954198ab6063aa0bc213282b07540175413861a072413f82e5076e0aac3f48206a8230aec15f8293036e4f8e9f1802ea7db0c0c9f6540fa3e6210aa06d10f28170d9c0ab896522b64b02767c5490a8e0dc476754098f1e4f82a03d119265226ac2cd915b2219501647a88f31d96500e4e89222a803055c1b5880b23894ffe3d687e0a7fb072410353fb8372081a9fcc6950d4218aa9fbc1cb04094fd632593f38d6a18aa9f8cd8d223149be428926ea7df20043d6882d06b24f529f6c37105cf0a4417383b6a7d71c7413a53e992b6249c1e753e7802e4f8a9f2c811068d4f8e2ea80b522cd4f8640087ad103a1f74391882aa7bf02c40bc53dd8d521fea9edc21506914f662ea85baa7af25a4902896511e2045c09d813d01ce01e415d820b050e06f416b53d584fe0eda9e9c7ff23954d860ab9360a32b111c2ea8489090e05b48ca53d186f20eda7d1d0710a1a3e8a38bc6a50fe91c4638b87110c554f3e32683e4a5c7046c97153cd937a20729e5c93b13a94f264038954a78f229c4da53c5823648343dc892b13a14f0e1ff80d522954f0632883e092130ccc48489c8a77f213c93753bd917a26da9ddc9b52773477c2f653b792c21f829dac81110954ece9af8178a763130c9d7c557086d4eb61fb84b8a75717448f685210f0a0f1c96353a98b2e11929d3c961125e4b1a9acc6cf26b2117a9d2d1df0bdd4e8e044812326f54e8621e8954a73f014c1f1539d816e00ba9cdc5b709194e6602993978ca20f9a9cac5850d4a0c8c3fd53938b7e158426883c925ed4e46352927aa5f34be4289538f87ce1934246538d831e4e2e06580d1005d4bfe270844525fd4e261c1884aa70f21343df87fa93531efc4d45385839601da9c1d1c70bd54e063df8842853f0a7c3c1537f8f724bc29bec69f0c554dee2c28323029d4de615b914f057d4dde4a0896aa6eb131c94a537386ce055c960537187ee13d29b7d1b5127a2004378882b0a7212a29b6c6b50dc14dae0368206a6d325fc4ae86f4a6cf155c2605365a4b6144a9b1c6e910554d861b5928ca6bf014c1f2535da536207290ec5db022e1ee445389d5105547f6251921d1055108604f80b8883f108420f850d23f94d6e23293598b2e20729abc5b5091d4d560268094a6a71f2c1c7884aa6a302ec0c7521fa43e47aa971c15725c54d3e0348094a69b0e449a5c81110894d264e8811712554d1e18d87faa68b11f405c5343900220aa9a0c577021e236299fc30525914cf6026804709154cee3e382950f054ce62cb882aa53b0f1c94e53378b3620b299ac21306914cce05280b8a663456c8da9223a44644324dcc57513711c06225870109714cbe0518342a65b1c0431553078f5a200449588a713a2270c4da9306a65720043d6882aa65346bc9139118a64f05940c7532580920252991c8110b75447e322911f25d718643d3492d925a143a094c12925d54c5605a9314927f22dc49f899a90db4c4c4369118a543159c27d81150bba1ec488c89ab135a254434583eb2542143a982c36d260a46ba990d22510854c7e02380b9003e025298ec80b26371eb441652898f0a4a2225ac6bd096a113a93bc2f724ed4c661fb84baa62f0f2497e531588921222989c11705ee04f2988c7ad24314c3e1f684a4a61b1a0c4ac8980a54f4a9c40e530b8c961b7a984c4470b7526c609789b0a60f20ac3ee881d0dd219d43648766a60b27547658184a60715fc42b85f8a60325942f652ff8e1e12f297ec5bf0f1e443c8a1d1430a1d4bee8db85eca5f31a2c4b385eca5ef144434589670bd54bd608787a6824f049c01752f38f5a4bc6400882ca5df15b42f852ed8b021aa48fbd1f708694bae14980e4a5d319441f25231a462143a973c44509714b9605d83ed095148ae2b3878f0b8e144c777868b0a7a48aa971c80b06ce4492970c7b10ace13ec3c785c7223226ac4d689510d16102428752df887a129296ec5bf0f1e) (ReplayFast.packedGroup 6 0x53c6eb958503ce0bb26ebce5b0aa615540f3820105da3a640f98dd71bd60afc15b80410ef60a8431a80db036a397e8c680ec9cb7396c72f4e9da3a61fe26e2ce9f2ae6394a6e0ce9d22f6383a6dfcdc11b8a0e746df55c98bbe17940d055c784be0d2aae2c5df0bca570e18c81a09b2b570c6cf8da9045e3652ae1d5c31bca08d46f455c3846208ec71a55c183f6053aadfc157251956f62f185df10c21a9443155758aa6178c2ef85432ae956ee123834aaae7154c2f185550bca55caadcc3652b6f0d7c6204e5f9c72397c1ce8e6cab070e54ac155b59d3e39a41cb8e92ab6755ac13a55b1887a20044e955af8bc61794ad78c9b1a320db462555af8bc61794ad78cd706ce3232ad7c36b06d230e2547c5e30bbe17945478ac1156a2994abd8ab0ab5b55acac155ab8e8e55b2ad4c5e30bbe179453e8ac1157a2ac455a91b914c9569e2ef85e310c2394aad2c06d00d209c2ac0d5811d25568e59c959f86ba2d8aac2c5e30bca5614acf8c3d2b4355dc62d559fab0a178c2f28c2d195e56761b58c8eab3717fc146559985460d1aaa9c5530aaa554aacbc3b51d3d565624d9122a39716b42d591caab27017c040558f814e563a971c7b925c556462cf854305520aac8f5558f8bc2179412d953d04095636103955d04e9562e8cc95629cb7396c71a83971c5d56262e19400ab0b1794ac2958786ca0d8c1af8c2aab0b178c2f29585193a0d7461d55858bc617941ad83611899560e2d6859f2afe05e2ac0ce69073a394aabfc5df0bca55f608181a09ccf3a1c725839d1ccd55ee2df9400987b0db41b48c3caaf30184aad557786ce339aabac7f910c155ce1c9824d05d555c61639178aadf01840e2556d8bc6177c431556b8bc21794aa5556982e20ada72dc3990736396aab3c72b2acb196c342556380c6556aab0c063037d557e03181c2aabb19942f085e30d6a1cfc38f555b8cc2070aaacc09f01b14ff618293fcaaaf018caaac65f0385554e18182ecaaa30abc0bc554f8b5a167c0bc554d856a05e2aa5c09f2a7955262d685ab2a91509e2b09426aa930a441a55547a38e06129c1c5c12705551644388e0aa87070caa0c6852a7f257c46a553d80d2036216dc11b06da501416d42d38b0a1fea168c2d30a7a0b42a9dc2b90a3a0ada8b0c03f079e458405955398c9e1b92a9bc4290df954d604095339252222aa98c3ed09961292a97c0d724a51c1e38383fd097154b62e8844509c21b6c1ee8486aa5710ac323804d07cd47de2c091f6aa53190c32587f2aa4f15a426585eaaa4b15a4a7455238ad217c29bbc56f0cfe4e9a4e9c4cf0de2274c415852d0a7217ac9bb84a293a7274c4ea894123be128c29585eaaa4315a426b9466aa3f3d147df823f20b51b9e3b986e6a1430134323842b07c9412e851904b0e624282a8ec6bb0c9e1b82a8dc1050a4154663a286e0aa2f26644b55515aa2a41847e5823b1ea95456a8a8fd904623dd2a8ac22f046a3c6a78bcf171fa23db411890589e2f54547a6822f1e2d545611d82351f895416a828fbd1e7e08ec8195505aa0a08a41118f1aaa0b54147ec5513857e544607082a0aa075444a818f2f044e3c42a81c22d2a0554467b78fd3044a40b2846d08d045208ec7dd508d9e72088c78c4f5ba10a3d6c120908caa1f08b486153d5862a4f52a86caf30cfe2b1a7e0cfc12a1a3f6c11b8fccaa1b08bc11990b09f833f04833823d20a5542e18a83b6aa13092c423550789be17e2a82cf75044a40caa81c23f1f6d5406044802ea9ff2c6c26a8b12a9fb162c2f554fb908e21243e491f2a9f317042f540d38b8213542f540cd81a6033401754f784b60822a7ac26f039a4522a79c0550a4d53c602a80590a4153be2e991e0a8e3046c3d8856b06da51c4a23d4470bd953b60af817890d300d494681850b2a05540a9805f125603cc1de8868a51325849029288835306940d482d6a9d71a44384876aa9d3170c2f554e7914203caa72c71d225d538e2b9813aa51315cc9449118a9c3165c2515289a51204eaa6fd1b510554f2e21e86f108ca4f2c41554dd8b4a169c1a4521f8f6215cc9b98157116e47744b080e7243d536e3538436a9b3073433954d78e1a212442385470f92169429091eb0ca247caa6ac4f711b213d2a69c4bf097a15642db818e91b315dc46c54d18aee10daa67c6170d55533602780530a41532e3218208a30f08648af9186a993489442454c7900e2082a62d1f3245321149148846a9871394385876aa98315b42f654bf836a1a144af88c8a97b1a9c3b554bb9016519aa5cc8b526e552de2da8486a96b15242ac8434a847508c96054b384c6063aa58c7b9243152be9528332a5f316fc97c52db837a0b620b0c16125b552b63f089bf10493b2676485eca9571a1404094a99112261a259c4b309e9529e263843d094d04ae2da8846824f04ac0934bfd8aca15bc5fe54a5a78e1f8a92dc78f24b5528e3868764a9431b3c4038822a93f01e4218525ba4b6143aa4ec37d1091255e4ab89c6a937055c1b391dd8236477496054998b8e1e3c77c8512a92f1ec4a3754958432098ca49c80f1095524636a8822a91f1ec43d68cd6a9135224a48948f201208ec7945491843608c41178f2ea91f088c1128f44a91352247df8f0f04523ed2a44d4891e1a08d47db548d843608cc117902ca917088c113905aa913)))) (q (q (ReplayFast.packedGroup 6 0x36f62b592dc9b5b0d9c17b921e9a6319d49fe4c518b1a166c8d54ae7917a275c4174ae58392554a2cfc3e7090d155657382df15c616b42d5859f0a86365453e8c530d7645ec62883b7068e0a642aa861307822b9415685210dbe21643d34ae595c6365457395ce8aab2b8c6298d95014629f457382df18a2563cac6825d039645ec2d585ad068e0a6414b86bb035e2b942aa4c5398a634c4705822f1bc134c610e95ac98a738d46f282231c0531461b9917a95cf2b9c57195e095cf0ecc16f4ae595c616b42d580472ad609cc051802f04320a5c1a34a8f802a007c05c4a7daba229f4117823d1c8d29f66f282371bdd0b7e53685e316ea0b7c59e85df16da1794593947116e2148c5b591b916e52996029864d23010b7e57182df1b2a29f471a8de5044608f47018a651c8d29f657182df1b2a29f46f4821d046e37845328dee94fb2b8c16f8d95045e086cae88e0b14cb45ec1bf91ca8aab0834102866b039618ac0178645009e0afa16fc5df0bca570c0db81b9035629b457185530a8655fcaa78a6515ce0aacac882df2a9257946988a7d1c6a382c1108e832302314c2aa4a7d8356154c2a18a8f1c0638946e582371c3a460453e8e12951f06ac2a98543043a08ac6e78e4f1c8e460471e8a7d8a1a15565588c51005e1fe404f81e32aba09c216fca652afe2b8c16f85552b0a39b4707821d1c7115562a985df0aaa17942a182ed03c229f216fca6515ce5644155957f2a9e06dc0dc81ab14da2b8c2d685ab0aa6178c2f28543072634c416f812926762a3c017809f04e21c0c57287f72b561fe2381c7090e0618aa532d57f2a9e06dc2d685e30bca028c5328dad072634c409495d49b5b2994abf954f014608643608ae30bbe15542f285430342053c0f095b294cb55fcaa780a30b5a16ac2ef85550bca150caf28dad068e472c1558a6514fb053c0d04a65836e06ac53685530bc6177c2f2854303f61fe40d08089005e2b0455a8a6514fa51c455c4dadaafe553c0db81ab2bca29b42cf8543014634c401783c10a420dfcad44d318bbe15542f28543034202240a74ae78b5a16ac2a98555069634c46d682e92b0a39b45738e0e9b5b154c2f185550bca0e4c69fc1c905d534c62d585ad06962b8c2a985e30aaa17946988d3f05d60e4a698c5ad0b560d1c6984d3f95c616b42d585e30bca0d2c69881c9072534c62a9855505d2561471c8dc11cd9314e6e98e8b0a1a39c2628c5e30bbe179469a8d2d18a63294a388d3095cb178c2ef88652b4e38a410e8e9295c73144123827f050257346d6828104fe314412a85e30bbe07d46df88651d7a177c2f1827f050236b40fa8dbf10ca36f4628824715ca2b8c13c8a6d0bc216b42d58d3f1d661f6476082ab069637126dfc5530a8655b43fd4dbd9b5a09fc140956d1cd136b613f95c498a30a046288ae32ada3a7a69fcd3f0de234a2628cae32b2d2b9e1148dac95cb2b8c572959707562b965368ae695c729b413f8ae704fe2b8c1ac8a6d0bc216b42d585e51b7e09441278245069236f47108b5115ca0dac7148c510ec2126c70b4dbf84fe36fc2f28a6d164d36fe13f835914da154c2aa8dbf239637ac1764dbf86da2cf2661c36b06da2cea660cb6306ce2d3a571c5ad0b560d64107834915c52b9e2f18b7495cb17842f2836b18a21bc462b4ae386b2154c2aa827f2b965612570c2a9068d29b65368ae107825724ada8e5b1bae0e542f2859f0a8655fc290837f13d6178c2ef8a3d14462874a2489f294db5724ada8e5b2b02375cac183950bc216b42d585df0aaa17942a180a306960684abf80b5029e024c2788e6114da399c13395ab2aea081a570cdd715c257241ca957f2bca574a570c5ad0b562a0e0d881af069529b637495d72b9256d472d8dd72b0617842ef859f0a86130cade876714da06bc05186bb06fe096412f82071b7e193c8c5849b02e22b9caf395e50a42574c5708a8315c646e45724a6dab6a1ba4ade95c91bae560c2d685ab06965524536809f1b7e09c424d81bd050e5724ada9581072a17842a985e30bbe150c43087f90f0a2b9caf382db19863304af4c3552349579e2f085e516592b9e2f085e3173d29b66eb85ab0b5a0d2c14b828703625724ada95492ba617842f2802501b21ba42f085e30bca36fc138849b037a2a0c5738a6d05b71ee416d55bdab9256d4ac083952b79575e1ca95c92b6a55b4ac055b5ab920e54140956d2b6a091caeb55c9863257228a9c1a522a557962d68555052e0392af1d5bb068d57867298df3045e3a4aaefc991074957760b882bcabb73a4caecce53043a38a2aeac1af0432188401755ad843637a26ebc5e50bc60e546eb83932b5a0c1cae4c3952b9156b6aea95ad0502575e1ca85df0aaa17942a1957f0342053c0f995cdaada5732ad6d5d50aaa154c2f285e3072a375c1c981c905d6177c2a195812afe06840a795ad04e256acaba93fcabab17942f183951bae0e4c2aa855303920bac14981b12b06028c10c86212ba7560c1ca85df0aaa17942a1957f0342053c0239500aba33a0c71a82331bd139867208e77073a3982ae7c171057d57367498e29044637caabac2ab2ae9572e6f592c89baf0e542ef85e52b86375aab9cdc11c7146360f687669b8308dc10e8dc09d331584a234deb860a56126ebc3950aa6177c2aa85e50a86396c0d0957f0266) (q (ReplayFast.packedGroup 6 0x59662e0856b0bda25a44b089670f1e59543f056579646590c59d565585e2465c2e086d516462c2c40e880118a22d3c1ac9548aca7014405c4c0f981e064c5b7564b9002592a9b8c43526e210ca607cc0f16dd5946400856b0b8217b44b3964fa32e592ab17c5c109a258ba607c19b181d11568cb868b0b9215943c7850f08aa1f928a1c4d10792450c2f54c0f981e2cca764c7ad1d91303e6078baaac9b1c7442585b52c9312f426083f709f1524e9b694930db959160bc881102be140c2f185d30b761b1422780b9299a1c742a393b4ac8346d49794d678b761af46b351518bc620448a88348a7df1b5440f4d678e3a113a607d641176a0c0c2b585c90fa217b44b2896712d246d434592052c8a039c0879241181e045409c80792c9221749f78d66ac930c0c1bd827f27e307249f856438b9215ac2f684fb25fa1e3cb2156458b921f44b24964510ba4fb45ae9401176d591622883030ba658fc3c285c90ad617b44b391972c8a201cb25c6d5103958feb1f91eaac932e8c2e4856b0bda1f4427d92fd0f1e590cb22885d2c8f4fb45ae5645a4962d72b21c967232e25942ee85c902ae201c4aa845588aa2072b20cbb50b9215ac2f6896912c225948ad84511636589c5a4943522324dcc5d1878516ba174c087852702be20441bb81790692014cad3563f8aee4b629f5c1c904fe4faab1ec6fd0a4d58ee0d582b6ac7313445bf56378af656f2b1ad5a700a2011c10656338ae604f43f180790cea082ab18c1b927f958be20b8468ac5b3144416562b83720afab14c5c12981589e5db9471169152ee268836b297558969369207298157363c795ccac4709ec1d2525d822a4972ac3c36106ba3272826d587209a3132b10c35124c1587e92f881ea34315f427191a0ac3b17dc8564997932e1f8ab0dd1d510954ea69d4907cac2b456c8da9614a3bb0d946c5859b235146be08b813b23ba22a42cd91b5235d58661a79260ac2f1ec408a82f9135626b44da915b11e2465c21c928d05aa37bc2cd828701ce20743c282bca75317dc83950f9a1f23eac28690e8a47316349d449cb8f5a0d941d292391226166c4e5561586ca584e98d859b251958461af928b2ad9583e86b85f72185449e1ae81152b7e449c46750a3a15217dc851560da2b646d40c1859b2635582e1bf921aac131b4cb03c6d51a21518e2e7857528c558162b982f90fc5424684885f7212d553e0ab835d069e553ab01c9bf10395806348869b23e557fe386838d04e957f67e3948b202557ee3d887ad195d407680e903521160cbc858501dabf640b4193901cabf70cc41949086abf30f0c282855cabef1b4c39c55f5a2560832918c565246157ceaf990790ea641f2af9c75d0eae41d2af8ce390af64ba4ade55ef848e091417655ed852e579aaf5cf530a1a3c1aaf3c11f01c94e161fd9384abcb06c40d682eaabaf415482f850d1f3941361ae904caba70e1c9499249276924b626a84c9172d1f9627d85c512a5021e496841a810b021400080868fbf1f7c29687e4aba31c3c9d655cd8b8a159433f83c9246348c43f253c982ae4f22734c5651cd1572e1c687cb024a0c3c96455c9857e0adc3bd82a0ab8b033c89e4a5d94ba297c01755c386ba0d8459d55bd820a458aadac35f06a256aaad9c7ad06ca3bd2ad6c34f04f60e7aad5c7ad0b8a1e3c77a55a98b920f2492d55a7842602e2acbc7852b1f173cac749b3a3d6372c3c283c70fca26cc20d55918b9e1e143c78ba92b1f15d408791eaab0b56145b183631675563637884c90e7156161ad835f169d41361ad835f1875412e826904aa9431724a505495814e525298bc569262d4c1608d9304932721344c94ae586f22b9261ec3631879560e35d9538a917086ca454c11a906304297ec56125f949de2b99276a62715cc98943f5877a0fd2a0dc5e3283537163288dc4ab0320048d855078b9a541a5fec57317f93b3e1818ecea62b175498a524b8706492a9dfc57f277d25be2f1896eaaff176c4a355758ac216fc97b4dcb8aea372aab6c80b06be4c6aaaec29923e1538637894e1105d393e40083652389241e1998907120a3b2c4e78e4eaa9f22ec0c141d1852206e40db81d0aa930a14a8dc855076d54363e487c523e6472442347fd8a061ff2a6fc4cb07da128a25ad15b0bba201c8a081570a6a2552054c5bb015212d2201c06f0846100aa4cc2bf056e1dec3d354798782174ca31c10f0a41512621e9530a83714141e185850f7e15729bec35129414d76a6f8964a67715b42b38ae8a5bb487c56f86d316014a3ea3c89c6a4df1584a4c521f8daa1b4456d51cb82be0ddc9f2518b939e465c40e4e398ba638e28c0c3c1078a4a3a77bc5750b964782759c78f22093a7e1e08e389d17205c2dd4e698f1e3792733c3210b0a49ba52aca550cfe2922730d50d15e1396e1e083c30b0610d2727c1571c8f0dac71ec82d0a7b14f40c041b38366540c11e908c86770cec2dd4e0f8f96383a71cc57b2a3538a649c896a9c4b0f041e194629c3b174c2904e138b0a14141e187c31c1f04942ae4def85f2538a0e8c2e5039e07444479149068d37ae42693809bd34db436e86b7108537962e3935d0a2537862728ef69baf1ba433a87649b9f0aac1a14dcb8b9614826e2c51d07cd3706349937c904b15fc42787bf28364efa40fc81f0b1a20926dfc6d10e71) (ReplayFast.packedGroup 6 0x115460d4a4f8352303c5279439181e06a452780fb02164c04666830305220dc41a182e515f62bdca0b53018352303c08580fb021e293c2b980e70b924c045d89679198a0a441b883432ce20b92b3cc8012ceb1b547345671835e2ba4a0b532187f2075c3848672949f293c990944d19994c869908a4f81ce043c5278855289a3314915837d05060bc41db4a4f821e039c5ad8a4f28eb0dac5d84a4f8b9215cc527898d100e055c2ee8d6508aa22d4adf530185e20c0ca3a93651989293e6868d0125e63bcc92041a983522cc498081a9181e293c58c96712872046c6ba836d28060c54b335671a8720bdc08d87b108a22ec41b6920d1002274499488f30f0a1e3c16a8287057a2e84b37c5d32c7b4594b1e52db8c961e9a527ca4f18364b6c6855403916e500ab33c2f70f622584479911905aa1e1414382baa5b70d9c17b811b0f620a1418a9373116e258490288f325b658ca46dc70b11b5593e8199019045e3ef2527d64f17ce4b8c60e837d02ae21544038a4f14a217749b988b529ae1154606565d86fa42dab2ac3ff0981593e5ad965525c6593ab2ac85506fa0d9c1a990b6ac9f0d9c08d82f70ae617243d884510daa0d4cb3194ad137a1e143c788f11aca0b542e991650a4e0a1c37e82bca60306a49808b309a6334c43ee56418ba616ea980c1a926022c62a86d44d1839530e3d6925ca60306a46079301168e530c4c6944d1761530e228965916b54c069808ccca643342c08a92c51ae94c069808115258a0c0cb388d74a6031144b2c8d0a97db20043f0964f135929862e496629487029c13a43f581aa00ba0d4ca61181e06a45218b090ad60fd4a7c84d11651290e52193010ad6170452285eb12ca595cb20965497cb174c2934a43a60215ac2e09439148a17ac4b28a4322b64dcc5f64a4589a22c42521d301287225948ad937310aa29145218be506fa535a980d62907eb25a44b091190f0a15ac3d882f724ee19d4a8641a994c2303c0d483f51611236e4b794c30b6a112c34c93208cd30a5c01743f5966e15ac2e088db0f0a1e3c8b28b2e879b13ec334850f12a2037c1e680670cc603b444f83f4835306a49808b1eacaf456ca23965cacab15ac2e09439288e30a2980c1a926021e143c79165162d4c06b2a81a90ad61704b2b930122b646d4906965da6e62fbab2bc56b0b8217b43d8856b12d225843f082f12cb959560d4856b0b8250e42f6964192ca46d49068b20835315ac2e09629288e25a44b091190f0a45944b2915b26e606a43c78b6128722ef2a86c2852c8106a62b582f712d2481493693130f62046c4b288f10352456c9b985d710d20d645d4950d16b1590618a93d6aa1b2154a1b536ba6d60832a73c1c904dd2f965f2931717c152eea6695a6a5b359044de498b8b8259444c58be498f7215491e4a75aa1a50ea530cc0f2976539c63d8b2314ea2cdc22885d306064b643c287a50f3a59545304a7588a259645924a6188a259645309667191a29d453b9656aa370deca8d4a61989a2984531965786f6595aa73cc7b22ca1e142288b232cb25134a738b25166e59564059664a9cf1144b2c8c4d2cce3232a5dcc0f18f615ac228966f2caa5964a7396750f5a170458894bb161959d61bc84510ba60c0c96c879d0f4a2c844f289e12caf21543e591c91091539e22885d306064b643c296590ad658a44b28969236a2584b2b87ad29ce1f741ac86752cf1595e1bc84510ba60c0c96c879d0f4a5964b14896522b60a0c08a83b710aa28f451c8b6302ae05fc05d81c90e0609d2248c547092159562e0967528022cec3d6856b0b82595c2f58967126a25948da85d308a2057c0bc80b12cf64d7c29387ad0ad61704b2b85eb12d225844b387850fc259545a6536ba6d60252997d32f017159ee22887a525b2149c1d983b1078e193432384610eca165c9b15675969e21541be89ef13e6535ab37cc7b22ca59bca26967508a259642b585c10bda25948da94e706b21eb42b587850b8217b44b489610fba19d41819679850607249fe967785560b92b3ac5c10ad617b44b3919708a259645b18bbd2cc7201cb31567382b604a2b38c37b2a9159be63d91650f3a1e942bb9479021a174c2e0966f28022cec0af817916161eb42e0856b0bda25948da84512c5a0d644f782850e06569ca7ad4f5069159be2e0856b0bda25a44b08785169e597417887e10f522154b36c37d287513962728766acd7262c64a5669879232dab2bc4d1167d31ee63d9656accf201cb32c3531dbd598698d92f31016312aa73c7ad26364bccb16880b17d94f4e1b5931c98f74f4c2289659289a17042b585ed12ce465cb308c7b1886202cb318c788027539c009566386a65242b30c5c1175250045ac565986060dc4b2953d3a89a4f4ca2685c10ad617b44b391971672592c59b53d3acb2170422893d306f20c0cb29965f97da262c614565985064f4c2e0856b0bda25948da915b060659649f683b706b23144adf931b16c559662e0830308a20ebc5de940116c2594e0af829124860d0c15b81792c87028cb2953d38b8215ac2f68967232e1e3cb2186d52c962d8c40e815f06e24f4aa26c37b10aa5132b25c78f2c9559463c79650acaf59645a287a928fa2154b2f96571699597e1bb934aacb359645a2565d86fa5522b2dcc9b1872262c66b5659acb22d32ae8c4e52ba1))) (q (ReplayFast.packedGroup 6 0xd9c66753bd9a1a0db464b4005800a2eba980d11923174ef49b94005833e462cb1e8004a5a34c0432685bb102a1b72937c42725a100160cf800483531c843714005800a05c48c581a90d9e49bcb2891091f06435496cc3b5046a41ea937c31502e21b3c39080e708a21f4417182ad056a595c42e83af28d649bc8fa92d8acaf435c7c2823b1fd559460d4872108a21b8aa0ac15f10220d2296cd2d9282a201c7348cc4a82b4b6417b88071cd23032980c64d0d721b728c5c10f00094376022864107a2249c46381b483530e540bd81a8a14f151c2a482e89f5715242a382eb2bca50527adc779102d330e1fd808d086933066618cc0931720047d54005833e0012048c60f0c3e1e9a002c00513160e540bd84510b3a1b3c0488f5b0766429a7adc091072a05ec2ce86cf000a262c2288f5b214f1b8cb1e91089eb702441ca817b0b3a1b3c002898b08a21f4442e83af076a1b8c15f8f5b02be2044b2c8349214e43743c78c0d05ee331286ed07b21aa06dc60a82351f05429eb1e90a69eb70014b1e839502f61674367809108a2262c371924521a9024618a87d1000a11444c582e30f0a0e540bd859d0d9e1724048827f21520edca14918a81231f44002898b072a05ec2ce885d075e0ed40484f17ace61f2c4d8802f03aa0bb25ffc71d09e902463e8845105c63d6c0af924b102251ac15583490362453c14b94990c26081c106806d2c6a084c78b802f0cfe024427c8bff196a0bdc8254f5b8fa2114417186cf24de4c04b2896570fa2114417182ab0ca61e9c40687771096097438e82e509ea24b47ad92d921860c9c86e5657a9324de415b860f0c2208649fe8027054159460518c15043201443079498ac7b1e3c5d0550d808e3052682c65100a6268a171cd0525b500160cf800485c30b8c170855c800b262c1ca817b08a2167436780052a1a1b8c86b83b120fa580cb16c22f1fd5580e2e982b12c795436002839502f616744c584510dc65434aa4c27f28515436367924521ad4f363e58848a3170d648c5837b25b2201c40e89bd22b656fc9b98bd6a5b32f9c17b8c96a573201c46d93cca317462c2cd8157103a4b64686518ba31626f440e8807100234328c5d15b236a4a349798c1c9f57462c9794cc98a8616ea002c3b30fa2262c42e839502f6167422883af076a1b8c95c85d30a06114466484510ba658fc3ce86cf260206bca8681790b72056c0ae82190c421b0442585470ab61f2c29082a1056e06dc37e9167039602349c2820b01aa109c49690c3000a3eac09b8c7aaa1b174c281816d29354c069808fa120ce416c8098c7b06520bdc09b8c971dc257f40f09676a6032d6c98094b985564072a4dc5e322be028c2dd9417901e08629e4c1c904d94c061a9948d1fa54ae62e9850308a23324367926fa12649161a98b5a9a93192c32685269a0b184430f86dc9993057c40891512c8a0d2263dc35317cd262e1ca817b0e4206a60cf81a891b717749e4432b8aca15bc6a441a9981e06a42ce88db06562cda229c3fb086d0cae1958b090f62039c17b946f08a50cae195898b1002039c0878b2f1b7a39a422b92fc93172ce463d8b228657262c59288010ad617042eb80e70656114e0878b2e865749049378453128a0cac8da966093172ce4a268b2291b72f2446d8c7f05ee1ec4073946f021e31d246dcc7f186a039c4c58c7b1902200446d498b81ce311440388db821e59d463a459d981e06a42ce898b11b6039c52b8b1e948b131ca7c48db81ce295c46d943928e22c8246dc0e714ae15ac2e0810f162e36f492084c7148a25144f089e5162a0a14b2b885511b5295e08d962905ee481ca71498b8b3a06a4607898b1836303c0d4859d1316039c2b982f714ae50e45278d7494af167460781a91316039c17b811b29c622a48ad93731a15262e07385c91316295ca1c8c1d241a273c345810f192b520c9208c0c94af17745f38157100e043c60684552971262e08d87b101ce0bdca37898b021e538c902940328723592527c36d235d262e3d880e705ee51bc2b9810f293634022cec1a9181e293c2ce8c951615114e2b585c108a5167660781a9149e32542ce898b06060dc407d810b05220d0c1728a5914ae505a4c5c30313153276b0187e09317303c4c58371021e03ec085829106860b940d79651149a505a60ac0a30171262e63d8b208b3b32542ce944d0b82597a2cecc9501ce043ca26898b0ad617042ee8bef182a055c403845389f636f49208e6908a625242ce4c95992a332464e8b4c999332542b580e72c52259c34585c1248232740878b44993b58a42b580e712d2481493682f106e2491264ac56b01ce58a44b4920524da25948da915b0b8232546648d0506b23144adf931b06fa3272682c2f12a92596a664c1150ad6039cb148969240a04e403c926d05e225948da9301289a2ef264ac56b01ce58a44b4920524da0bc44b3868b12ca456c2e092411a0a3254087966a992b043c6648c9525725522682d6290ad6039c08a8969240a04e403c926d05e225948da8d0526031eb4b16835905064fc2682d62912ce1a2c2b585c101ce490408a8969240a04e403c926d05e225948ad810f289a341414295bf06b24fc2527c1a9181e293c5eb950d01ce4c045f3815f06e2043c1488c0d068e306c3ff9674a60317740ab836b10164c6c4e7810f181a) (q (ReplayFast.packedGroup 6 0x272a951c7ad23b926ce27183f70afa510c8d047ab8ae61f844d689b50d1610e428792a3027919f617c811525a909de33e827711ee2d8233ec27713665a2c33e87ab05f25884a0b86cf28760be408a8451127e570cb44543b89922d5aa0bc2f92c422d72974c27b0e794726262843d0a1e24e64a589390daa117a3d5c7ab0afa138c8e452d58f620d84950c8f3122e0e928e4c2f92c4217242b98b590f1e1c749d685b513ea2cec4368079254127d63e5838d10951eae33e82f92c421eaa49fc3050dc6428a3d5cb5916a657345ae467d8b9e59fc2fa867c8d971f2c1c6943a8cfb0be4b1085c9022a15cc5ac89f913ea2d4c5ab878f24560f2426295a907da10f407480eb0a1e48c43d787ab1296252433e8939127e117c05e80bf0d964b5289ac2f90ae61eb41b2965e93675a2ca3183c70782563c3ce87a50f0a15d417c96210b9204542b985cf136659fc4fb8b5d0d9e44d45ab843d0992117c49b893912c24a244e287e1167620743d4838d0ffe586a89ac9f7021a15d428182f9022a173c22687111676570c89a9289017622dc0c249b3ad16518c1e3958f0f0a0be4b1085c908a226cc5a9941716b926cea31958f25d2006c37e83c10f3a1e943c2810f0aea0be4b1085730b9e214c2fa91c916a626e45ab84c307da26cc33a94d705020d641c6876516761b24b0b9118ad170be4b108b6313ea21a2b43c853287509de5b9827712ee5a1c5a885cf2cfe04540ab85c916d62dbc27d878f08aa1b3c45a92b902fe10ec21e80bb22622da2b43d68716a117d6429870b09ce17d42fc56878ae629844e3894d0b922dac5b2878f2459505e2699377087f24dc4e1935884ef563ca3187a50f3a10fc17b8276a5571b3c40e427792ee2d4436a83c7078215d428185c9022a055c53089bd138e456c49d95bf02fe0d6405d8277021a173cb3f89ff167a2dbc2268b69087a132422f427787821144974801b002e2cf43e591d50392212ca0b827692ef0454955443f887e563a220c953116910fe3c28b510daa172408a857302ae201c5308c9d137a271c4e185330f5e1eac8ad843912c2236c0bf813d0fbe0efc21e843f088201e402f867513fa2da406191a1112e2d9433e8976a5572d449628b74889b1f2c2e785df25560fdc271812f136217e48a2844d0b7620d425c567f90a646f2b30c0bb226146be35387669df31eb45ba4d638f960e344244af584363f62234c801100e339a0c3c469183617240c3800508d22fdc1aa86d515ea2f5c64ac2f506c2046cb444af58522492c60e87ad06ca20044c591a915ea1e1417882ba981b1ec417a87e095f3190c3554af581ce043c6068c950f1e3be21cfc2f50236362a0c3c469000a2fdc5f3967f15ea306c1a78157100e29844de89c922b623c4481891b066a0ccc107828715f22f5c3d882f502360b64ad6839f030e06f460b827901761c341384af9871a2be4667c2f123e92be61c6834f2b5a0e7c60b82790e1a539a57bc0bb04d92bd62348be7000a2fdc60e956d139e465c5308c1a8fcb10f43f248f385f2258490288f324ee44646f788cf05aa0b643b980df2d392a661b28361199d2a1e8a98061119523de17c961888d35a2c17c81150ae600142ee87d115322a1cb4c8afb15f22bd457b8ccd0f625a1c192815f08d220441c395d328d60d242a387c50f920a1c10a862b05aa23d447888f708723b2c4d58def119e445c0c2927701ce16540aa805f2d1e14fcb4b8d6288d333343d882f9022a15cc6ba84692c265984a0291af135622a43b980df05b249dc467969d851e45b48a95687953215ccb4582f9150e5a1ab4cc5732d160be454c9699150f00143e8835906ba0d941b08c97199e2a1c5448ccd02be2044ae985c90692151c3d487c50f9208541aa86d5295a18ac3c78cc52d37043cb474a99ad160be400287d115325a6c925837f10c20c1484d569b95325a2c17c9686ad330454b444a99ad160d741b28a991a16492c6ba567d8b4a59f254cc2f9000a1f4454c924b10c25a061aa8305212d2a662e4835d06b20be408a87d12d022a6c54c83550f961b54b4687ff1046271c4e484391236233c1d3807904f209ec6838305039258041055499857e192ca4c5697881a0b32b4ac78f10415a262e483552d115a1e08a969524c20e846c58d0b122a163cb43569586aa586468551f9922a166c8fc568987425a246c5569382f60682b48c5b702f15a3e3d29162ad1b2114924884aad1700145b65689922a5a1e2cd86d523f15a1643c88d290d30be408a85730bba1eb41b28801105a584c4e889d5135622a476587e1119e04ec3c78868880310043395613a2b646d4b09568382ba16ea94ac43d127a25542989294ad035a0466f83651a195a061ae836b1a7959fe5fb835d17cd59f62dc8178ac7b26c4b1e567b85f25882002c19b00093a2e3128621078a3a2ab3bc6130c361aaa22ac5dd02ae201c22a49978ae62e0c5a6867f0da61ec417b8996aceb134c5c155f58852109cafa567187c60f8437e804d0c8e0832b35c3ff005d5986a02836d05a9597e3f089ab22b646d499b928caa27544c15c565b80a605e29d9c5d30a4e45946a493b2a6d74dac046820cacb3174c087963e800b067c00256578aea47fc9748dcaaca305bc2dd563d87f61ff2a03c6bb043111a660d8d75280e3332231c4630b1611a29ded3bd06d6) (ReplayFast.packedGroup 6 0x1e3c2b287d110be2c843d6898b139e274434589610a1e1f741e386751bc1113621f88ab04ee113458a959717da2c6c3678bfd1642043428189df13c6173c2ef845109fe2c340af8811128d13fe26486cf087a17242ee8157100e473495c89bd138e270c29485310a6613fc280893d252a24ec4b087dd094a1bbc376845f08ca19ec05e80bf2343256c01f887897fb1724acb84b497db17242e7967f17d9113621f810d0a0609dc4f289e10afa22ac3e884e313722ff442f844d192a2c2a5fec5cf0b9217d45f6cb212b1e1e1436a84b4954f1ec417a8aa694f71ec417a95a893170d9497944b586ca262a21fc277096a29ec5fe85c9162e2c441e4878f0cfe134c9d3843e94f712d445582770d9e17242288b1109a629ec9be840d161929ee588867f138a266497444b5896a09dc58d44b58b9209dc5f684b517fa2c5c5888b1507921e3c8e444b597da1724455827714f62c5421e84b522fa2c3225ac4b5137a565c8e64bed8b9222ac13b85cf0bea29ec5fe8b1716422c441e4878f06ca4bcc779850e94f71724455827708a22c841b292f3139e465cac7840d0f0a4734586493780f224da4cbd45f26e522ae13b8b0e881b057ca1d42778b9e10344cb8277102222ac17c815f064a114453d924b070e0d2410991a1127e2d345a2827b0f1e2fb28d0c81102be0d24087964494f7173cb3f82f9022a2ed49258a7b1691265e20688ab04ee468408a82f9249648c4b3a827b132d48c6390924b08a21b8c9188a7b167d48c636784d306aa583a8ffc67f24ed468613b840d022a1774925845102be50ec2b9917d17462ed45bf8b4925c221b28bec85321470e1ca1b509d8aea47fa777ce891c9a08dc75b493f84f619f249bc57d07ee138c218468f94ca05e2206c40d11560be413b81150d1e4b542e7857d0fa21c8442f85f909c6130c17c815f022a15cc2288b9f177a10f43678937175224fca3e8aa6926f2ef42e4815f0b9e177c228850328c60f1c968845f214624dc1829289169d1a3e20688ab0d1e09da5f6c3550daa253eb0f83a6919f0f0c8be47aba32e207a347c2f902be04542e7868f0f5a272c89a92a32c2a1e144d588a9126658144678def0cea01e407391a102f245940588355046e2e9c5ce85c50a1a10f4233468f8afa0be408a85dd177a2edc2e484ef2b221a3c5d4922b0f56039ca3e82f9022a1144b448359060a594a347d591176e15f417c815f0ae6173c2ef8503021a043cb4781790b9228e451e845106aa1b5499994ad22921ea4a3e868f264110364558277129e103253dc3612d1121a64799402881b057c08a85730bba1144a1d8869291e2ef4b0a89ab115258144678ba7169a2e0c27d9403081a24aa434c45102be50ec17c857310d244d45d48b8528fa56a24a7c8ab04ee0454148894f0f0a21a45de9615115237bc073926290d311440af943b0f1e564450b8868929f045489a8bbd08a2057ca1d82f90ae6173c2e48ba9170a0f2477792310a1e039c4a7817911024e7c18288cf213e10642fb909c92930d549f748ab97da09dc4a488ab0b9e59fc2be815f022a17749258a7b16dd3be649a919726b529ee2b98b73167a2dac2e487b105ee1e3c53d87aa97db09dc4a488ab0b9e0434228815f1022177c2818947821e4ccc0bc48ab929209dc4558bed05e20bdc94e8b750e4215f40af85cf0bba1f4442f8ef90bf2130c27185c50f5a2dcc4a38b690d9e200407393df27954a765f682f7129209dc086810f253a2cf25f6c8ab129209dc0af857326ca2dd43d687210afa173c3e8885f0bf229ee2618b6b154e2dca455c94904ee22ac17b82f114f615f40af81150ae6173c2ee84511df213ec2e28bed195a32a4657878f2cf213bc35380e702f20a0498383eb085e44ac68282be97db173c17882f714f63be45ba8b730522057c228967901ce05e45f682b694f715f40af85cf08a20434ac7810f2d1e51e43c2879d02f24a746568ca9195e29ec2e484ef0d4e569c14087030ece1b244c5835929e94a760af85cf265e05e2455c94904ee4d944555263860a0aea455cb6b0b8a13ec2be81150ae6177445595fb253a4f1c6a08cad09de500c4b0920524c624aa9e3c57d022a17743c788010f564ca42778ca8a53b15f46a18d4509de1e3c3d548ab8afa173c5b585c508a22dd445584ef16dd22ae3d684fb022a15cc2ee87ab0f0a4f1c07394e3115222ac44089510d1626dc1f58511253a1f8a9e3c29102be05e415e8bed80a22fb23d5c4fb0ae61eac3f083eb278d498e1f587e3027a19d49315365929209dc2b9958f0f0a4d94afd87e112c22dd4a018b3ca6cb057c2e7810f02f20434997c451193f0a445f6c37f265d2a9e2e286cf0f1e4d943f08c9d01ce26b40bc8935016248e24a4c2771292492c55382f716792a9e228827702be50ec4a4924b16d62d942b98b3d0f6256a45b9494796ea251c5b9494997da0bdc178827708a2057ca1d961b01ce25245548aa7193e0a4415b837f03a1252613b815f08a250ec5f682f105ee3be45ba8b73079217142b9878f0a1e25244e1964aac373be45b9967916e93be677c8ca497db2fb413b5617860a3be60e4960a97db11440af943b16e615cc2e48b6b0f1e3be468e87ad17d93be62b98ef92b5150ee087943aab9b0c14451543b8b9e50eaa21c3ed23f950ee0bc94178aea5334b2b52d584f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc05d95bf06b2066c9f596cb8f0a1e3c185827f0392518c17282750a9206c4350947914394fae2b593070b86259c8cb88072d9148ce2b5930712d224bc4b0819b16ba48cc05d96cb16ae44dc5a9867f24ee4fac59d56cb817615ac26796cb2d9e446459d56cf84fe0df44fb89fb0616072417282752daa1dec15596cf23a95b561be830b03920b944fb89fb0d415b2e2ea87850f1e2d6428f810f16a6493429352338ad64c1c4b4811524662d5c4b0871d2d8a2d4c33f92772d962cea919c56b260e25948ad817f0b3616644b4896112ce465c49e85c3099e266ca9884a70a722d4c91987850f1e147c5ac56d3903a1e14b66567381f659ca9f5c37b27d55b4613f81c906160b9413a82950d42475432996cf8c8a4ff2350c30b28c604bc0e4827f052a47540dc82bf27fa08143509324ad9b0c0cb2c56cb84fe0df4b6156c98da22072919d2330fb95b1e3c787dcad8b111426e93acad871f2c0e482752d8352541374337850e083c1a98336a8c30de4a3054fd9172456c4a0896529fa1292a5ec285297954b638e93cc889b54b422652138c56452490956bf8baa0f5446c81710911509622284e128491a662ab854d0a8e17542f1816d0b76111c23892250d3210bab5ec10f29d95a46b48848881cb0a7407256afad5e273ab5dc1bd0dd209c299ac88f266a00bab5ccca926e63382b5bccdd06ce3292b5ad22528bd5ace17b928928055ac60e48204ad5f241419a56ad981e348ab55c15f150555de9319577195d5aa601b863b03692f5e17a82f917ad5a9e03c820aa7131f2c9c44dc580ae3712b52d62900095a8e1a794f0ad4322cc1d1569f89ae17c2af6c9ab2bda26d2b4ec91111a95a661f6952312ca24f49ba53bba7722462942c7ad02ce1f8c2c693ba82cf1eb494240f981f2059ab4bc56b12262464af6d1b523be57b2b46c8c10369561e1b29586ad1706c40d78342ad13179c00256798c9a192c8f056758ae60bdc3d894a4acc30d9c8d54cfd8c2e1b7a674cce909ae132c67e4ce999d2133c6764ef98b8615ac0bd859d0d9e13542f58ef912cd597e1a98822a357170c8d5565b900e595e1a98820ac4b170cb12564599b64b1469352a5a54a0cd2b1ec30528c5587e034802ea8cb1594a3248ab8f1e22aa9acc5c926b156a62b795a890ff21fc10855eda90a4c6a0b3c1672bd9586e5d7947116994e3e9c78488a73f11e49cf47978f2e268434248e9871a56ac47487ff050e0ccaaffc1c92bfd58561a783a0ab7b171c3c791ccab5b0a3c8b681c281df0eb406f88ed22ee03bc076804325f956ae3e5838d2d1956761aa929cab231e743c154ad8ad64c1c4b8891b12ce465c4b289030b86055c1ae83512959037606e80df291d53d640892dea9e309ec1d154e389ae4acaa57c0e728e51eae3d58966a95b201c19a83a3292308844114f17800a2c4a4e6c38d1e2d016e1ef89cd00b50296052844e87b70f6c4e694cd00b753c402d48bb917606022fac5f50e16139c2d185a50972155c421548fa95e45024fad1d513e951de585946383921f2c1c682eca8bf47549da543b8ad64c1aa1bc3d51c714fbe2a585baa6430f5446c931526414f7e2e391cca7970e1ca3553c785f249828dfd1bf260d4ede0af85baa6cb0f7477b494f86aa1b4413d894ea6430434b1e91fa91eb1ec408d82d511ea477c7659320a6b7163c88b532f981a26ac4da915b23be4c8688b858f0bd94c1e2e185eca5d3170c2b59476a5bf1c344fa5269922e25843ef49b7a4d226da96ac27b1b7d22ae26988aaa5a30bd417c8bdca58f131c96f52b98e824ed294ec56b05ea51b20c3c70b070500160c3819d0009498e1b6959ca46b0f2491a48ab8b8a0f2433f88aaa46b15942e2850ea4635a3c91244ff89fe16ea662c3c91989327671c95f10ba60414b2d4c9586fe594a5fec37f03920a0413a47fd820648d221fd1132ba5108e08184231c710f362e9857b2be227340a743838f960e0c9da4005975e32545d0878f0aca13ec2e48187087e160c202800516da2ff409985dd08a2024cae58b470f620bd41b0811b0fc2496c4d589ad078e23c44a8868b05b20b541f58431086a1a9c27a84930799108e2f181250f960c1c3fe8423228d32560c3843f020a2ebc0028b6d193a32545a34a7b8c9a0f82455c56f115510fe5d78b7d0ade00145b68bfd030e10fc5d095cb14f62d1a21fcb7d0ade00145b6818708a2174c2bd81052b7a57c43c294cd139a0c3c5a387b105ea1f844d69197129610fa187c125061e053a8e4c7b1295942f61e490bc91d755b447595ac9bc30d943d691dd074214bc9db8916993b0494049830f228d2ff60028b6d175e2ec41b292f31002273c5f6d197154f17241aa9490929717248e6443fa9da2d6a0c3c005087e061a4a3c873112110fe13b843f163d24ee2be84e30bf124c63e5838d2d0d22ae287894b0d1624c44d692c68a53497c1d044ff90224544264c349096b1b14227444da29216ea21fc43f0b9222ac13b85cf13c6277c2268b170aca1e3c2948b1512762c6c36784c909fe12d45868b2102be492c5538b0a9277173cb3f8b2106ca0d54ad5452984ee10fc2268b170f1e15942be85c91156173c27185f90a5217d458d86cf12762c349258b0b0f620bd464e87e10b3626ac8ad911692771e3c27d85c902ae0d7422a92b9116a10ecb3081828a53) (q (ReplayFast.packedGroup 6 0xb9c5f44d318f1a0194b1385e70f1a01943e891a110ba2edc4c696468fab1e141558d3080b702dc02d47af8ad619fcb4f84d712d252bc959478d80ca066c3e885e70f1a1f5442e93ed0f5d32fe0218921079d1f563c6815f00ca066c1ca856b0bce1f5491991a10b864c1c4b2896712d246d48cb896124da174cb5e810f01624b649f091191df232fa96cc7d10bce21743c293b322ca13e496c90faa4671f543c680650ad61f442f385d523424c1c42e896912c249b4b5e810f11b24b6491993418f0a149c241847921f54b6626b9295967e51c45c250fba192206487d526d8ad64c1c4b4896112ce465c4b291b50b8649b49f09119169d49b63c7924d968a51c45d45233a23251f459f867f0fb946863ea80650bce295eb0d8bbc943711f423984b887eb0f1c9ac40cf819e0fd250bcb55258a2e4a44ac1150ad6039c09c807927e11e36032819b0f1a170c44a895b9642500458648958ad61e34983896500ca1f54376ccc10dd91f5603287d10bce2174a3047af96421e46a388b0a8f1b1e340cd8b1e8f1b01943c646ef8baa1bba3c6c1150d411bbe2db816d091d1bb68ad96132b7e2d8a350cb61258a2ef233dc5d501ce05c4a1985108cef54d41e7445597524b145ac43378b8615ac27d924125fa254402186330cba101c196c685079e0c2e490898085c70ed4a844065861620442f1819b072a15ac2f385dd065a170c983896512ce25a44b5915b232e25844cc82e313c6277c58d84551616046c3d88337162653fc36786a10fba3be440f881d0cee19ec2cd8593100a200c4ac817f12a2225404c8065018608d42508dbe8d43066c3c2878f0dda2c5a19bc7b10ad64c1c4b48961066e1f7433f86770cf62c443509341162d1a8622889df13c615ac9838967232e1a2c2e1924125fa010c1e789270da22074402880312b50cde3c2878f0a622c5a171c32d0616066c1ca85e702f6115435086ef03360c2c19684550d4215ac983896912c2259c8cb868b0b860ddca35815f10220d241ca85e7066e44645a086cf1df2207c05882e30f0f174cb5e42e38fa22d1492080e70f0e0aac171823504763f1c1da8fea8f0f0c5415f951d0e234b64884433783360c2c19684550d4215ac9838969240a25844b288f106ee51ac14387850f1e0cdc376c3152cb11a862b5930712d225842f1881106ee51ac14386a1223227cc2ea89670d16170c0af8a830fa20a5c14c83150dda0aac1568179016e02d401787110a061e942dd84472d691c468a7827f26d51bb6a35829913e6057c40883491506178c2988b452482039c15f81b9042a5ad2350c56b260e25a4902896112ca23c43c2878f0a620cde18a83368a6317540af85032d7a043c8c78526866f04545a287b105ee0cda22ad24b06150dee4d882ec865b0c2c1bb946b050e066c58f8bb5022a492c5a687b105ee0cb45c896a512ca25a44788961240a0c5419bc2d7037a09fcb19432d83362c7c17b87b10ad61e1c4b48961223249dc3c28675062a514a185c19b0ad60c2c5868b1b163e170c983880712ca259c8ad919726e62c2c1968b1308aa1b3cb698b16865b15ac58f930712ca456c9b98b0b0b86259c8cb830312d224bc40381571636595c2ea85c313c227942b585dd0f0a1e3c58b851f021e2c448f68527057619fc26b8545078e0f7414a841b0a7614c41f6817f12a62c5405d843b0e221302185c337176a1bb41858b610ad62d345c8937309aa4e0a185c337176a1bb408a819b0ad6179c2ee87cb06f62d845c881570b821354a7c896512ce25a48ad893d12c24a340bf80bb2c9a13d45ce86a1061609fc0e482e504ea1ba49ba92950a720cb43ee8675040e1e2615590c68d431e145c885c1060659643508ba68ddb2d84376856b0f0e502c5a646ed96c2066c2b586ed0f0d1a8627d8785146e28c451a8a3306f61f2c2b585dd0f12254c3ff884b06060dec0e486a105c91e2605f80bd0f121e4427d9205022a177424f844312561ebc3ea895b24da03a407588788f0f443c2f8969f174e130c2678b83173a1114b5f46ed946e28cc1bd8157022a25948ad817f01765b4219bc19b072a179c0bd83370dda1bbe2ce8b8c8ddb0cdc2b5930712ce465c4b2915b12d2170c0cd8a57100e4dcc3768b4108aa1b3c5a2881d0ba6043c3c2963f22ca0bc4a718b3e8ddb15ac983896522b604540ab817f017656fc1ac85c312ce465c40389350bce1f2cb6487850f1e1e1c3c696cd1712285c50d84d50dda59345ca46ed8d9e201c0ab85dd017a02fc21e929511b6119422f86ef0dda14048d04a578ad64c1c4b4896116aa48cc59d92cb223249dc52b8b590f0a19fc073916516a548ce5aa92330f0a1e3cb668b58a4670dec3e586cf09aa15ac983896b1332259c8cb85c3072a179c77c881d103e1ffc42586e9046a1ce219bc56b260e259c8cb896522b6170c08a819b2466055c9b995bf02fe0d6405d833716925b2cb2d43378ad64c1c4b2915b022a48cc0ab817f017656fc1ac85c312ce465c9b9880712d224bc4b08903249a111489b8337167e1c74b64867f09ae13043c78545168a043c9d5433786061f2c22288070e3a212426083b524a20cdc139524d8b8615ac9838967232e48cc4b2915b26e6201c2ea8969125e4fac5a184cf2d921e143c78b450a3e043c293924d167d4fae2b5930712ca456c08a923302ae) (ReplayFast.packedGroup 6 0x132c5ce52558ad61eb41b29219249f50dc5c151a1a3422d92926c67f0e6d49068f1802ea467123c245844509ed478e044830ea343135c5b7511b9a6a4f4c66e4d43853a579a34cc0650ad61a649838b728d331a640328b72939b0754b054699a10a03bc0328d430baa25948da93d3139a1a641838125020659cc55785e30f9657945018b6b0a0615ec71c89c1829e0f7c4e093e2955f25948da93d316e927364038307020602d405b83531dbe1e143c7963715622abc4e68d349a8703bc0328d2fac2e2d4268dc7850f1e58dc66e48b7836258ea3cbc967232e197234cc8070b86259c8cb896509f61e3c97e88db103a0f1c8f1465d8b862aea2c4c445097903be34c80ef02a7054c21fc2f50ad6046c1b089912c45054e2b5932f05ea0d8447a8773023656743d885dd02a617b488785f10b1e162488b88b712c224ac3f1840b0c6219743cb415385ea0d843d8811b12ca25a48ad88f112c24dcc88b818505b21f8c0a980630cbe56b2077c69901de01948428d2f1a3610fc68ed10f16d510fe6978d1b0f62046c2b585dd12ca25a48ad896126e610fc66e84fb12a22dcc203c3eb0ad61e3c97e87dd078e101c33a8cd90b06446a21fc56b12d225844b28d1b28e21ec408d87d10bce177468e8b651a8613ec4a883eb234210fc6a251a18b0615ac3c792fd0fba0f1c33a911a9a8710fc69a4d1d92d225842b5867f0fba2dac3c78b729a37040ca38856b11b23474983969f1a353476b1b8785020623643d885d512ca25a48ad896126e61f7433f8cd91a3a057ca7688110bc61132697d4710f62046c228856b0bba350c8d08d2f066e35028d0c5e3020617546a0930712ca456cb5c815f29da2044226508580ca179cb494def822a37ba77cc2f917a134ce4038d318b864c1c695ced91045335e2df850e99a3142428382a097d311149f784c08d3303bc032817b0bce068434c8be919532d34a568b3a97d315ac6568ca9191e170c9838bd992ce465c55dc8070da2597a3d5ca8328bd1a6634c87852c6e1e245a6469982061754a768b3d0d321f442f3886705be057c2b587ab1022113455d8ebf0b76111423690fd1692133c5a14abb967a1f442f3886701224c2c5a48b4d142f0d5436890d68f57335c668930706aa1b443d546998ad61eb41b29219169903be03280ef0f622d343d88699295a2cec3d887ad0f521f442f395d3169d1a663d88b3c81df0194077869916e62d3494e895b869e2d8234cc0ef02f6179c03281a1020617542b594ed05be1a645a682f506c24cbc47a8785050e0c6415d469982be05ec2f38065034217542b587d10bba32b455d8abd023651c46a28811089a34cc27d910f12ca25441f594252ba634ac2a683ed0b76346c2368698889b1754281918f1c7103be0bd85e700ca0684077844d0f2352b4ace8b3a889b15ac983896522b611349b98b50889b323c403844d0dda3292226c8072c6e1e14b3240ef82f6179c03281a1020611342ea832502be53b416f879112b603ba3c4c78f168903beace856b260e25a44b089670d16170c2288a1702322d1492092fd0f1e1e2407780430fba11b40768633114223140da83551dbe1ffc2dd8e551d120aac6f34abf8126451a3c4c56b260e25a44b089670d16170c92092fd0f1e03bc02187dd01da18cc45288a1125223141e781b5081e0d5484287891f9d285e39084510bba0cdc5a2495b82be17542818e392c6e11c43c285bb11471ffc3eac3551dbd1e46032817b0bce068439084510bba2cf408d9471066e2dac0af810305be1754a76856b260e25a44b087d10bce140c2bd8e392c6e3a7cb47847908e2120c3c285bb0fba204440a867510c22afc90987090ec5167603c814e889b01942f383dd82f60b9e09981a080cb0194173882703360f7458f85c312b50f760cd82e700ca585c3c8406585ce066c03283dd022a209c2f3839502f61c842ce8a170bce0e540bd87210b3a113408a87ad0bba2e4419b8b8906e20c0c0879652889b51c45a043dd85ce179c0cd839502f60194390859d07ba1f5422648958d4e10ba226c15f0baa0454a3887ad104e1c842b585e70bba586c4f789f3260e200490c833712ca0d64926915b127a46d4226882b05062d0c374810f2d7a236405a80b7252a132c1f6899b062a02ec13a8273039a072c10a866924a91f560cd806505ce585c1ee46a18426495a1eec115258a51c459d85e7072a05ec390859d07b91156222944487bb045496287ad104e1c842b585dd0d424c1c90c896906b225849028283066e11544fb89fb0ad60c0c44a81c905ca1f548f694110a8e228a173c2e703360f74590444d8a06178422284e10e0e113219bc56b260e25a44b089670d1625943c783368f1b178492746ed8f1e59921eec19b07ba019219bc3370fb90f762b58b1f260e25948ad944d16164dcca1c8b0c85cf179c0cd839502f60194390859d05ce2e4c141856b177a4c1c4b4896112ca175451e8a39022a1e345a786ed05ee50d488c92772c4a49343c2867501ce5af494485270a8611e424183dd0a621d9c40987028f1b0a0c1bc8303076e1e34b0b8b628f1b15ac5de930712ca456c51e8a39022a055c0bf80bb03920b9413a82950e8e58c438142e780ca21541be82832a150196698878d03360194611947117b21eb42b587d10606308c2f3885d1842170c90c940106b2))) (q (ReplayFast.packedGroup 6 0x2d144f989f113da2d244b49205125e259c8cb868b06e65a2c2b6831702be175413f86d1103a1e143c5879308862d0c2f084450c162cfc33d871500f204f409c841f05fa039c286867911f22404a768ca9057e107443e897d016e06e40f083ef0dd606fc1f38ffe8cf75a2c349869f0cf51c56b45820b041a07340dc867ba2924f6c909460b888a057c2ea96c509ba19ea221c80112ce465c2e186d1103a1e14411896b133225948da83250bce124c37889d3105636fc39b843b08861ea43db821d0cea182c3fc887711fa15042a1858105160bf42dd84f721060d04810469d8dd21c6c38a882b2426474c3d4869d0ff119ee33d8ca899cf039c05894ec9953178438d87152426474cb154ca5ad16057c2ea85810d52082c21b820d086a07340dc83c108f2452457094ec99431a4c34f914906920d1c10a8c9f8532370255fd61702f6179c0d080ef157d32565ce8b9f168646e45ca4bff822a061255fc28306e6295c47acb1d17722eec47a8b4a955f15b49834a5790b250b247ac5c30ada511a474c5e1088a13849f792e6880f024c20347918ad657b23c4c319157d1bb626a9238887f014421044078b0652d40a740ef80ca03bc2f3817b2af90fd69bc820c879b151ca3c9230866f0bc417440ef82f6179c03281a101de0cdc1e6835d02ae0c942b587d10bce0fd420385c10bda25948ad890326e623a46544407a95a2e421fac3cd295a2e442e0940117790f362b58cff12ca456c4b383f516e64dcc8cb85c32cc6201c65083cd0dda347a1fac56b155e33fa19bc17b0bce01940d080ef066e0fd452b8407087e11a69258b60887f11a4688843f193511a61c3946b050e23d2203c3f514ae1f442f388672b3a101c37186d508470d5486b4407ab962d021fac7d10bce219c2b58cff2d5a259c8cb83f516e6170c5b384070d9e108cad58d1b0ffe2072203c56b19fe25a44b08967232e24d44b2915b0bce5ab43e888670bba170c5b384d50d9e108c68d8c8f103a4d6408d87b10b36164c1e392c112a238e420396b68847179c40883870dc6211c5ff92b487eb15ac67f8967232e0fd464a8ce51a36336c23485c325550fd62b58cff12d225844b39197126a25948da9085238613542118ca52c6e38e43c283f4884717042b5878f27c22dd219bc17b0bce01940d080ef066e295c3c4924b16c24b7c3ff856b260e259c8cb8aa70f210f36183812508460f323c8d24b16a91e2652b87890f222d823c4c7d10bce574c1c3854728d6350c143878911eb2d342b582f506c223d23c4c56b260e56744b3919716821b541aa8789103d295e52b8c9516c215ac9838965236a262c5b14a578bce295c2b593072b3a25948da898b169d0cde0328ce7066e492c5a8433799ce0194077817b0bce068464f8b5100ca03bc0bd85e703421f44ae98b730f521c8419b8b6b262e444c5b243378bba328468f811b066d339e03280ef02f6179c0d08c9f0ad633fc4b3919712ca46d469a8ce52236339c66d85c32c9534d603280ef02f6179c0d08c9f0ad633fc4b39197192a42148e18ca50b82592c5ba4c95860e3252652cca528e234d28e1cd4528e232b2842cd2728e232826afc6d508c9327e2bd8c9f16a2350e2e9815f102253b41c394bb0691327e2b58c9f19ff4c1c2f685c11a49327e5a8857b0ba653b4a668c9f0ba615eca7694cd12d2258416f96370f3a1e143d28e9f0a0615acafd87e105e222dc3819333102a15ac4b489612bf61f7433a87d10bce218437288a385021d92380c4cf17291a66282944088ab08a480c40ef88aa1a6407780650fa2179c451815706ba52b48428701174e443c4b2890311d1228e22a80ef24961a6403287d10bce42143808b6116b21e3c45195aa9383170c41148e9869e23a2380c1250f960c1caf281032ce6178c2ea85030af638e474f89c08287050c105445588aa03bc34c90850e021f442ce8bbd295a2d8a2cec307020616743fe8291287d1c1ea1e82b68e0315ac3d68365243214ec1b28965236a4c6cab687ff16c216760af8291238514ee8878ba688ab03bc842869908aa58dc3c294370ad614ec2ce8701260e5a7c6bd4701a86e58dc3c28e39078e14ec4b487011af652b41ef8d128e03135c9bb43df860e59cc71c83df078204142bd85d52d7a0a4405a953b035649022ced4372c6e1e145c2853b8ad61eb41b292190a762e0cb4f8bb48a7715ac3d68365243225944b491b512c255b43ee853b0cfe2ed229dd61719e11156842869901de15ac22a853b260e2ef229dc699210a0414a1b96371c720f040778455170a19442ea853b0e02167467f844509c21c1c24686d9060e1e7445b862a8b3b38e41e381050b391c0629d8969125e1a6484294372c6e38e41e080ef08aa2e141ef856b02da02d423c8d4319fe178422696730f3a205c311966b0e0133fe67f94ad1abd14ee2ea853b2d7916764b4892f0af615ac2ce453ba10a03bc05a837f0a75350e71c83c7020a15ec2cec12509960fb420e83070b3914ee082815f1a8638e41ef83c10af65a2c92044559c720f1c1e096370ca21e14082857b024a15ac3d683652432495429d85ed0be2163c2c684c3099620b45198b9d13aa11143838ecb030602ec22a879d265914ee2b587ad243225944b4915b236a58344b0892f263620c405d87e10b361ba4178818108aa053c29d8079083a) (q (ReplayFast.packedGroup 6 0x4c5407380fd119e527c09c4e47a21e16fc5ec4d1d8f2e17c247ac3eb0a724d8c260473b8506295a34ec30d27a114ee0ab91b522b6202c723444d9eb6205c3c082ba883f0d94378853c87bf046c34e42e3ab8e0d1a045c2e30336057c2ea80ef01160f7c22687bf083e2dcc39d871d10221e342818ba70b7e4e2429d811b16991cee5da827b0f7e16142ea815f0bc6204434c8b9d099e446c47a873b1323492c5a648f5a21e548c9278ba68e770d8437484cf14661efc4b8896b123626641d2873b0e321c4c17886751d391c062f7910f0e01107e20f924b0115107e47a808b01de0b8c0cd83df089a1efc47487bf10220e1c425841f0dd2170c4c885ef221e133c2918b94932325c44b5891b133226441b08c949323444c5a1441f90221efc1c3884b0dd2170c2ea815f0bc61a645cc8b4906aa26441b0811b12ca25c48ad893d123606041d083a30b320bc413c94df16fe024c20f4991a21e549c5d1943716fd23d6045924b05c6066c1ef8b6f0b86022c077844d0f7e17540af85e310221a6459e811b11ea2da438e853b9022178c9da83590a7523d64ff85c30f7e161440884cf0bde25ac4cc838710961b4437487190e261cdc33a83231d3914ee3c6854b17d24b9c05d84c30a7523a638e911a8b3b040ca76453baa8e17ba226cbb90bce219c91e8bb316962dc408d8361089a16745d243df811603bc1ef929917710f7e045929907be022c40882e3033603bc96f85d502be204429d85e70bba2d2c5cd811b06c211345d284fb0ac2443c4b2915b030a0e1c38695d30f520d544a884a1216514ee38588e8889b20442f1815f0baa041422694ec87bf022c94c80ef05c6066c5b8408b85c6066c077808b07be2ef417180ef0336022c29d83df24120b8c0cd8b750a462d3c5db8ba902360d842cec5611322325229dcbbb07bf16741ef88f52412148c29d48f58bce218c904858511ea0d942918fff1002170c5a28ba3172a1ee49829521017644dc5bd48f58a462cf48dc8b6a87bf2ee41ef8b7111ea495c8878ba491eb58dc3c295e88b3b167468e920916e62ed447a8b4c9a3b482440085c30a463474727859913a62d248dc8ba29a3b148c68e459d97720f7c92a408b811603bc5dc82e301164824920408b85c6022c09283df0f860c4c90a43df87be1672045c2e301de022c5dd81032461022e171819b01de022a7ffc56106aa3ffa92bc96526622d2a045c5d524aa16142918d1d01f2040c18e88b7011653b268ecd1d12ca4cc459e52558b862d2c8dc94470ad22e94a1b8b80a483148c29d8bbca473060c0c2859b0a6d14ee91c89650a7548e69988b4c89171d743a8848aa463175407c831d116e53b405a80b7147a48e2045c0b5016e49043dc923109d61a8c71288cf005e022c21b524193e648e69d1802ea4630d9490c85690ac22dea8e1c5d502f211e4290499b92ca53f449e899aa2370e1c9da5113899e4b52842cd8b0742420e2cd945b1229408635287fa8a7b456c8da882f1062166c29e4fffa34a1e141b292191e221ea494183a09e230d944898919132246d48ef94850a6d3b4e17887f89b7f08e47884d698f821fea6a1c9650bdd34d66e0820c9a3f481c09c4d1b902620546e091490f821fe267fc3c50782123a654c801104532966be869f19a532863c288e6992b0d54a7848f58f720d9437884cf106227548ef8ecb26b617ba171c8f505c52a0e8ef9306920315b4179946c91eb05ec375c5e7072a06821f7c8a9240a456c4b486ea879b0d242dd82490496152c2604377888a5952171c3ef02f6179c0d08ee501de2c742b6811502f6179c0d0837728d60a5c0af881106922a0c2ea85e30d32085410982e3079a110c4b4920511ea05e4073810b05520a9409c802f00f24fda47ac17b0bce06841bb815f10220d24171946b05320a5c54185d50bc61a640b880b7120223d40174abf8b8616fc6b448f582f6179c0d0837728d63b9447a83152c5524064088a83244a1eaa47ac2a70556453c9b543cd82be20441bb8349042a51ac14c8a830baa178c34c810f079a14c43d287aa8e2b477c76586eba982163c946469f8ada04541b687b9288e31442c791248d3b1ee4892467ba376160495446798af247b2334c56d2c49182e9d289d487df585c07788f50a460fbc5908b1f162e46e458543ef81de23d4291856d07de110e983853a87df05ec2f381a106e65a2c2b680ef11ea148c18b8abf12ce25a4345919707de2ef45d48a3d176e170c22184d7099e2e143058c9488872ef42e18a3d01de23d42918ba9169e48140bd85e703420dccb45856d022a0c5c0af85d504fe19a42218c950bc21114305871500f204e407394ed195202dc04a806d01aa09d2221c4930b862edc51e8523175248140bd85e703420dccb45856d022a0c5c0af85d504fe1b442218079027a04e407394ed016a02dc33c8b85011a00bc14b834705761ffc769467989f6170c497856d022a17741f6841d125614341648c511039110e0af86690a46107c27b84428cd35a2c6504443ad16057c105820d039607340dc81b722920f9c1a393150cd1107eb45815f0baa16043548ca50aae15441fc87f90e2a111c8e943ef92ca46d48ad83732d160c5c0af85d524462d245a689f310020fbc26b84cf167e2d0c2c096c50bc2111434e43ef92ca456c8da9223022a03bc40085c30a46) (ReplayFast.packedGroup 6 0x2d143d4911924ee4c4c1aa87850cea01e41d3827928d60d249eb82a329ed0b4e06e8ba12b16066638692a681bb2e9c0ca8b2f0cfa055c06e8b450332362488b40dd81ba2ea416995cb162d0b4e06e8ba90cfa0d440ca8b2f143a2864b3d9261174a0bc473340dd8cfa0d440ca8b2f06ba14ec48983a105e20e8c13c88a905a655145d2880702ae067458b8115224a14b40e480dd027201e410586a52d462e8a06ec195165e19f41ae880705a60b04aa28ba5033a2c5cadf835102ae22d44828335041e14ec48983a304f24ce437483a1039209c41788907050e1f0c1758115224a1ecc3db8a1d1432037414688ed10ee45dc46880f322f200c401d89b1013e5a8c79388571745551633e8195165e59ec0ce8b16a9fb139c981467d974e19f45d48195165e50fc5a2920d13ae246c1b2819d162e0bcc1aa83a0a87f585c5ac467d96b245f45d19293174a0654597819d04f62c5c33e924b16894a4e3df884f252550f64009520a7634c24315537f89be1622953c84d295e0e3442687bf174e4b141698b58931326244068dea85a70d445a289a9033a2c5c1799261032a2cba0ccc9a9168a48fca1e82f105ea2c5c5d282d317524b8c0cc8b2e85a7287450c87bf277e213c3cd82d31b82203c389938093532d141ad83511742170ca0e8b17254e26a491f83a305ea2e940808b7b0ad217b44b291b5250206045d441018b0a170c50e8a190d52024c13d8ba313262ea49bf810113aa1e148ef8ef1276217ba4d4c5c3143a2864489891922b646d48ef937325024c1ca1d8b2f1752157c5d289a90e022e8aa0ec5c30ada4eeca1e52a797422d14178923f1232477c983943b0ada2e9418e8b169ccf0e3441247018bde1c04261943e932f0c840c08b6a8643161450e8a19064250745a24321832e2cbc7728b591cce0c8450e8a19174e265c5d0837d1049265e2e188070f0a0d4c4cb88209213201c484882097130c8c7784181863a06045a2812528c506060c88b2f174e287450c8993174606745d0836103022d6439ed373100e0d448ad91e683030c742c28191165e2e9c50e8a1913262e8c0ce8ba10f7e09ec0c0808b171106061b0811b0b861354367928912ca259c4b5915b232e26640c0873d0b3619d49534b95974e2e545a283632b0d2e565d38b9516b20d7ca7e4b9597422e9c2e18395172a5514aa34b9586ca2cbc929952f01762e5438086f1099e129c4b25545aa8a55f2ac5c0ef1749561e5a2937f13ae246c64a557d872a2e845d385c329fa2d64aa38191165e3c4464a5547974e20045d08b170ada110c4b291b5105e1bc45ca952f034153f65d085c3100250041a88b2f29fa479a99bc56b25f655b2788c9131e2222cc8da852d266d55161b294f0a9fb46d4a7e882ea8670e2ca19553b83262cbaa99c11705ee04eaa90c2f3234d547e3d682f92351542686b8fd92a07089c81954fd8de20e2ca198b94a4ff49fc29d8964a9e3064459754e3825a58f2a0cd4191095537e17c923aa9a71b2c5a254cd86ca14f494351118a9e150488854bb8db618aaa5ac7a10c861fd29f4c3bb27d152ce1b98218a95f1efc4244d499a92149c8f584830aee4d7aa56c64707cd527e22b8411079d0f8621383e089b31c9424d84d8934b1dcc06f89a4a8e3562c0da546d898213ca846d503211a09041158f0ca8bf1dcc146545b8c7e01040da54538c6a06d29e9c2c527a5511609684a9288316e40c7543f87221c7406b94d2a87b0bcc91f4d6b85e635aaa1cc11b030950de3878768a86704b406b942582b2063a841c58f210503b606f80eca8273bb420b90bea8230fe421a540b8056007405c53f18b0215fc27c53ef889613029f5c73508322dfa883c72b0e62441a9f1c81110b94f86aa28084a6970e240b2934b225e156ca5953d392fa22c4ab7860305194f463198417010a54cc1e745e98ad619fc2f48d8d0fb94f162e48822a75741e43ec9080a74f017c9d2c03301014e26317865f08321cbc34253858c66454c9c1c3cf26fb248446652df8c825a326dfd2df1b7d4dde40885e309fd290e5218218a2530594408912923dd0f6e2bb83daa6eb0dc40e853678d8608629b1c5e502b21a629add359236e55b219bc96512e2240c48d833307420a1c19b53598ad617c2253c93d236a129a99cc365100220bc1a2928ca65f1e3c89a532d8ae60be43f052e78afe173c2fc52e18d761adc1a452dfa5be4b8411782311edd4b8696f8f4f0476547a96fc23d047e08cc7a24dbfa5be36fc78782412a3d36fe11b8dbea5bf3f1c78c82351fa526763dc82d88a5726544ce893d23be17bc2f8858b0a56128a254c7cb1095129e25484a70a724ce296cc965236a55b44b487ad022e0d8c47952c59022210a95ac417079d4ace1b192372b0148fe1ad923ea5571efc4269394a38f4dcc8e3943a8e0f1c1c15d52a9a44e56020c1c15706ba060a91cc36524714a7689b96c504d209ac176529590a21efca0f49f5a3e627d293fc157101649fc2f85239a36a456c91c52898b8617ba941c08d27094136ac3904c9ac315846b04cd78ac2335a14fc7c7053d0cae2b5832aa4f322dca08526d85ee4a220e8c1ab03a1495e1bc9412a4ab045c9704e4f8b86393a436c56510d9493e0fc9278a48315bc9d352318bb64f1290ac5c926f942ce3df88512cd93ffe9b388489d3b0f5408688d90aee)))) (q (q (ReplayFast.packedGroup 6 0x177c2bf95f8a4e71f0c37dc5e5025a57e237cc56924e5180637c86010df55b3612f83b6ad8f158c33f96c6ad9713ac3b556c1a60e14b497856118d4a1d920b3c67f02cd21a63d88361023621a2479c8f3122d21a69718868a5430bdc08b87b106c6584495043d9886e10cc1ec88cea66b5aac99a56bf8b7611b499956bd8f860c44b4956b98f861a9418887fa9bdf039c6f752d3822e1ec493b92d3262517d642985f4ad6f042429256b3822a5acab5ac1090cf15ab62979140a80b046ca02899cad4b2134365526586c64cc41799264ad2715fc42b9020a50f14ec94351638af2458a4abc95729415a3e1a8923aa39315943c791c8ad1b48dc4175687a332454aa34c57f237a13bc35191bb0b9651a2b36c38f279959ae0d681ab040d2e56011802901b22e52043c563079213141f68086a7eb1f0434687faa23b1f043de93f48d7f156c88e80930d7e451a9fac76d27ea1daa8d6d1ad04e50d3610a834caccb07d415c52b580724ad2b31c025005a04c4afc565f80f2449ab2dc0e71ad5481e9038d6aacb3190c39f86deaa33018c8ae80c11132234a340c633081e1ca41e7830b0d0149be35a951892ab11e49374495892a2552b2bc64726bd595609b80350105587632d86852c3a25fab25c65f0d0a54fc8ae518f80a6463c999564780be00e431c841100fe527ab1fc95d0ded58ee1629178ac631d8443355418cbe105c01c8639270a454c36995409d9b010c76653d381be4f4a4cfc97d133d550e32f80632a854496214912501294ee632f806327710fa63aa83e8a5bf4b7c4c0562b8cbe4ee2b13c6872952020ab12c7550dc558764be9152ac371d6c371561383e21fd2b06c10f2cdd57fe30f86e4abf7143422149a58a1a010c4d248f38f6223caaf8d61d216d57b62b2878f247e4534606526d822e49b2af4c3650a794496af883e28a6b14d429991248a6f273c45a880b0a6e4502af2c5810f860c449ee54f380b253caae3c1270ab94a9e1b292a6ab5b0d9429d8351250d56760ab8351117546fe1a891bf0745562e17a923ea55b15943c787ad2559561e7168e2b058a37da97cc78f25f155f617c90969fff1efc9a640ff822203fa095c12b1ffd19e63d18678aa8f1aa4a4a40ff81fe4e2a047c08f029d55163c28cd6aa77078c13849cb822a0be44e554f9821e458aa78d6c504d644daa69c157235552562c08436a91706c40d682e4a56b18cc95a543f82ca20441c48348a773070ca9f8682a62303bc002498993121d8a964c39101ae212c2da85b9098215640c7522f8b8e1e3c91752a790020d5491b931aa38f0724aff870d2d8146ce8af86bb2336086288ac20d041606dc0e59334a19b0c6c38b50c585ea469a834c3592d0d3efe1b0835d19313ede0d881af0699383e039826e9baf2c9c6c4c00516cd359e10c861f054133f63d382bc97534194834872320cd01fe494888b00fd2e9e2f18e0e974b08b47da4ba38c1a33f25d0c09126152e560d681af04e12dee2f188351acd113e35e84ad089d2dae1c091b296b32d6488a90c10e46430a5acd0c5219a1cbc8694b45968a5234a459008968b3efc7e982211f6d2c5e86d87d921a11d263a4898888270bfc209945e943b1cac1ce86830602261647e898487a300d431884170a1a0f44185868694331eb42f449a98ada4862380c37327a90fd60478107036e0fd2221c0dd16d654ec1b88ba501ba2dac077870086e30c8406e8b6b143a286418b844306e20a4490d834303ae08548e9944e88872d144d48443162d2cbe26a85ee935303740cd8b6a8887110c5d080dd16d60c847728ba903261a7c59749979506271a380c19f17410c861908ba1088703740cf8b6a86430c845d180dd16d62e9c2e1819b162e53045ec8b588643110c5d48b5906422c5c5d380dd16d654ec06e8b6b10aa055c8d5836729a50c8606e8b6b032e2cbc2218ba901ba2dac1908ba5174e2d6442a91c729a519f62b484d114c23b64a7c4443974e170c06e8b6b16b25004a9d42e79016055c1b5890685a715ac9884181a7760e8a080c52d277103765d3835505ce2c5c1698b2f03022ea45d380dd1742170ca008b59234a04043c287fd16890b9e16980dd072a0b9a169c2d305e22e9c0c08ba901ba2e842e18191162e15b42f68965236a56045a28971123625a44b08967232e20041aa8823074e1b2413c830901ba06045d48b9517462e9c4008395174a21843d696051bae20aa169cba703022ea406e8ba10b86064458b856d0bda25948da9581168a0b4c5d2956d287d0b4e0c88b17174e06045d480dd1742170c2b685ed12ca46d4ac08b4503330e2c09687c3259104065d381811752200406e8ba10f7256048d382f506c648644eb82f1174a15a448d8b7b02020e8a0c0c19917462e9c0c082d316b10cde4b2915b02ae0d748a08113066d0b4e06e8ba10b8619744e389c923be246c38096a306ba2cba0c0c199174603745d08ba703022c5c2b6844312e2246c1aa827b074e0bccb0b8b448303204406e839503022d144cb95aa83032e9ca7880dd174256740c08ba4833306641698b2f02b22e9406e8ba1174e0644a1d8b1712e20be448d867d16b226a41a8812d0f960e3c1d3818f04f21c34a4a94e68cfb0b4c597838910222e945d380dd174250ec4b8891b12d248144b08191162e0be40ac856b072a1c34a7a95d32832) (q (ReplayFast.packedGroup 6 0xf04267832b15a22bbc33f942721e244144b4850d1f5e040c52c82f928e50cae50a80dd1406161c33e88670f2e1ebc267832b1a391ebe5658aff15e22c0457584cb284e1e3cb6a89668f2f037450a83c10f2e2b2c57f8af11602132c1a885c32a4a25944b391b5232e55b48e68b030f0a5adc52993c7283a29cca718b488f2f037450a87af15e62b3458284cf0f2e54923d7c5d30f5e0374b3b8a151d3e29445248a55099613dc87b47af81ba59dc1e085d30f5e201c1a8810f0a4e1e145468edf1cc11ebe17c8afb0f5e2b42546c34f21a12a0e08b967492af201c2ec843d12ad19f65018195033a037433e4587940603742c38195033a19f64f28a2f146e59ec4f545879406161c56380dd159a2b441a8880707823b7c3c2878f14da2b122c3ca230b0e19f451b4597825a50922c3ca0f142a03745018a230996161c541458b871a1f2c14091c68b0f0d3c19286210056086450a84cb0ad203742f8897112362c1c2c38279151a0e8c365835b13e5161e50a84cb0ad217c44b3919712ca24f438685d500560094139826f01760364a9885870b2e162c51b882110461e143648cff0eca05c40f181ed057d2c1e1a78359071a0e8451782f513e52a363b087592dc1161e38681910722161c542c28104e5161e2ea93630ffe056426585690be2259c8cb8965127a0f041e28505078602ec0c495312276162c2c38a371042208c3c286c90a4e05c467f4a83864a21841a78621005608642ea83c10a0a3a4c81990c91d1605b43778f750eb6087c8304a77a066418411090d694db043c5f24a698ba23a7a520cdcb056a3bda4eec38f288922562ba947889df0f041e1857d09de225219bc581063e4f720ccc561228503764ee80dd147a0cdc52089e5142a288c2b690b31452133c2f88967232e197451b40dd81ba280c0cc819313d50666534833714460dac0ab856d23564a348ad88bd12ca275c50a86fb033217c2534ca4113c9296e3df8851293906ce0d9908c9483066c4eec0dd1405182e3059280920f133c5bf46f981261aa472d453590a252ba20ec25510890cde06e819f1405037606e89e5033a288c29a83370df2107453b47b386be1bea20ec535066e1be420e8b072836044c8a0915b12ca443c1e08e3915dd10761ae8a150a6a0cdc37c841d24fd1be640385c30f6627ac1ae8157238a1be408d8a6d15191ecea0d811313d61be62e18351100e0d740ab91412b3a22d448291970de7524419a43378a6a037450a8a3f02ae1be440383510b86393c52d87bf0de6259419b915b222e2902379d5270de617ba19bc38d066d1be606e8a588a6b037450a8535024229642e181210f7e148c52686f912ce465c32e92e514a51be6a9394270de7292426184cf1c4a294a29ac0dd064a285431086250a6a201c2e188170322296c1af815926c6174c2ea8a4d14961584263843d148a51fca338965148214e41c5893d0df114d62f280dd064a18843128b0714b2205c7098a8b250227548ef85350b7a4d8a29aca150bde1076267819983322ed2090c1212835066650a84cb0986389456840dd81ba285451b8199147a0d7c1a888072a422a143e1853515060bc420e8157120e14ec99c91ab050e26f437881c905d62bc429185490d4a2ba4b6f87f8883b2a0c178880706a25484542835f0fa20ee44ee8a710ada4c1c90c91a312ca25a44b887b70f661e148da892f123645a441786fb074629a43798a7304f210740e486a52d4d2a0e1af8351100e58841d091a914e224642968a828a6b141451b832501ba177c50a85cf1d1605440cc8a3d100e1764855843d0b9227ac1af85370a6a254a855c505146e0c9406e85df142a173c74581510afe066451e83c121564cec537816b0a414cee99c86f12d7a148c5754a85803a00b40158025150a29743d4925ca157171c8558a6b2db25af456d50aba15649ce2bf8857241542ae2e389eb2db228a20ccc0dd147a037431283250c4228dc40b93630ba6173c2ea8351100e0f041af819915d22b64a908a8924e6160456383c9071642aa0ccc35f0c4a0c94310881726c6174c2e7933b0baa0d44983941d12ce465c0cc8a61150106664b8891b07420bc40cc46f9894a04b49a8441d87da132c37c841d0c664c32afcc31103311bee40586f1105d037651b880706a21bec08a835d23b6055c930959d116a46ac1788905232e0cd406e852315d2171ca4840dda77e1e149ef852301b91bee37d89ea950b04cc00e802d0056009409895f9150a2974a0e8a70950b0d441ae815724c246ac1798a888fe3055ca1146fb946e188430993cd0dbe2a140ca8a150fe21efc9e686fb138e477c2b3930714451bee2e38351100e208c55d92dd16925b8437d858109ed5b861e083c50baa121a9e6c7bf25c92a1650a87f105e60654542941d0b8e1efc91f8915232e2aec57892e5909a4762542c35b05e6065450a87f115f60d3c8e047f1832a1fc4b708aef15d24cec3df941d260e2a144b2812d0df6068c1c7893d0b0216e49e68ac5031e1ba426592e48fe35b843df884f15de2ba4a0e8a850df61fc40cc56e18af251e2b6fc78527bd5b7640896db8bbe173c0af8698adb30d4429d95ad02ae26f499c872719515b5ea32878f135a5b568cb93de94db29b470956d38f465adab68c5e502ca1a6297cc56b01ce4be2b67c56b25f15ade2bd96b6abf3) (ReplayFast.packedGroup 6 0x140c0008061036a514c6bf86411c3254ac708428b9c123834163854d05e2153c0de82ed0b6616c4283850906920a847029179064e180c1455151876a389a8a1c0470a0a142404f961ea27744ec6f6822b1bbd44ee11e82231c3544a66e881371b0536066e681371b0133262a08cc8a21b175424650eb90de02ca874c6612ac65a7437b50aba7a6220a846c06309363ebeab188d31132030a79cc25f1e333c647d78f39046e08847974f399e7208747b74faf9e3208e410f823520593c6678c8faf1e5208ac7a24faf848208b48044f199e9e404c114905a9e1b3c341188239043e3eea786cf0d1e32086c79c4f0d844208cc7864fa38ec213e2788c5032c813b362b1922c9d9748e44b24eb38baa4e3a420c557108212e274fd23309f100a600f80290056027c8b3433b867a0cea745d5eb1e9139860b293e49cb71e3c91a4e2586ca3c426f0c3892251357e01c93849a8700e49e84c758ad64a122b2c5c70ac92fa62b99532934b18f44d240878b8a021a5f2c85728d12f6631c949e833317040cc4aa580562a925d3c6b52cb112d631e8ecc815b02b425a4b07a30201923d5c8110f5519eea17867a960717449a04ae9822e599a56bc30524f1076ea4581da958f00549b541d1860a07422b2c56524b52b162e48d5e957f17845f44ab5abea59c20b4c16922a12a9601493e6950315a4b4f4a7f8b96505a538c36524c529560879602840f081c0a4820894a3055c2e183512d41292e0eb82ec853f204c14f4083826e020a524c5d50ba6268a50ac05314ca120ca6893ce80b7174402d49d99f4642023f8c72516911f562638b98879731d463f878f18f9065e38e92c8830b0e4438e80d702564b2441994188243133c0cb40dd94922bea032c18501ba04840cf806514450ee63c78442830b280c0c28a23033a2afcb6d8811112a03740908a3713ca0be41e58a3d06aa37820c2c0dd01de048206ec0dd0772061452a8a9a8a57141474543b993d6064c52a818513d62bec09083b914a215cc55a82f92c2e2a243d8852b0faa2ba43c79465135626b48da91972b022bf4526894915b11f5657d83c10ba6149cb688785102230349548afc8a57294454487b1156a0be457d80e728de043c574418593d6064c0c245218f62045c4a843f3a3c20ad429043cb88861e3c51b418593d6061455f43b9832227aa0c2ca03030a048451e8a3705a60d8cb0b89f286eb20043c787d4859b29c4562418590225b442e98a4d0c4a04843e886130f4e2044b6885bd0ad617b40c2896912c2179c50a83c10786064416684c706ea15242ad934d23de219c374874b0e8e5a6421787f1158a29fc9658ad086eb285409088112da216f42b585ed12ca24f40c283890bce064416684c7087a18943e886130f4e25a44b0882702ca18840c780bb287e574c9a5825b0dca1ea443387212892529c25283f107e628dc221856b25fa1e3c1e587dd0d0a25fc4be895d2ab61bd43579000859b2b7c5408a4b286a2b5a0c2c8110bce04843e895aa824304841ba89ea824304840c28a028243067c090418581ba27ec0c282cd147906161dc8121145e0614b5e8a2887730d9450a841f1226325451b4185830a27ca166c121252628ba0c2c12106ea28bc06e8185059a2a8c55283610bbe1414ac089d51d96173c745815125810b362bf85df0f7e0674b314185824228bc9498a37147a04840ce958113aa3b2c4e8920506c2046c5178a15077244340c2859502aa02fc4ec89e50a46110c1798567246235ac09e83ed059904860908a2286eb04840ca8a2286e3129c6a141978a56444a090c121145e283c0cb8a2906e203744fd8859063e50aa1b8ca15098e03744fd8a0306e227ac51b928912ce465c1ba859b154d0dd6727929914790dc606e89fb142a296451e8a03098e17042f78965236a28dcac08b6b13e5065e50a8a0f098e03744fd85e707821884309872109ea28dc36e86cf21d2065c51e8ee510220dd41b88ac70ba65b42563ce3903410dd61e083c30792282c2c086a9085d065e2e095b0824328bc09089eb01162afa090cabf142a28dc09089e50ada065c501930712ca46d47728a3d10020dd45b589f3151a1cec5144197824227942b68a37260e25948da8b6b13e656045268a3c824328dc2f283c10242065c7098a3d140627cc3dc836324321584b69844295171b445454abf81ba27ea546c6f10f7220aa52cc7bf109a4d32526c8110bc60f14282815f27b10c862868fa681bb0c8406e4a498f1e2ba23f8c3c11496292452c8a4d098a1e3c1e490ea86431fc40778321144529ce575878f160129c63c78ad08643067c19047f193d6064c190432b8c42184c36f4321864203741958a030fe2288c52ac19513d51fc61e083c3000a288c2be8a0f09d20674218965f13c90c8651b80dd14060c841958351100e0f04a1d8edf12ce1e143c791970fe21974575432194060cac06e8a55064a0f0451b880706a23b7c3c2878f0fe20c8252ac32b09de288a3f8c57729dd160e2c18ba68f5f0d6c3f840dd81ba28ba3cbc80b06be1bc4b46467d94e2001456c458789ee4e3a195c67d01ba161c5018a1510ce1e5c3d7832b15e62b3455f8b05099e294e5ec952486571894309867d01ba280c2c388670f2e1e9cb3b832b1cc22bec7598ae886571894309867d142a0374501858710ce1e5c3d787a72cee))) (q (ReplayFast.packedGroup 6 0x3d3a8c4c5c710020be43d6878f252251928bbc3a3122624645f4d1b523be5b02574d20515d2039c5f44fbf9f7e30dc1ad8c48815302a40c7408f8632023a459c15706ba22cc1d0511d8b021efc42692aea1d704b41c5938ca157216438b8285223a1fea758c31f1b821fd2730c3891cc13aa631c803f079d389e0f984771c4d19c603e86712af13a9e87588849c4f242c0fa8436950f00cc5434e2385361e0a70dc065298a1c7a70cc06122a6106401a88ca98233044a4185610ace30623f9c80d101e4754a64479f835a06bc13746478af2191c3cf87f29c2b055cb304e119db22072706d6790eca191e323864523c1382631786af26d21a0a703c7bf0afe4efc32287fa84d309a47fc4e058c9e532a700c38527190406405835f074246a408089189beb37d439387331d5137d675a872d1d4d377e28385030f4d0f8632383e09b931aec3724dbb80c65a126ccc2351d1d340e6818eac9aff376c75b850d1d45340e75b87d91cc533661628b48982751440414bf5847239fa5f8c8191d6126962d785030b4244ac48584270919267e0d785070a0a1aec327862a91ff0b1cab088f985fa229647e88d08f33196c31887d9231118fe16283e38cc245e2180c5f710c10a2e3ec82c5169506a618586848107020c0b88d98810738243cc83550f3218fc6e48d991c12020c700828b1bbe16cc2d88503046e0d4c70d8a651c2206a415182b10696388c2868cdc835338243cc863f0516377c1a98dc90b6616c42a785411c0e06a470c81fb1afe053c09b8301114a2f7a0d4cd990a06020c7008e090c7e0a2c6ef82371c36299470881ab0a96150433a863307c6450c0f08dbb1bea197caab88d512be23e4202842f0d0a11f40d448f9810638041458ddf035636648a18dbb03c237d4aab88cd1242140c70482371c36299470888f9081e385423e86e30eae389a47ccd990a06020c7008e090c7e0a2c6ef82371c362994708879906a637242d985b119b212d4452c34b0556388a1f1c6751c0e37241458ddf0a9e15046bf814f1c3e04dc1f18bf08f3338240418e011c1a37246cc828b1bbe140c5328e110f320a8c1588e05134a388a3ccc28b1bbe18fc70480831c0215342a78e07073a1e641558e05114a07846fa82eb058a32b2452cdc90c7e38240418e011c0e0e742a785411afe053c09b8bfa8f3338240418e011c0e0e746cc850314ca384431f8dc90a9e150471188f90a1a18f45fa8799029d18fe6e4828b1bbe140c2a78541062a381c31f82ab1c46229447c88ff1c22143431e8799029e304a3cccd990516377c0d5914303f607846dd8e191bea1f64aab899f0f3123fe6cc8e09010638042818a651c1923e67118e070a0615342a081371afe23e4708952b1c321fe43ec8bb891f3471471148a59c460c5470383951b3238241458ddf0b6616c4281854d0a82206470d8e2714ca38442868301026e35fc0fd83af1c321fe41a983490fb2340a180cd991c12206470d850314ca384428680431c4e03d44529177125223fc8ba830108a21f6437187511c3118fe6e483151c0e0e546cc828b1bbe06ac28385031c0a18fc38387d1060223e447d897d113e03b401a8d7f228607840fd8dbb1bea555c70c463f862a381c6cc8e090516377c0d581371afe450c0f081fb1b7637d470c82c52aae23348b5863f0759383611b8e1a9b33020c7008e09046a366231fc3270c7e383270fc5030a96150421a843708f244aa1e8c0b1191d020e70f8d7f0516377c1e882b51b9200d40ee81f103ea37d47038e1900c2197c8558e11082e020c441897d038a0b141558e04a15701841458ddf056a372401a8503121610141558083215638121e8ce1f0516377c281854b0a82388c1e881dd03e207d46fa8e071c3218c43ec91c72256242c21b847708f2382470d82411b31471e70c865f1afe01841458ddf1c22105c343897f12fa071416282a91c090f461458ddf07a207c470351c58a1a4546281844287a3387c6bf8dc9006a0a2c6ef8503026e07740fa8df51c32018432f86310fb20f44708890b080a589a70fc28b03e6377a458c6350cbe1a12301c66511610a2e30191c50516381c0ff8e1903fa07946bf8e1f1be90f8e28183e29abf105c6af4e1fad0e514a647c5b30b4205e2145ce090516387a458c5070a0a190c9f9463f875e389a145d1511c120a2c6fa824d0b6616c41a485070a1218fc0e482a08c7f38341cb82f10a9a153c70282e9064e0b0c64743e3880a105c20c8e11273e3852145c5031162231c444828b0c8218ec31f86351c22386c7118e1914ca54ac6cc8d7f007a0184040807d080a04dc6e28dc885170a2c1f18253238b387c70443e39c120f8c70fc22f1c010f8e45883e31c2201146dd94711c3e09541455181855a05e21f1c3e31b3208ec70451698c9623921f1c8c912be231c444850300a60f8c70a91811c3254aca568d7f080a00dc030808322d10f8e029850312aa11e470c8d0507c6197c71184050fb21a1a8c0c50314ca386c029865f0e5e1a1434184050fb24e5c711516982e23722458c8b10a0645a2145c503051645a6320863b0c7e18d47088e1b1c4638645328d99046238043aa8ba10fd2389a145c28b119a2304458c1b50c07010401e8dc902e23662145ce0d058e140c14588b1117e180c96181c51c3217ec0da8045006e3844a958d7e8c07) (q (ReplayFast.packedGroup 6 0x22d42bf87c30fee465c3c2894aaa4b549ca929060aa4f581c67a552582ae202c29b890504420cd28bfc72721b20984110903299f333e4693c6e321ad31beadb8c6e99f354948bf8ce1216e091c8198c09045a089c7ba8fd902e24c7c0f88fa91dda04dc84b4cdb99b6349c1ae8cf8aa4b45fc67090b70726091c8198d251812089c7ec95e503e255f45d94ce1aa4a33845db552598ae321c1af8c4699c30d941b58ce0a2ff09e43688d250da62e4c67b928718d933961b5836519c9336e1b2836b19b535b60cf8d578dc6355c86b444182ae11026abcd571ada1b4c6ac4c19800a3062308c61122fd54663618816a9df47d45a44cdd99ba338c3c78ce4a9af111c8af94b326a1355e36886d51aad5346b3c93a094971844aff47cd8f9a292a604d4d118421b5460454d18da21b4c6054d25a9a21b443698d24a9a3350436a8d22a997532ca62c3a92989532e84b83af211d53261b683dea98b0ecc85b51fd899a15c43dc86f107da47f2a5dd26d13a102a62f280a891e7045c17c88f3074152ae3b28b488fc71ec417a87e2a94f1c345a44e0182ca3802a4fc6b300c2527633081c32d3a1bd20a1c14502854e3e00b938ea3db47b437e44a78de2129a77cc2f51df1524613d8bb6a91b07347dd5269a4d20e9a9c7c449271d26de32081b4917326dc3f044c5898a22e2a41c11711e552061d0914d265929461ae8a50a80b0db4a024989909a2622a2ac6610ded113e2d7844ea6eb0c149ba4029802e00a29f9c7292b2938a61e18e289d53117475451e1902647826efc64b1bbd45a63a091689c0f213c7034be5a4e62f925ecc03917b12a9600f8aa492ab014c4aa47058e0a1bfc38580650c5544569f99114a5a715cc96943cd8bc20f321fac31907e9287632d8a1c9a6b4fcc69a51c98b8e472296fc04125bd26267da8988889f168c22745218ae61482a0dc09d2a314d9631a95428a6f0dac29b530f919e10da4a0c49b21d113164a084c4a46b0e348fa5229872214ca07fc3910e1a535c07f88488f4b049ca2a46fb8f4a4d92088c29702c1016e088805a868b0d1437d45d98f96065a14fc29f0bb1404e405821f06693ede258855c898b10f42624e298c261894a0d482da3e6212a389cfb70e261a6c80947f387860f1497545338fe648a21a6c35d11750a7e299882c839f0dfca45829e825f04bc0e782ea853f0a7c1bf960b246a075c447834c88bf38a422f434d8522582c1bf81ad069946b638191ac898b131498753fbacd61c0c13393faa8ff0e4c82690b6a8e75574a37d1d522354a2e1b1928aa8d354845a3545582ca0e14a2a54678e1637aaa2acfb727194ec68a493b0a6131f049009149261151263e183090ff1511625d8064a72f1b3c9cb5441835a06bc13653a192e61b7a2ecc5d9274150be1b18365186d4d0612f90b0a50f0d9494346bf8aae1a949a086bea8371c0c1e2945500c9021634494a90109505e1af96a2a5830bcc96053ff849240ca9f9c1ad0356081294dd29b0a2522b62b388aca417214c90553e78792318a9f2cccb06b63422083d0b70736425a047c107011d4f469e891eea7bb367c83053d9872209d2424c849108e156ca2053d18712156c99353cf88da11ec2dd46818cb61a028cfd19f260d475638e806523a94eee8f9938099f7572c5a44ce999d2341c6748ceb19d2133467d53ab9576497cb51539f839a47ca9cbc4d50e7122b617988ad1ad5399e1848e66a3bb04548ee53858ece17dc3b242e98f8e0ba21a6d149069a18aa6f4d5291bd14daeb2484f4a6d33d7c1d98f74a6a316d42db8346a49b1334926534ba69641841d590b6a6970ebc9a5534d86ce59729a5c3b520a5363636c94ba981b3634606534189d6024caa3533b8c92194c3fc52eb898201928d7c4eb235d3ac642e83b6894f133c25347198f7e212a389c20b2b32082229ac8510f7e14d442287190e26203475852e58f620bdcb1952cb87664182960c3630ada0e849609520a5934d2ca1f52c18b1a4eea957c8b5232e531a758d1d31d6142ae35290aa8d430dfc1849673246a594c35091cea51746c4179928aa55302b419d51fda3fa164490e46fb86d61bea952cdcb08f226e2948c22d20651a6603285e10d314a16030865f295545e62a285470ce53c1e7838ec5026e3d0a82ad3ab20a111566cf906108aa3d527a4d0551e9208a48064d879b0e09f27e3c73f04e1367e6cf9033046a3cfa7ddc70304dd2bd6b278fbb15ea41827ddd481043a3f2a7dac3c3078a12e40324b45968a45e47da821d046e3eea7dacfc704563ed28bccb45291a08f4afe4f63a2f24a147a182371ec54a161208235209d45e68248f5f0472424a435c29710d5405e9de8c35188a0da464050138d2218aa766cf671e8e08bc78945c58b8a3b3279ec1af0e053c3e022864128e1382e46b83e29c07235c8bc47918f224ffa381c70f00ca1c0a3f2c5d90fc936a680b8da91ee6087c8184da9846a087479e4d9f843e08747ba4d9b9b3638d46cf82291c05366e6d48e0b046a366a6d4c21f043a36a2786c0a32ba92e9678690131e1e08fc5d24f0f9e1e089c794527fa6ce16ea93cc157254a4dca935c60d25d5498e0af83488f931c643e4911aa4b71efc42252358522075417252338f625812916c5b5107e13028f0c2990f05471e1b1947ea38b4d0c9358736a0273c347e39013044a) (ReplayFast.packedGroup 6 0xc8c3e8857f25ce0f340f281ff03e207f47fc90d11fb23bb431780612c561c8c86c844b8496540a1e6d68b216e1b8c86b92dd02be425c2258f93095e093c12b83cd1ff243644098815058e37045a4872321a1112eb45815f08960f3440988151b821fd43fd87c123a5112e249968b0b6a112c25693510692436412286af1ff243a43918c9f21a10c8e37190d70646425c0f281ff03e207f47fc90d11fb23bb48a991992d510c8e60482f305f250bc66a424d84a6095412682471f2643647fc90330d66558c04e887e861b03fcb0b8d57061a0c8c07f43df880a13c2191c19316da0e1485b90a317620d8c5a3430d81fe355c0af8e9321461a740d08b31061a0dfc85b968b07be0c4c2c2927d1c264fd434b9210861b2cc434e81a121460a040af830d216e33e41919391272a1afc64e9671217e1e7c4249331137a1ef45c548499976331465a47bda7220c8c9ca86bf0f7a155c2ad86a52cd6161408180f9011e4fec9d1876b0eca13c436495c5189e2bec017479f955a356a34ed0a306e642dc59893ed0d391c5e02381788d3b2d1c1b68bb087bf1a741b28716861b2a6469e836d194d03fe1868195061a03fc0c983df071642dc5b68b5b06be2ec21efc0ff061a0f7c4eb819316d90f7e0c8830c81ff0f7c365830d02b20f7c8ec93cd0e1a06441c89275030a151c2ab90b7109201940c980cb01fe4f941408bd70f3e425c91496010eca1dac32684f126ce10d40f5826e81ff49d438693cd17ee2acc6538d391a760bdc07f82812c0234b43b286c923912036a0990d087bf0c340ca83df061a064c45e89571a6e341c6b7835f216e0e2c6838d6f101634dc5a4880d234d29ee2698b8a92af22f40c981912866255c4ebcb1916b62ec4405946892af50cc6908cdf194e34f494089cf232e528469d48bd82b20612406c2f30322305a1efcbab09ea43244968b8a861b255c18683de87c30bccb1043df87be0f84b5e83df07c2203453d8a9d033a173c62c8cdb17f22d7c5dd95bf022a055c930834d0a6e202c173925d117a0bc413c8905066a0a1c3d489d7041e04bc69f9013105e07242a48f750dd217e413884e72ab12e5608a800505f24a8c5c94a9dad7a06745f9811519c22dc253dcb272d7a06745848b35164a537c59c480d87c224c41ef43e187c251fc6718c5a87c30f7c1f087d38f7e0c6cb4943e187be06741f087d3101a29ec5af8005192623ce1b088f294f72fac0028be2901b336c9e3926105e62d2a3e9cd8916e10f8659285f50e1a2c9c1408b9517920f8484b82f905e630da1f0c2f10b9e46f4593828117a60e8448b8961122a465c5e4870d0fa647442a387a90bf232ac3c2958f07c24e143648a7b217e2cac54e880718310f8633a83e12c0a31dc85f47d385e217d403285cf237a1ffc406960121a24e143648c0721b6563c53d90bf18ee1f4c60c8c6d2dae110a60cd3c51539301e159864b2cfa29fc3d34bd38bea0194386835920d23efc1ad879f0a8e1ea461c85332dae38346194bc9833a2c221efc1a1179216145e996b907bd2f4e95581a0979333e459847179ab600146b9469d9a42001469c43dfa8fe338c62a430d97a6255c1ef830d0506066c34e9061033e0e549de94c50d4a1c5c86887851792301c6868cf3192e33ac99889450b8a148c6804c07980e4b8c5a34c079ab630746ba95bf0b924aba5e4c7d10e4210146c38688955b35941e48d50861b067c6228c6719020a0c18683b706f230d494089cf232e1c5c3c28c7f0b92531a186c30d298a0da461a43df833e2f4c5568c1902ae066c6108d7306d6202c1ef8c1e955b2f4c6228c8118fa066c5e49461186a0da45564bd392ae42cc0cf895703362cc46038c19289a2f4c9a68cca97a700145e94cf9975a33960028b8a99c70e4cabb90b6869b055c1a64ce1800a591263bcc6b27ce31da62dcc5b072630b461e90b697f34f1c9888b5497e72fcc0028bf899b73c5c58e4cab966a2c9459182f906b61ec4a404c7992265a8a60cccf3000a3422603cc19180d308e1128f7498434c446ad8cf32986301a60fd0b706f2332a4abc957033a355a4abcd6d12ad2f4e65d8367155b0bdca654a9d98ca0f2463c4957984606844ab8a9d16662cac59b86cf1a4d2a76556800519c22a746108cab1a212a765e9835d06c22a7c54e8d0f1cce2d225e9cb5d216e2f4c60f8cdb0daa435a5e9d26105e62f4a670caad19c22d8451b8a33163e2ee493082f31cce2d32670c6cf21ae336c670835d16bd33865af8157242a26f44e4915b1236445cadf91410742044c1789476995749841ae82f3216e2f4e1c68b48955b2ab41ae8b54955b42dc5aa8b1324c20bcc1c68b4092af2c9c0d08b67000a2dbc2e78bd316e60d6474686cf21ae255c6518aad19c60d9c6554aad8afe2ab2655d52d1955328e8aa84f32191255e1ac857d1276255c6718aad8f7e54a4a49495780ca17241ac815706ce255c6518d29155a14cc3e5952897a72dcc85b86cf21ae2f4c6718cdb8f7e15fc6f44bd3a94226f48ad95bf26e60e345e94c239ada308c6ab4c6f86be2c9262cc3652b3d308e6118d26989f17246544c239846338466d8c4f18de1b3c59b4c4f989e1b3c62c4cdb99b61b3c6728d1906ba3512611ccf920c242dc1c9917f18463214634c6d518d1308e5b795251aba308c6bd8d13000a4984adf8d7905e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a4445959301023e4c03086e086234fcc3cf42698e56212207fc7bd1ff1032607f831104d203221efc1f31fb109a61ef8269008e02e4b1290d1013e305481986970d3a1d14371469da1923e4c86c872909361acc87481e71ff11a5eb0d83df84d21a740fd90d103c23fe432780470bce305405c9033013e1b8c7c987212aae2354488869703f64344327953709e242fc86c86332246592c24983de8d3b09a40238c1515e90f364a08f9284d31a741e690c904d23a3c74986b10866014c3268a4923064cca358c2810d7d1a76b128268879b586c134c5e704d20f32278c74326d909a6327805120c2305405c903302ba027c3718f9304d213c434bc76b0cdb1ad437244f180a2305405c809f03c63f1a134ceed0e42193c7478e930e861d4c86c90d104d2101425990bf14924612259c0390c660feeac994a92acd09a677686fd09e242fca098493007218cc134898f22450f3677690611fb200dc7478e93079a432425990d10e6a106431a92851ff206b433684330782014c532864d142a174c1fd9145230919b68688eed2192106435f8b770ed6131c3878b788967190c6e48af4879b3bb48308fd9006e179c1e690d10c6a19b420281b50c6a00dc46388c91112257cac995671f2612cc86c466d9fb218d47769061006e13e43a190d90d3a504cab3897f130e25f4444959315ea1c947c943cd8c861d4c33640c9862203241e681f31fb2435c0238c152a050f3618880c9008e2272191d0d720c208cc7ec40c9862203fc1918a551dda179c86b83cd080a07d4868862f00a2305405c9033013e3e4c02f81dd1ff2197cb25915d0e42234c46a889912be1a1c064872f2191032602880b9012e179c27a849301de03221e6c6fd217e07d4868862f00a2305405c9033013e1ac47c9805f079a1a5c86443cd89f213c4390874f079a124c86c897f0cb658fa52ac3110646014444ecc1514ed1a5e37e8697217e00e4a9a8bd88fab1f545c6487face600ba1f4d5792d3a5152191d0d7062203fc7ec83e906451c96abc86e184b63fe21f4d0d71fb2089c8198eed07d2101411390330496436401b82491f26017c040888312fa558c1228ff887d3435c31d85e707d2432460a84f9009e014c7d490bf25be0f321f4c24b07d242fc256c05318290fa634b90d921ae1c94261845717b2351c4948763111630541f4804f1f51116e391956487d307a40ff8ff9212e0184b2a43cd8e421d7c3a790d121b2105cab243118dc242fc1e6864d06220fa46e481f327b90fa637090bf06224284868845b085243241e6864d080a3dd47ec9515044a49bc81990d904921ca47c9824526ca3fe2188c6e1217e0f343268a990dc242fc1f4912b1eea3bb4019960d03ba07c418843e98dc242fc1e6845b2a2a3dd432684051fb23bb4112926f2066436435d824922e20fa47c9872121a218d432d93a729521a121e6c6e1217e116c7ba90d710fe10a485083cd2192434439784ad03e61db45c644ada1ae12b47ba487fa1ae3dd443f823920c121fe22d86e1217e3dd4256912b0aee3bb401981dd03e253e4188c10f06223fe484b82ab1f5222749e990888623142c52a810f212e0c447d446e19eea1b8443f8a9d20c121fe37081f310fd1b86370951489671d0c25946e19eea12b486b8fd909fe089481986bb07d24344370961b219121fe7ba887f20c2545454ec239153a435a134c983110e559c040959321b201841348f9290ff116c43f961b078e5894219487f9eea116c20290d71d5224a4445822d206609147fc8eed00c210149d2479f849e3e4a22dc45b0f3e21fc54ec64f153337249ee49d7855642224abc40f079d21fe22d95149093087c8198033082e18ccab39285130e3fe444493a70f7b096c7c946bf8d7e1354b1c479f9eea116c830823921ad1b8620786e088b70a0422d46e188b218cc8b0445b8dc6116a27fc09b013213fa22dcf7501fe435c2f384f92192116c35fcb8d09ae2dda34ec64d26bd1a5e20c841121a2595c85f466d8dc21aec57a44ffa7fe3e4a256c23f1fb10f3622d845d219210a485f4311826e03d2186c2c72ac1093616392c281ff0c342e780ff02be3a3c749824d05020c441e68a7715ea25cca9c43cd8502418410a83cd21ae12b4a9c9514895b0a04830819f079a435c2e78215237a067498f86e52b4e014c34d90d128262d921e6c23304723f647ba80512b4d0c4607f830d049a0a042e7815f1d1e3a4c1888973079a173c0af8e8f1d2625cca9c82810b9e057c7478e9312e646f4a8a81712b4e3ea453f8053088642fc286919d21b50f36a9c8af486230c3407f824d050241842e791bd21ae29dc1888107079a3f6437e81f703be07e485f8eed1ff2550486843cd8502435c191c23320c10c467478e932552124c191424d861a03fc0cf824d0dc6349486b424d832a06741269061079a48f41bf810706221b8c86b827b18122ecc5ca8b32879b09348308195079a42dc13d8b4906c22cca1e6ce931d1e173c1e6893b255209343718a76879b09348308ca309261b8c86b8a770647097c1308f9321b21c9c130825921b23fe435790e8849b06540ce85cf064a09341e68ca30afa585c7498e8f02be12b465190b70dc6435c19187d10d52434427f90d90f9e19b49a344ff8e46196c5a483631c1112b640884fe879b585ca7290b70dc6435c0ca819d0b9e) (ReplayFast.packedGroup 6 0x308c1288ff91fb2095c7c98ba721a2197c134937d22b903fe064800101da435c07f90d1044a06a47ba430b847e3dd2112c44b1fb208940f98eec844b112c7ec82511ff20c2c864822503e2425a185c45108f2357c85f422580c2197c9c4841912fe261c4be88892ade59541628fa90552422207fc0ed01fe00020d4c24b25210696000824b01d903fe86b81f508963f62076c0010192114486c80ff01da07cc77681a521a208947fc81a91eea13fc01983232af10a7601983d28353196c776845108fa120c86490bf28261ca431981a92569089600081dd01d9069600081f501db03fc86c800101923f640d290d101da3fe414e8f93049240cc1128f7508fa120c13490c9217e249c394840f130e22c214ecfd9034a43440768ff90c6a03fc86c80c92ac6233449082691eea00f4a3842698c6a114423e8483219242fc022895681db43640d290d11fb218d407f8001019211440769033044a3dd423e8483219242fc022840f079e247c4ae8310834b3f6407f90d90002032422881e91ff2069481982251eea11f424190c9217e09a41008eec84d31904022806108224e0caad41a5800203fc3aa86bb23c903fe86c80010192435c07f81a52066089c1ef41a583e6435c3578fd90c7608fc7ba8249048a3e4c7fc820121a21c8c14e90bf020f0114a3840ffa1b2435c00080c908a23bb408381a5206608b47ba81f521a218bc39180ff03ea434423c81dd21923fe420c961c834b3bb486b86af0002032422882451ff209a4868862f0e4603fc14e8f750066069422d426983ea0002083ceed1fb2041c1348ff8853b11e412483cd219109a686c90d7044e40cc01b863b034a51c47c941a584920002083d0d71fb2089c076903281ff3bb40d290be81db0914000c0c908a2418407680ff04d2432414e84d90616434439a81e103ee3fe400090bf0906367c1318f932aae25f446f827d04c2041a000c65f0e6a18cc20780008bf7197c000c68512fe26044be8921038600041e744d9853a09a486480ff20c203247ec830b21a21cd4a8a8af504ba098c2418ff91f2642fc2079364861703fc5d3829d84d2432407f80ed20c2032422890d91f6a1cb414e81ab009607ec868876b03c23fe4a28903327ba1acc2418941217e3e4c319840f00d2027cab3802f01f6260465f8fa8853b436483084511d1e3a4c7ec951515ea120c85f80450c820a74868840f079e0c2cab3429d890a11cc8bd833b0d7606bc023864303de09d4034888f24261a448f2426981fe03b483080c908a211dc23e90bf1eea00fc1348d9f03f643440f08ff9053a43641318f9301320c8caab429d81da09a407f81e11ff2032423e8f7508ee42fc01f8451053a116e7c9809907a7558c191c94701650a76076826901fe07dc84b81e11ff2032423e90611b3e029cb66940704be585c1e990b684d303fc064847d2a2903fe83090d701fe435c13490d120c21cc419180ed053a116c7fc8a7704c63e4c130955712fa237c13e81f7020d116e12e8a76853b09a414e876d2192418486b90d10e620c8c07690d91f6a1abc53b80a303c23fe44a08f9303ee425c02581ab00d2097c01790b7058e59cc5a4429da1ae09a4830832301da032407f90d721a218bc8308731009611447478e9308f611e423690bf053a29dc051825d04c61b047fc8f9304c20864aab93b902be2334b5f892110260d0422d82b1055e436c8ba8fa888b742dc7fc9089059e06ac84b82e5162e2d2420ac6530e050a7686b90d10c5e418439890d90eca1abc0f08a7703ee028c86c8ff921a2012c0d58e8f1d26425c14e8f9304ea4ee4874833b0fa22c5c2498219056a024452094d4853b425c05190611d1e3a4c034825f2d9a42dc0838ab7058e45140178b4929de5afc14e936684d30c8c0fd80eda0c203242288eed0d2e03b413490c9082a3dd46cf845b21a2106426c8f9304b62a1c7fc44d98066026475393a688b73bb406490610d2e03b413490c9082a367c0f18ff908b62e9c86c445b819210547ba803308a21cb4abc88cd12fa21bc46f80b304fa02647c9825f03f2041a20ac451090642fc01c8411082a434439a92b50c66350c94289271ff2261c0ef8689212e2c5c09b82b51f51105601c81f903c6425c7fc80610102220c442897d12420f3c2fd863d2ade436c16289d684d3193c0d580c908a211dc23e90bf1eea367c01c86bb04d243643a182631f26017c04c80b3112222344918893256a434433280c30926098470d42698d76032423e8f7508ee42fc13490d10ea64792076d06121ae03b407fc2391ee903b686b86971dda418453b80a301da432407f86c104ba08641308ff9082a43448a9953f2711105685b84151ff103fe77680ed21921ccc064845121b21abc31c90d10c5e106422d897f130e25f44a1957909b203fa31cc1f903c63fe4abc83e912fa126c46f8f9304fa097c08340ed81463bb4064845108f242fc07690d90d82097410c82611ff242dc6af90d1082b07e49ea909724360f4e08382c7167903b685f86391dda032422880ed21a20696a0992b50616116a076c6af0e4e00e431c83bb019211440fc81e3212e3fe40d295790cc2233446a887d12c6227c49089110dae0f3c1e986f50f1610542e390db25360aac09b80ed21111a5e77680c9064654547ec803708a211f424190c9217e190420883cf15ea)) (q (ReplayFast.packedGroup 6 0x3e7c28690769af3090483e4d6f8452402a6b6d1d518dd316e2f18bc72cf216e462d86de8a4b0aac2924c59849609243f94a7b9002316235fc6bf16fa29ec5d54d69944627cc51e89eb0886354474c4d59968e35645984d6589863a726accb5b25c62ec24bccb3516462ce44bc8b24981f303c5d9437ba9160dea644c52308850dee0ea837a90e303ac0748870987303bc61c4ae986da2ba25c4cb89191135163678e1101a5345668a8d4519a5202e4058d5895d32ba4a0144418bba1104adf4d638e5e4162349c6931ad1357675f8ea50a1a3772229c08d08a534062b58d009ab70afc07082b89a0350ec2acc7b112d2512c68041639ab615641ff81629ab744f426085b709fd356698d8ae913a1355e14891cf2436494412d825d097d34962c08d2495ef06f457b93049a87306c6a18c7e9aa316fc2214c0f981e2e32672cce51661351e5f580ef17812fbe5e0836d17dd351664492e31af9350ea618d709a7f159c2894d3d98fe35640028d709a5b3e1440c8f86994b2c8c0028b4097133294612410982121e8c69687890ab62e2268fc56d022a347ca604525855247b42924d3b8cfe49044b44d398472415a624c5ed12ca312429d9331193131266248cbb186d24763d896c68af70b1c83142258c2608920ebc373062e486c8e781d704ba513c12d82150fe6474a203c675080d023e2bd891d011e540269bc7a1057d06ee0dd82be9a5b042418e87a32da65ad496b4d2b9406264c5b84d299216371415c4d27836249c2692c7c1256d0ba614a82e89a333e047b287d91f0d2c5e58b9096905b073412e882c9a230ec49654d07822e4b92680c96912c20bdc93b867527ad31be1c18c6e942b2a7450a4cf98892535a2d4c04d2249162ea7a858a889f16a42274ae595ca0b7a675d55305bd338e3148e2899c351048d64be58a9a4c2233dcbe50cf50c7e18f90aa99bf389c8954cdba3c237043fc4cc581ae01949c54815902a4f6a65fc67523ed0e8e1b283a289a313445b24cbba5f64a0265cd15f2a3216ea65ac4eb29792fa64de8be9138d1bce0ab836510021bca1d1c3a3122638948ad91b50b1e163471e4caf81ae2e72209d10f08850f3e42687bf0636327c35291d10f424e1c53a883f079d0466199852f0232104c4cb4cab9f4241bc286907a994f1efca37879b28e5328e1b39278994316fc3688d2b221d31662e1919e932f170c4cb4c239846316403245358f7e2144a0f837d00ca14d2634cc690cb9265e4cb94c6993f21348664c9b86b60bd41d04c939962132c65c4c818b861974267928e98fb0e3c2cb4c77850246ba637c38d2d8531a676c94c098b71ad4254412b87221c7406b812a98b31c746b14c55966e5a245dc4c47870e53925fccbf90885310e45a82f1232e5b7c9df4c3da78244e43fa40878cea1e140434c358f86049418982ea9867177408d87b122ae4dca613c27b13950f3e9cf83ce98470e3429949bf8f1e171ca3289bf298d30862da91d094e341345384c1998324eaa603c5df180d307e087844294ab29546124c198b8e110a60bc6d118d1302e41788311002202c3dc8c9a9813202c19a4c0789d24c82379c34d0a7614dc4de89050de52fe62ba891697ef572c59e4bf38bce2f4a5f1c9bd15752f6615591f497af183ca674bd39bae2dc25e5c80b2d5d29c653895a1195d2f2650a8b74978f140ca684a15942a2c9a538ca71178d2e9e5d38bca931f465c4c741678ade059a1a2c34526c12f1e61e8c2c974f309c1b58bea922f49b448b958a873f0d841cf48bb8da209ec64a88bb0b1e47e25cac38b16912ddeacb84429567565c5e34aada4be325254ec36518dd2a663678c4e94ff0be493088f294ab302c0028bcc91d70d7c47549bb86be26ea1a6c115069929063a08fb4942b0dac5a849d78bb61ee49a49580937748dcab649b1a44e4cb24d3d5971885263e2e396949303171c650496399b62c22452c4d516cd0bee45282fa9253183449449578a0e03b24a3d4b5240246ea3eac7d5175524a630b86e4924f15142ab95289247409c7cc850d206124869db91b291af087c7b548c78baa5a42458c3c3078a5112424c6431091227600f945c91230cec13a42319bce38cc1188da6911f027c9a248419e123da42868f7287fb12e442083fd281d01be03784c090934894424414f8a9e053a446c17902b20682445c6af293921fe46b957890fb0f548ac4849ac02210a3ded0292a1e3daa035c06b13751e7e03093a48eab15e42c0890a8e9f16944d3441d8f7e10749c047458b4a4d5a3a1c5a72735121e9cc848686ef13dc1bb84f88e4b0ad43fa46e1858a395236bd1291cb1089631283c523aa089234ec69d218508fe11f8f668897428c22546b1a1863f3c11f8f6a8d3b40a41138fce814b05b435e80a48d2f197c341463d829605042ae44158356105231dc36906da311a0a2c145034118e62f295c689ff049c0c740a582ea029407644d982e229fa259c3410f020a8222dc9b105d50a7604c829c88974d9c42343df8a9a16c442143d38a9a03b21e7c5450a8e19cca0743cd87a2369a191ce891cde14346e841d583aa21fa188c233219509a632d86611fe908961e192ea8353105c25941a5880a1044b2b90ba81ff0cec93f40ed82ea05b42dd40c9835e45249b34001800203b407f87450d6a001c7ec80ff01da000406481a52066) (q (ReplayFast.packedGroup 6 0x184c3d386210dba219c9018ab68657037451b842319c61be450180ef06551be606e82db0846338c37c818315ba03bc53546f988460374032870f1f6a130c4768967232e252451b462983060ee456e442383060894433861305b6188436e8a37243e108a195c78f14dd0b6e43c86210c261b7c0c1822510ce019430d861305b61974b7084dd0d560cac37c8b05142e2ae2195ce09220241e4868822b18b240ea16dc183044a219c31286130f4e4424704908118b240fc11590da81bb060c11286250c261e9c5798afb01ba0b6c578886706561b44884432b86560b6e43c82db19c62b640c18af301ba2bec11286250c261e9c3108af10dba219c90142259446188430989eb0dbe28dc0c1801d0056089442e86290172487c50546298c42184c36f862503061e9c03283c10c360094b7084dd0d5618a488490f32202197437c8aed159a143420b8fb11dfa040c99246f98cfe0b3232ec18314e62bfa314c6d114510896310861313d61b7c51b8183044a5b8452684c30c521b4457f8aeb153e509c4038353131e259a314c5c3030618a457f8aeb153e29cca1388071c2118a60c18a2f0b8615ac2f58967232e19744fd42258c26189431486f913d628dc015801d0172188430986df0b86060c032802d0c520094261827f1e32575438e822523960e0c12d8a5f03360a8c60885eb12d2258490289e493e71f6483d49e5830628bc4f98d0713c9282e7c290d7046a09fc83e49eb946e01941e295d110f2282c4f58a03830628ba4f5c443262e283a438c5f721e11fce032871589ce21c233ecde90a0b0ed45a242db830619f457941838306141403288b11445060e282818305b61fcc501871519c627aa3f9ca3d146e14140c182db00ca18943148613109a519c3828811295e0d6450189fb283a534c4f9966d13d51c562b683650e2a31444ea882f0dd23ed43f984c301763b2c2f8418383062792458c5cf29f91c96400928a8a0b188430986df0a091bbe1a781808a0b0b6c50182db0a0a22c42618a79003a297c18d8e09030601940128a8909c6025454581f50e4a0f0496e86ef1dd642ec8658a9b882e282a392c5cf29da17dc3924a8b94f24b749d44a898a0a29e416d88b127e200743098a5f1c120f0401686290056009427c86a926e207cc78c95d5194e4b74431907c94f3175467f496da8660682377c355069e2a8a282c01d03060b6ca05896d063600940328b070baa38242f083c1078a1414016802b03421bbc0768a792baa0cec62c8341286606144318a8a94f3060c16d81a100ca061418d82db00ca1784431852b14ee07d41c28dcf0fe925b65838e0900ca0f0453c81a10dde06144b64a798c42184c36f8b07003a00b401580252baa316452688630fd741f48308699847a3f2a16dc27f033e019400e802d0c5200ac0128a7905b602e478c95d5252a1e1c0eb81931ad10b6e53c80650bc20f1431086250a0a175467f8a9b10a230342ea815f0d321ffc54d885114f233fc0cf81830c52064c0b883b3075e075c3f582bb050e0d044f5808b05b62a2457b8afc85b7022c54482db15f91fae03285e10fd61f9cb314a9b95360dcca164a9b94f2175467f80650bc20f1431086250a0a2a6c606c81701d92a6e94a806494f3188430986e510f21b7a0c1c19103051be68ea8fb4830706740c181032cfa0f0471c8065078a188430986f90baa33fc24484e10dbd1be60c186210c261b9437c88b191623ed413182571e31297e0d98c591b7d1be603285e11c261be427c94671ad1060e032940b0baa1784282861302da060c7da96e10e1e4e820c1c0650bc2384c1e08e390322502c0ce819b063a14141e280ed0ffe05b40b885d50c52130c270847d181a35447048a5f0a56089405d89eb140638240c1954f1535060e70481832a9e2a5a0c1d42712ca456c0c189fa94bf066c1e08e392796280c754808b14be29bc53c85610b7e471a754ca8915fa2bec753c35525653826514827b14052a2e828904720d641f41618a8b169129de7048a77203208ac83e4d51863a01942c2819d0bc2384c312802d05560a84526886324f6499cae04c0d805a572415b8a4d068225b64318de891db35442f7487980ca1384438c70f1f691eee1b09084820b38e408285d30a06178c0af8811231e05e23dac56b181a50ea2cec0f902061754552939d0b390fc63d0933b057d0b661bf91ce85a325b4983428f9ada0a548fa40e980be03a401a84fb022e21c443c889711a6017c47880c3051e254416c83f103850a3e47688d30f6a1eec14781c305a1073e184829105720dfc0e790a726753a961bf87cd242134de0dc8d369a8b15842df8d449d3325a44b08967232e25948da94089aaf0c246ab4ae7a26e5b1405d86e915ce2ffa527c2bf03f65122033c8010ace13ec179940513ae293c8eb930500ce198c07480eb02aa5a14aaf4e3d86a20d325e5c36b17964c72714d1cf05220c2492c4e278e5a4ce2459c5c306a222ca66dc31b19b50f6699e83d89c4b3e4c0c590b69c370f0402990ea9bdf084c3d249d1931644d44e88785240a37bc84e4e0da97656024cdc3ed099615a408a899b2a45382653b821d046e40f26f4d5091bd23fac1158fbc9bd3088c11e903c9bbb17dc7d14dd79bae3c041208f8a9baf08f411d8f029b930874782850d1e65367e11a82291f2e14348064d89a0da) (ReplayFast.packedGroup 6 0x103c32d832c958318cc20b9284957b1df43b24ab989ee42b255bc113050e523a558c80117d22a9a555ca950bce2172554c355245d2a8e2bc87a305760afc3548524839f0c243e181ce95434b6488741cf85220aec15c8055039d2a6e54a8bab144a2a6a14fd1b5053d2a4e0d881ab02060c7415b4a25833a2a4c5db819516de28945138b1b0a46110c5da8b3300ce585c5a44a9396ba2a4c54fc19d16352a4e5b78bb7176a148c2218a930de7171c1a886f295372a545d58bb516de2edc5d9819d163606545998a97a65e27442214a95833e2eaa549c19516652a2e7b38f471d9a08dca8e8f769513290c1374a798636219a174c10307e20ba44fa4a75a4962d22539d3a300391a06021868094df25243fc4a6b869e4a1a10dc08314d6087410d8de694d738cc1118de2924706545384321abae248c1108321217529a65f583531849298e6b883531a1105be027816f23264cca52fca5d1e8208747954a5d846a08a48024a4d9a8e2f9a520ca4d148208d410e8ec2949b297411a822914992976783821d1e5a04dc7824a4da00e04dc7cb4a419d8a08a476a4a3fa1261f648654a3d8456402a517ca2f147e08d411b8f7b1f06143478548419b5228f4aeb8841043e3e642869026947f32ac1208e8a947b367c6e48e8a946f038c19f95c8945f575c42082391f4e42ec28690d482ef05dcb284a29a1863f3c11990569447055c5e5459d8d82186a00ec01d0b39073e00e81ce942f00747524a0f803a37ba3d2c01d0f490dee00e837a819f00740674163803a058a066c01d019927d600e89f4811f007404743cf803a0f3a416c01d1059282e00e8cda940700746034849803a21224a3c01d128d0ff600e83fc83ab00740ea49fb803a53ea064c01d0191116e00e845a8c73007431c44ff803a13fa4f9c01d277527ae00e93b093cb00746704713803a1c4a4d9c01d17c90c7e00e831e93270074733498f803a3632350c01d0d41252600e9200927700748754939803a4e32496c01d1c0123b600e8a748a67007429948ab803a4452093c01d024d1d2600e8748912b007499a4879803a4dd23d5c01d0f5521c600e8d1a904b007469a47f3803a484a3eac01d1f551df600e960083a300740e84715803a3702388c01d10491be600e8ad68dbb00749fc46d3803a264a358c01d23a503de00e80f68d5700748fd465d803a4892315c01d23e5076e00e81da8c5300748b34625803a4512311c01d2291188600e877c8c370074315402f803a00ba2e2c43d0b8a0f2449c4613a0ea27cc82743c18d620f0411e82411e290c463098fd106224162309c613045e08f483a46139fc608dc7e2452fa0ea41641208f4c8a573f5c7f482371f9113be0d9824b1b7d138e8d08b6c89a744bc3df886688af16143fc44239c764a7c6e643ef8a86154c3fb43c5803a2e8c36f86230d6a4eea1e1cc7b18350c2e1858fd91e3609047f5430b87860c2c86b43c3847a08ec7c243c19fbe08ec7be42ef982e0bba1c7cb490da61b4465e432bac1233d43688cf685df32143698c6c85b71f5449682db099e2e2a16dc92d170d0b362a38557086a11dc21b42258b8622ec13d852f0301063e3e581ad03620e3c09682ee83072044b5540dd8fda2182032c1af03565222016c5a5296d00ae00e81af28b100962b6811506c20bcc1f7813c803b0074671802b01ba0f0471c88950341007606e83c11c72037444a802d005603740c1886728f203740c183c1003a186c30980250aee025435f86ab09f243dc8768a9b1df500b601580dd00ca29a444a81a101ae03742e88065005629a444a81a126c60564a3c85490bc20f0c0c7922d070a14aa015c02b01ba2254511402b940603741e08e39032600ac0778a3e80570374a3c8a3703260b344b48961140615ac1e0801d005a00ac0128a6d0f0a446411282db14ba3b3c53142db81de280a166ca372876280a112c353132d037606e8423146d037603280dd059a067400e80250b9e24ec04a86130c360f140c186ab044a18943d383c1220a3bfc87a90db082e0d5456842cd81ba019416682db09ce290216dc2cd0c26188416d86dc859b03740c18b07078a0b341959676859b08941ca8183078a217c06e8b070c4a184c3d380651366115c2698acb159a2b4436782cd2dba43541a88a9289a7037458383c5044a0e540c1885f08ae0f04b6e84e3160a2bbc580867f0792134c43890e689c708940c183c109c60d4427786cf242e42ec1e48aec89df18940c186130f4e0f04575865d2179138e0c18a9f154222ac54b44578c26037403289b3044a18940c187a715be18a456e8adb158619fc86783512dba2a52112ca37044a108e1e280dd0c42184c36f8b070c52060c51780dd0bce1e3c002819514dd0f163f980dc844b03740328715044a283c16dc0dd0c42184c36f8b06844b114431281830c261e9c31082250dba0cac16d921f21aa502c3888f828657184c31086dd01ba019400e83c50056138c8988fb504ae098c05c8f1885b7060c55c8ab1155222ac55b422581ba060c03285f509ce3ed4374822505b6216c55c8ab115822aa49958ef31cb50b6e03280dd09ce114431281830c261e9c1e0862121ea43f422b86e52211089627780dd830601941e2822501ba0b6c1958abd15722ac4555878f03322aa4ae8822506562af40c18ab915621e3c16d8aab0c4a)))) (q (q (ReplayFast.packedGroup 6 0x21ac45540a582ea0292262c2f92901116e1aa88ba88971c3422543fd87fa27ea206c553136507560d681d485cf13145ff406780ce0b9c2e791bd032a015c2f3840d17222cdc5c18005022a15c45dc88b12d7a2e745a683ed08b616542c994c888b7176c3dc892b280510360ce8b1e853f065459b4067881a173c14f82e7237a1f4422d857f116206540ce806716122cb42b883ed0ac6021c591456393ae13ec6444067881a173c14f82e7237a1f4422d857f116206740338b1507da021c58591d70b2a148c91885630885019e20685cf053e4c0c26182e7237a1f4422d857f11625ae403340878f86148c18484430fee021c3fd40678b8a28445098b4300ce32222e2c5c90a46110c86687850b8910362e7829f05ce46f43e8845b0afe22c40ca819d00ae2cac5898b870ae20fb4b5c8b4123ae16544eb429f85ce1bcc4dc84e70b9e46f402b84d9134e0d942e6958f081a043c3c2817902a22e3c5cd829f16bd1bce50387b9134e0d942e682e7032a067402b85e712c6110c5a586f316be0dfc1aa90b6940f015c4d383650b9a200497889cf232e28165538b8e934f1734313c1951669173617385cf237a06540ce80570bce1eb44b182f9152e2cac59495a90886103454e862685cf015c42b85cd05ce06544d38801154e0d544e18961140a1eb42f3819d12c646245bb932c940b200455389bd236a5604b0b8b4a934f215c0ca8c550b99252e59b8005177114de1aa91a885cf06540ce85cd10ae015c54e89a716be281402b88570b9a067454e89a70a7614dc0ab89bd120a281c1a895ad1296313c57582e7181209e43c286c905e20a1c10782bb14ab05c478c4a0790ae2ee2502c05710ae17340ce8a9d166a269e2f380050f5a189c52a8bc10b920d44ada8ab31de9189e2f3800505f2189cb478b368c4f0be42f380051896189c95689a693630d44af846278f5a26c497945cd833a065402b85cd0886215c3138c6b18da2f14479c3552311189e02b85cd0886189c1b28aa91721189e02b8857171d173642b8057171e06740ca885700ae179c2e68c6d14aa565c89a45cd8b9a04340ce81950aea172c02b8627178a0be4706968f186231041bf8787182a473a313c19d032a215c02b85e713a2258a2e6c85700ae065426c810f033a172c2f3909d02f21e140af85cd171e44d44b145cdab7231ac3d68c6d178a310417c83512901116e0ca8057033a2e045948b11140e281450485230886019c3798b3f0d422d4a02bc19500ae067c22d8b7524e62dc45b986270b9a2c9c47984430aea2634b598b5112ef585c59e48f3833e116c593805716ea49cc5b88b731002189c3c79329167a585c4bb8b268d570c14848445b832a1aac93988f3177220041aa8a2b0c4e2cd4a908b4b060a585c5af86f324ba0b9c22187a9050e07242ba805b021e2a9422d48f38d56189c02b927305f21eb40ca88f323ba2cdc400923b234e2c94b0b8b2291e70d541a78b612c2e3382355c1950c4e015c9398bbb177a0d5459c82f92c322d8c4799617169d189e0ce927300ae067c3138b21163e2c740ca86ab0f0a21263c7958f08851aae58f835510022c74584836513164a9cad990c5139e163c5858905232e207cb0b8221066a2c32313c19d161d006e00b801a87b3020c1ec821d045639121ecce33044239fa00dc01b00320f62194c329065e410a306c6190c1a0a04a464615a9121d640d944ef8e12188a276c3d50d56236202bd20b0a8e13b442989b90b9a59fc9398d690c4e015c05b86150c1e0f9a02bc4ef1d66015cb3e91d089df16d423784ef1085189e6b484ed0b9a214c4dc920b0a8e150493985df232a308430ac171109206c430a862719f9212638682810ed221243b54d8d80ee00ba6b4c4ed0b9a59fc42989b92416151c2a085df121630840b68281035635a438687689ad31b6c8c988ed0efa20fc3b54c21984212226a8c1712a29167e0e3915f0c1e167a69ac2911a69351e1a095189a6b0dfc9a8495b9a6a256c5b94d3586aa0d4c5a84d239a36378c690cded046e379a68dcd1b045e08f47224d1b9cfe08cc7194227a276020c73f82271bcd341e8af80ec99ff03248c74bf19bf637f440c8df897cb16c42d78be517e239e267bc005172533d659c8ce384ee2eea670cbbd17722cdc4348b4c98f731ec8394717a64a1c5c04a4cdb821603ec0174c7b847a3f0a62cc0fb021600aa60bca2f088530367be82371e95301e359809d04212f9e04f8073005d232e03088cb2af12f967578ead0b75053e2a0814e889f1db422787648b3b19942ce49c99392207c397873324d127264e189c912c2246c3ef8735074d2f2e1488307056d115e3e18456960f018c7d74b058bc61af49c04b018cba2bfe95c88ec95fb110c5b283c916cd1cfe39f875110911aae98a86aa89a313445b64af395f62bcc2714afb96da13545b74af395e62bdcb6288a51a452bde5778b6e95e72eac69096c515dd2bc632e911a89af2ca426b8b3295df2db42678b6895db09ec599429f900e172414f89bd1295134e26993b495d70d747744adf92de16d4a334add8b8e239a53dc56b14f528f656e8a3d20ce087481a4a3d846e28f256ed0b1204a08848294adb8432059427f4ad98c9e239256bce8f1b6e08d47284ad18ece1da43528860959b19cc30d4acba0a63d9c10f90249587218422a432d8c66) (q (ReplayFast.packedGroup 6 0x3a2207ac54b0a8207d40f98434801710144b984231b9a38ec25a8043123e24944be88a11b9a03d4079800b01be38ac1518e2d1b0207ec0f08e432aaa37da4b9c973064645424b9cc8f108221de10e808290831164b21463f9b4e20646da44598b66168431f817908b213a427581ab0b62141c2a6805108fa21040fd864903f2078c0fa86a907b2028c2ce8b2f04be212c43b48d7829e39fc71986d71d0a1c9c58d48779d621dba420c45908fa01440d585090a96150421a81f307b2028c661802e8c7f16bc2d0863f02e2123a3b7c8671d723a3c11b8e508c7f0aa415782b508b206ac283854b0a8211f431f84350dba599435d866d8a86020a31fc45908fa13ac0f9854318250a2e2a6854f05d636d46d18da11b2e0a2c6d845438a86369c10e8d9c8a8708a410f8e3288b3152c2a0843103f610ba01dc6e3050600ea198c23520a900fe22c8230807700fc01d86bb14961b9432786430c96066c19893fd2a250cc635d86e50c9e192c32182bf1ab606bc1068ac7042601240174289839a290a01fc03f0a860ecca8a403fab0600ee2a18b05291200fc1588543160a5224327866d160a150ca44803f056a0aac1988a5f051200ec37181b70e422b04794864f00ca351c3b786290ba6292452587a71af21f443528ab30cb618cc3418a1d12fe29044be81e10c7e35a23b7c6e30076150c5829489007e0ad4b3e82ab0662297c0cf8193033611541d788591a6e498c1938a4d2b4a290201dc03b0dc50cb635f93ad05b500ee582854308aa0cc4582803f0a86522415a82ab046a0ac46c98a5f05123e5c06f803b075e21648058aeb064e0b0c285832c86630a245828543291200fc15a82ab072a3cbc80490332036370401d80df0dc61c8442c8aeb0a1603cc94b827c85132c142a19489007e0ad4b3e82ab033e064c0cd876f1082363410e8f0926d2037c22a9169075e351c3718d3724c621643a882c3066229345598289026e196c43b8ec711a20784ab88d6890831dbc5828543291200fc1558f410dc6150c582803f0ede3d140cf81930336367ca4482b1065e0ad432780650dca2bac35a85d30f0e2934520804b2b4a18a23b7c543160a522401f82b50452087c7ce8d1120c24d2c01d90490dc621641558aeb12e6142c06f82c306620cb63b78288807f1b8c58285432912583489588411ade115401f87570ea21d044c28a5d046a235c815832d205d297601f900f20220cb480a4985807e08a410f88d720ba0cb482c497394ba410410f901a9083150c5828455108205cc0b58b050a8652241578ac1055236346d4864f1b360e541d787510e8234dc5598d470dca0b0c4c28d9d12e521062a18b05291258348958841088537067cc821f1f39367e42c84549adf3d2410f8235204d086e10d8d6e9b2708d411490069b1b297c7ab49858fb21e644c282fc9ad335a478e4d799e9208747994d479a8e3cea559cf3715663db26b4cf1f043a3c826a3cf51043a3dc269bcacb04363d1a693cdf11be616ea22ccd9d045e364a196c4590659235e81488d720ad24a64948e771cea25ca636ce211c9608747434c539be208bc7284543862a150c371461d8a9a154c62745438a861874ac195ce8c3b314c3a083b50a860ebc63680510c39314e629942b22f5314e2a18d27151e314c02895390c4a0a1467ec1750d6e1ae467e8e8f1d2625ca67ed5d919c303b4041821d1ca1314e2a195ce9253205c4b98e41043a385a40bc083043a38fa2a1c64b0dca1ad435d8543076a05bc02883af0c3b108413945438c961b942a180910a061adc35c86bb0dc60a14aed80ec8a871adc35c86e310b2141407685430aa64082282c5410a9a408210dc235043a3cc20b7c16f19fa338428283b5291231b449484830c3a1d4442a916904360ebc0b88343016a02dc70e8297005e15142a3861983b219ca10dd4891252186430b821b18a6205c0b6919282df1414670885918da192c1da821b2912314c3d38aeb0ef212140b783b3293133f61da850519c231b410d8c5319fa192c69b86e50ba625ca69bc10f1a6d33f61da8cfc9a6f192c36c8593062a0ada67ec16d291133862828c6d076a522410d8c530c9605b4627cc4f274131b61da948918d70eccae74c55839609ba627c4850dc5088e27a8222989b32341a98c4c98973f6c7bb823b21610bee35f931905b501fe20b92b5007201fa126c2c705f60932620c043065927ee85a89fb211d30867bf87d91f053026664840d0ff12f9e26182db214a1afa5e2c49128912f0659684cf16612a562f38a94965f153c2a585091b191a760af93e30b75088e16d869d044608ac11e8fb8844740e41118fde96573df41149038960b0a0c3714aeb94964b6a560cf2d1e8608747af4ab3843a3d32554c22b1f0929be0138019017128468308d791ea9283e0b88dbe9313131c958492786c60e944898919236a477ca4291b089cb1a8c27247498ada481c557471780d21c5a25cc84d0f7e173c2bf93030e921fea1fed4670b6a213438589890972249c1fe4a07909e4e024d8c35b136127ee3ec90ae8b83170459749b393f227a44f8952f142521c66938870934f203c582432d8e520cb245dcd2714dd22ae0d78a0e8c1b1874306488f80722b023fbc37f1c511bce3c08d46835b06b45f3459d835e16722e6c31b1a6d1716028888e8b2706c43bd861a8ac7) (ReplayFast.packedGroup 6 0x69e07a81a7048a08b404141a783e60e742a6854f03e20bac2d785a10a06002c48580f5091e16cc0d3832f066e0ad416283cd048239bc6c1845d196232f420b966517c90f36281800b121636bc31f966919790e7607a8c8e866f368c1208e58865f39541208da0834f37e41208d9681eb03d40d342e384a62cba0d3c1710516020c0fa81f10a06002c48581f3029e0b8c7518e631bb6395c7568d8f082e04dc0d3832f17c10b8e11581a6851701440d58245014609240f98b2e834f07d40f885030016242c2a6854f1cb239bc72a8e7903e607748888d830dae0bac6fc8417058a2f5207ac5b30b62578a005c00b03e2002c07a81f703f2077c70f839d034d03d6157800b8016016428186550356152c2a082e301ea337c0fa81f31c3e141c2a5854d045a020c124824b165e19cc10b861a845b180c73f822d1b4d03d6171800b00b2140c89581ab0b5e14242d083d10a8603d41058429011a1234051802e81eb002c2a183d1066e0b8c07a80590a0644ac32a81ab0b66141c2a6952b05161aa4353859d079a2694777876f11ae028c896835306aa2cbc42f825f0f5633721e8c2e3073b002c2818a650a9615342a1839d28a20f444cf433785c6140c005912b0caa06ac283854b0a9a0cdc2a18423073a51444c78f3d0ce5108e0058423066e150c21a854f0f1203d402c8503225619540d585070a1215040d38479014600bc229808d05161a9c2ce8eef11ae20647228ddb1b1e37d409b8b1a866f002c07a85030caa141c2a5854d0a82337c0f981f5076a387c19b80010f4e12d2211c00b01ea140c2a58541056a0aa42118cdf2cca07cc1da8e1f000212d622c88191d7111666da82411d6d108e2a6800b05c60164281912b035616bc28385090a9616842a183cd041610a4046802f01461234a28898f07a319cc3a08ad6879b002c21a854d0a9e0b8c15482eb056a03d4353839d1dde2fc41e686d110321b845a443cd88463912171c0f50a06002c895854b0a8207740f181e11c3e10dc23b81a707a20ad431f8db281eb03d4171828b8016140ca9582b10caa141c15a839d05561a9c0fa85430b3a235c1e6828b1c890f3611b842285c703d400580590a0644ac0d582b508b103d607a81f90016016407a8503225606ac157845881eb03d417184b4834f0f440d383cc89e3153caf742e381ea140c00585b30b420aa434782e2873b152c28185410016337c2a18695133d0b8e28480f505c60a4400580590a9a153c4d2839d1e1a4a0c12f933e873b07d41ec42e381ea0aa42a7800b0a0613c4a959147084e142428382a10caa153477881e30d4e1a540fa843505c6150c4cf83390b3a4ed446b8df50ee60e746a0477395560eda2a1c50301060f64532854285c737dc6c08c2517ba4b4416382e306e638da21ac4351c5913c607a84b58552002c02c8503225606ac22c44359cb2140c11b843514ca398a22cc5b30a1216842a08179154a11e4229802e85c732b417b8bfa825f096478c40f585c609e400580590a0644ac0d585090a9a150407a83d907a2108c11b8e591caa369c23c80a31cea00bc399812f08a61a9c0f18b49058a37e207ac00b0a9a3bc417182790a0644ac32a854b0a9e150453284770a86020c4cf8695086e07841758673086a03d447244359cb208d46d140f58e82366407a4423801609e402c8503225619540d585070a1215342a08e631cae0f641e88db308f2028c017812f08a61a9c0f1859d1bf637d466c42e38016140c2a5854d0a9e15042118ef1086a337cb3281dd1cc6395c68182eb05c637ea21ac00b084610142818e4d1c5a38ac722877314ca150c041899f0cb21a5472187d90c621a1c4d087948847108c72c8e2d048259940f98e1f1b45108e281800b2256152c2a6854f0a823bc4145966503e6077470f843705d613a407a82411d1e0ed4b1840f59b6a36846d880f51b2d0b8e1628cd28517002c36480590a0644ac32a81ab0a0e14242a6854107b20f446ce8479014638fc017812f08a61a9c0f1859d2b0e1fc472440f5858a1f64669400b81ea002a0d3cdb3046e3672005c54d0a82002c15782b505c61fe42a5842f086a069c2a18083055211640dc81e105160f44211899e87a30f445fa8e3287a308d41208e4485c7069c2a1808300160aa415a82af00aa11640d585070a9615342a7854103f619242ce8431096a3bc40f1924f0d4e1b742a180830b6215341e8876f032a17dc42182e3042e2cba171c543010616cc2d8825f05c629c471b8a8b046a39aa1e8c5af0a12067c27a80cf26d5069e0b8800b88b216cc2d8854b0a9a153c2a0800b05560ac40d383d1086a451c2788c8f108207d4041834b07b238b471581e30d5200ec6c0832f05d62fac77c8bde8c0708ac1148db289e30f442a0854b086a069c0fa8e3287a3002c1e881f30ca611640d5854b0a9a15040fd81e1085e13c4339899f0106150c8a1827087a3069c0f98e331c8a0f6412088411b39069e00582ab07a2180c04188770356450c0d3821d03f607846e88e6f1cf239546e18df900860eec06f809d1b76555a43bc603010609e42a146038b6616844208178884713c433943d187a211642a58541086a10c42118841079a12d411b8db2896b1d4ca8e44238a82152c218843507a209e40d588771b4e0f6430185c52a75002e07a800b191e21040418e4d043a))) (q (ReplayFast.packedGroup 6 0xa445e581e11869042607e82d3024a170c59a8a2b2802393c081830716be05445e581c50ff903f654e83650ffa48243c2835514f62cd207ac6eb015f02bc0c88b0b06c652c4169856119122c72057c0af01ea064458e40f58b86585c99b8191161902be5b587d10582170c400800d03222c344ef835106be040429191a317d2110c3c5879313821584887921912ca1edc8da882f0d5e256447d82fe80230424221400d815e004451d80f5001a0eec07e8a2d0a46110c2df8561221e511ca00896713e227e434595450ff903f607a80ef015d004607a80af002203bc5164011815e03d400689db07760efc00889f9146a170c04586d3141a289c2e086cf09aa117a008c0f50022280405784fd077e28d40ab85d70b86236c403896512a64c1c45a96ac8023066c006ca35002227c40068a3b015e03d44f1856d0bae13f41de93071c2a25944fc8521145a3b945008355120100460068a3b015e03d44f1856d09fa0efc51a85c3260e259446d828a801b02bc4f1810d142603f405d800d2c52283497f9137144e2a04504400d93c60434008800d01fa030c44d8911017603d405785e70bae182430283bb09fa0efc4b289670a7624d44fc8a350b8620044a9817d0a7a1ba437b8721011628345f389ae81fb03d4057869f13e2276c27e83bd01fa069c3d68a2d029e259491c853b1402075c4fc414f815e15b40a741a7822a15b42eb88a712a227544b2882b0b1a530207ec0f5015e15b42eb84fd077a03f44b2814fa60e28d2086c0f5015e043429d89f9029e02ec34f89f1034e1ba43788bfd144d0436057856d12ca04342f884cb1411069e07a80af0d3e27c408a856d0bae13f41de83bf127a57a44a884a314021eb42678a2d2862289a0a7c0af01ea15b42eb84fd077a0efc4cd8a09021a24f407e84aa821b03d408a80af0ada276c45489652c52443c2f88a0d1aca110a07ec11522b625444148bfe81eb02bc27e83bd077e27a407a8a13029e280451a85c301fa28ec40089d3144e069c4fc810d13c615b455789d712ca259c4f8893d232e494c05d92c72a6212ac5068a090dd20d544e086c918ed069e0d3810d13c5069e0a78a01146a0d4407e8a3b06be200405789e92582547c4f895f9145904360c889e881fb27a407e819113c503f651a814f140203d450989e9015e0ef41df8aaf12ca24f407e8a27099e128c25286e901764f444ee89f9283a27c207ec14f140228d40578aaf12d248144b391970d16259449e856d0b8603d450989e913b60eec1de83bf034e02ec96384a52a6228342618a09045a1e1466b91cd088627e474e88d9021a044c07e892c845b02bc1dd911d0a3e28b497e8442834f053c5008a35015e2abc4b289e9034e27e4a0e8c7d13e1069e05785d709fa0ef452c9253145a14844f8414f832627a207ac9e901ea064c50040f593d222f451a8a3b092627a405784fd077a06444f1856d01ea275c1af89b281eb02bc0c889e30ada28eca58943313e102be510814f146a069c5138a21015e280407a8a3b06ca06744f1811508b503d60578a0101ea28b451089db033a213c4f18ee713f2588417882f31c0e308c4f841a781ea28b451080af1402276c0338a3b063612e207aca2101ea289c02b8195141a00144f440f5845a1ec44f881a7147603d44f180af140228d4510819513d259ec145d24b13f108b6510814f045a02bc5008a3501ea278c17c83bb0aca110c2b98a2113b613f41de85dd022a00142fb853f294a2834440867f1d3a2822116ca21015e280451a80f513c60be41dd8565088615cc27e83bd137206544f485dd022a0014a528a0d0cfe13a450441a7815e280407a89e3146a288454b814f832a27a207ac19d144102be0cf8a2080ff454407a82e3015e09fc03f40af8c9e002c2d7854b08fa17143ad926f28d901fe14582e301ea193c0ee81f503e207cc057854d0a9e069c15582eb045a01fc07a81dd00a207c40f980af029e0bb203fc0510a06002c48581ab0a1216842a085f91bbe1b8c427819508a202d44918393005e37546c28e5d1d2a3a5c02e813700fd0bb6281800b121606ac28481a1198a2cbc98a86e2845b141c28187590a0a1e9a0d3c0f5051607c405785030016242c283850905760a8411681f10a9a07742a782ed03e602bc2d7854b04a612ec03b86f9034d0b8e0578c8e851702bc07a81f30c9e06ac2d985b10a0e152c2a685a102f201440fa81dd05c619cc4cf861b06960aac14542e38b6616c4125926f069202d4171428b8b4202bc2d9817901ea077402881f30a06002c48581ab0b5e152c97086b504a62cbc2608aa5034e08b63ac8d5c834f140c005890b09e645547508dd90a1a3aaa057c17101ea077402a81f3035608b40578257035603d40f9805503ba08b405782530a9a03d40ee854f035601540d3822d010607c415482eb0b62212c145827f0b6614242a7893914e10a2e2a5854d0a9e150473582291b5502be2d985af015d08b60ee81f50a9615344cf824b0ce5069e15485b30b6256ec57040f581ea0aa40d340af815e2cba0d3c5b30b4205e4281800b121603d41558323034e08ac1458082838b194c50b41a781ea140c005890b05520aac6bf40f5834e395c2d080f50b6639fc116808302f209146fd81f11cc60ad422c82c50496092475a8dc70cc2018c0e288cd22d61b9c12383271d35) (q (ReplayFast.packedGroup 6 0x5645b68afb10ce17044b39197103a1e143c78443021e45949d984f921f511662e794ec88a706741ef4441964e4c445b8443d82b224ea21ac3872829108e50a95a31791107605b80b503a9104e42b83df832a015c2f3812917a6019c67a8b9287831d843ac83c087a33ea486d95fb217d0f36872822b206d0f16b3e887a847b3a3c6f8823d1d7108c61188762877f2dc41aa8bb8877b05d4b5f43bb9afa03bc646439f9872334a1cec1af042a2bc21c7c149057d0d2e0778b2c866f08f47ee8fe11f1a591c7684335a1ae432485f8f932c8e3bb2199c47909590cbe1aa8b828657425c85482411ec908fe625823f048208f4789423f847e3f32191c23b1b6d0bbe20b898711121e7a176d0cb1abe42ea171c32b071e0d9c17742838356194c2994231849637a20bec84f04620a0c0be82e30d620c6c427857f0d250b8e407841c8463173c141817d04621e6c3d091d4846308c41718b451b7e028c42787bf258a4d9c50342e3909e15fc14187bf05c60ac43fd42e38506194c427817d05c608c43cd87150bc6185c40789a713e616dc2ce80ed1e310b8e1188283109e141c1ef82e30c8a16741ec42e38506213c3df857f0ff60ac442783df04622d142d8826124b50a2e0948115022e2c8a118c84f0afe1efca9487d3078900fe01f8231046a08ec6f1428386364efa10fc6c10d6a2d120bec195033e27fc519852303060674094844313ce05f44fb41d786a2201c1ae81570252476c45a8905066a59ec2e58523176617d402b967f17362e3c26c85c9087a11046d28281043e38c20bed1db188658820a8c151032a05f40eb884f05060d4485b835d13ce264a141ca331325075e0ca85e703ae2cdc5de835d00ce14ec63c8a9a83af05440ca85e703ae2ce40338a9b06be08b62918c1883af05f4094880706a2055c1ae91db116a24141998287199e58820bec12902a206541ca832502fa41340eb8351045a2d3c591806702ae4a1c5128e272be108b61a882f30636423a0ebcb4d166e4b8c5de417d82a2065442792e7098605f4519831b0e2105f64278351136242dc1ae8b2282a304a40a8817d05e658620bec2f3032a173c59b8b3506a21ec44df8bf882a304a40a88b4d169659ec0ca8b2282a304a40ca8151166e2cd41a882f902fa24c459981d70f0a272435541d7ab1e110c3c78305212905f659b8351072a2ce41af806710be42da0a8c395025205f40a8806700ae338c5c9417d825224c40a8c34f02a24f1c5dc4151a3b6456c489835d2cf65a8c5d94129963e05f459081a7161e065c58e812b161a201c1a8812916320654584835d02ae0e7c58581c9060a0e34b1e8ab705c904ae0cb81a7161e05f4590838702560654a0a8b0903ae092c1c18b0b02360d840a841d7834e2c3c58f812b02fa2c840ca8b0902be0e1c2e781c5163609ec1aa88110bc6414c71983610b7634d4585412b834e2c3c0be8b21070e071458d8b1f032e2c6443381a109a604ac11641c5832e2c740e285e702fa2c8438681a7161e2c7ca1d812912d22c344b095d30706151c3d48b0b05ea1ed4a32878529f2110a0e2c1971632015c0ca89628253069c5878b1f06a2201c0cb8b1d13c2179c077943b1dbe2c244b887850f1e056448d84432b16174c536810f161622340948e1a832f069c0be8b21038a065c9e681a0832f075c5858b1b163e069c58781c51632170c0be8b210f7e0a0c586880706a20d6c8f3915b23d22c241c88197162a133c944896712e2465c48d8821247e1e141788ef115710a0e58d8b1f034e2c3c0e28b1902fa2c843df83870505075e58d8b1f034e2c3c0e28b1902fa2c843df838d03ae2c34141c4d311d208b637481211629075e0d38b0f038a2c6c58f8b19100e0d442918ca1088507160be8b2125262c340d38b0f032a2c240ab835d163e201c4f085231326110c58585c7222e22d40e28b1b0bea015c58a87e5162507160d38b0f27562c7a0d3c1d702fa2c841be8b1f13c2067c58c80ef163a1efc7728851216621145868533163616943ff83531942191c221417d81fa2c3c0d38b0902fa08b20d3c0fd03262c3a0bec0fd161e2c7c0d38353161a0dcc04580ef16262c7439d817d163625942e041a781fa2c3c58f81a70daa1b445898b1b00ae2c640e2819301162c220e2c0fd161e075c58f81a70da22c6c36a8b1300ae2c64ac48b0c834f069c4de81c5161a03f4587853b03af064c58441c5834e071458a81d705162c6458f85c3138e477c4de91b501fa2c3c40093070bde14b42b4882b16221ba4b62803b29fe0a0c272428b81fa067c58741d781fa2c3c58e81d7045b067c58c41d7938e477ca1d8b1e838b03f458781a7138e477c4de91b5163e071458e819f28762c620e2c0fd161e0dcc58f880113c21cec58d81d7151a2c2a0d3cb1f10022704654881f034e2c6207ecb1f015e2c640338b1b01fa2c241b283550da209ec9538b1d0a46110c2e38aad1951069e2e38b7682fb278429d9331161a1a845854151872a2c2458f8b1d034203bc22d896300ae2c6a0a7c27b14d50426291841281fb03f40ca8b1881fb02bc58f40f580d200ba057c0af01ea0d5407e85c302120d94a0091a515621e14b1b844323722d040458b3a82132c8c1b194b105a615846448b3481fb0424189858501fa2fa409281030a464dec22183551302293a086c12526f6) (ReplayFast.packedGroup 6 0x2dc429184430ac2032c3df8b3d13fe4c1c4b2915b021a0c742c2810303220fc45939373194e2d42086cb6d01522dc429184430ac24c1c4b5899912d248144b391970d1613ec06587bf0b86175c59e8129022e04340738d610276144409c878505e20f1c03c92ed193e2d942718b6f0812105c49582c90da2208c39b8c510dd22c9c8f78d3316a104365b680a916e2148c2218561260e259c8cb80cb021a2d44096881f0da22dbc52c81a0825b2dc40868b5101961efc4ff87850b9a51ca086c5230886158440389970f0a032c64f8ca116dd02a65b685c30bae2cf41ed856b01522d44a1d899712ca259c4b487850f1e24d44b092050886174cb1b852722ca223409483c716ca02c493b931325a610642c88e7308c211e45b340a982be032c4088b6d167a178ca1d896912c2117c09481a1223250d41c48785088653e428185d30a62151c2a480a923dd032e06584430a462dc422f812c8197059c5b685610b7e2dd40868b3d288e2c9c0c8812d0636059c5b6856116ea16fc0868b3d288e2c9c0ac8cbb16a22dcca5883590f72443c4b291b526861ba4065810b039e2d9c0948815100225a427d85db022e24ac4b38935031206ec5b4840711ea168c21d81628377043459e8b7502ce2db42b0812d0b7e511c5938b7329620d6465d8b51221e259c49a89690f7213ec2ed8129022e24ac4b291b52686056440a86e90196062499385490216156c1f881cf16ce465c24b8345093a0fb4250816316ca05d492192bd0cf61b941558dd68313056408581cf16ce0fac09682df02ce27fc0c480d716d2125c24e83ed16ca16040b185a10aba34944a486b10375058e085888d01622b12065c9ff02c6032c0688cc519b604420b1c15913fe058c27f8b6904262a141a2410d82ce043409683df034104360b38b6d0b7e043422e8b50821b040c086837188be2dc20b3cb73087a10bc4588b6f0afe059c59e819506e1059e21b8443087a10bc4588b6f07ae2d9c36785c916ea20044ff8195164e06740b38785103a26f429d86a116a110de291843c885f2da4644857f07ae2d9c2e78b7509f62dcc1a2819510ae067459391bd02522d942b383ed2462021c59e43d780ae0f5c1a28b6887af015c5b784df033a04a4096857f16e606541eb8b2706e22cf421b928d116a465c6448b7516e620042e3842f103a1e140b3443796ea0d646ab8a1487af015c1a28b69087a15fc0ca8b2702ae2d445b78371167a0f5c18482d904b6582a1ebc15716a2015c1a28b690fee4dfa1b8c19d02522c9c5ba880123ae0db4982859501760dc4573914b16ca0fac2b8923086e32c9c5ba91d70b32163c99889bd128a24cc45492e316a2067409481150b9e20045b386cf103a1e14a7c84430ace0dc42338ce70a210dc62218567078e143457e893702710d161a28b7516de1bc42498b7310022db457785c30bde0dc44e989650176127c49e91b5151a538459e8359086e165c593434596de2dd421e83d7032a06741a28b2687af148c2218493032a0f5a1a2c129068a34ba21bcb7516e62db42e194011a5d10be5b786d116e50f5e59e8b2716ea2dcc8eb85990b2a163c400930525c62d440af85cf0afe4cc44de9403240a046c3dc89ff16d21bc40ce81290ace47f490e8b6507d612642328b6709d21b44400881d238a1e1433a842f086e0f5c03c840d1da604f2232c9bd132a24cc3678a9908ca08d4ac6443d833a04b21efc9ff2ce610f45b9819516da443c4b38b6b16a2465c0ac810b039e29845b341cf8baa491a0b3c16716a22dcc2e38b75025a0c24593940116da128c42b8b6f0a762f8a0b3c1cf025b04b45ba8b73100204a45b88b2707be2dbc072885f0bce2f4c896898d16ca2d444bb82f706da059a096cb7316e204a42b98b75032a05645b680e507b62184169930712ca259c4b491b5232e258499586e90956110c2e98179025a2cf488c92770f0a19d46a488a2825b05642e9817902520d645b685c313fe04b4b3984a50f0a29b40298938894b2dd440085730f5a1292255cb7316ea2dc42b9930712d225844b291b526561ba44b391970b8620043d6878f094b20743ee86c90cea228a251c57f241d0f7e3e883df0341117e0c8819d164e03bc5b6445d96ea2db4a008191164d101e57d913309a103965b780e516a22dcc5b684071c8e110a203c3db16de03942208b6716a22db45b9856b11b2138c68e43db96e62db407396cf183d03965b98b6d01ca110c97c8b6d16e61f445b7886708ba1e1407284430b8615ac203910e81cb2db4072819101de2c9a072c5d308ba1e140af87d110ce2dbc5b68b730b8615ac4ff8129021e117c59e923d16ea28640d08b650bda04b492988d907b6259407280bb019a22949b78b6888bf170c3d882f70bd24ba45b288d91149117622e84432c6e117a22ec7d110ce11747608ebf16de2db45b985c30ad6128c0738407094a17aa203c96712d23a64345896116ea143c91e83c7167a1ec488c891d0fc21f740948b6505e2101a252cb6f16da2bbc2718af3114a44dc1318257207e420410e90da8947057c5b68dbd2afe2bbc4528b75088a1754991445f88ba04a42b9810f0ba62dbc5b98b6d22ca149c2718b65078e34eca74445d8fa2219c5b9878f08861e1c08785d322ca352427190fb160613e2220cb730b921b3c22887d116a2201c3908441032a))))) (q (q (q (ReplayFast.packedGroup 6 0x358a232d0c10e62415a212d05b21961cac869432186424352200c85b0dbd0a6e0e5829a835b06b40b680e28537569410541d38ea21d04200898e835b081401d82ab055206b437c82050076038c18a81ad05260144327801f075e067c23241ad840a038c01d8473090a0c54155864f076a0ebc0cf8193035a18740e9861f0d6a1adc35d92e11096332466882a110ba1e3401087f92ab254ea0e9c205000e06b6102803b01c60ebc05a80510c9e06c41da87510e821b640e9848b0aa61544a6c898f05320a6c8bd8a89035a09ca0e9c6d90a9a14242838425005e074c4c7448b8076038c1d784730362121c07687810c1a263a10dc21b1595115e02c87550cf2242c04686a9261d086e10d8d3681c7081422b8059007611fc15482a30c9e06c41da8aa5033e53b40bc8629075e501c0718465054218443a08c5488cb0a540ed95cd0db21f0c3e5885c88af0814154803b076a175455294ed118e05e41d794070eae038c56c861129ce0a82102c3b508ae05bca448dbf0d76119401d864b2616164c42c926b0ba246020b7c45702de05b4102803b0c9611cc35d917b0dbe164c1a0855510b23c44935420582ea066c0c983b3075e05b40b780a308ae1dec1da8a7d1a46117c1a08205016e1e3414b8895091654f40368275158e19142ce448b840a02dc1da8a7d02de348c22f83af06820a5c44a83b327ed119e0458b28840b0ed46918a7d02de117c10a83b308ae543423386450b2619ac1024467876a348c53e816f08be0eccb1a445782de115c01d83b508ce0d049b386f30f022a9441a8c6f2a21119e22b846500761754635817901c2155422b84650d7600ec2ea83b5007e05e48b791b3075e042c44a8467076a0ecc0cd8ac6890f45ec1a0919288cf122c8f244658b7216b42d985a7067e46ca230d47b19a5115e1d9845688bb20449b34457876a573c6df4445971235c221ecdbf086f028c6918a7d08b90d1e5d483470e621c9c8704347868e437a217c5e11f6d0f6e31983da884b152c2838acc880f0a043b343eb8626115a1a4c4511abd0d1e39590e286331d44a2843118cba212a13bc03300f905960b28f85046e3dd20b2c239046a435a0b1c28104961c64433412782ca0e1443588ab069100660938019026310f45d94019824e00641d9842e8033049c0c9816304f2101c5a28a7d1b7e05d422f8373033e05b41db869d0b6a4d4400c80472a1a0ef40458445178204b200cc1930336067c13c8407168a29f46df845f042a05b40cc93f72d620814106825d068e04b41de93cf003213e409886dd0efe10920b1c1270326067c5d68ce504f2101c5a28a7d1b7e05d422f812706e6067c0b8816d02c611143c6869d06820c641db416384f2101c53e8dbf06e6058c096846d0d3a542a0b1cb97175a09e42038b4514fa36fc3998735068e1334188866516fa1f3c46c83eb0886453c5d7878f02c5049e13c8407168a36fc53e845f02ea05b413b8461086e20449e7878d025a049c5d5827b15dd049e13c84071b7e09dc230816d14fa2d1422f843710224f3c09681750f1a028c1c383eb02e2073c0cc808b15ee2bb40938297127110de13c8dbf04ee11842038b4514fa117c0dd8bab0116119421b8aec88cb09e42038b451b7e29f422f827708c206ec5d5808b086e315a13bc5e704ee06ec54d427784f236fc0b68171033a06542038b4514fa05d422f83eb070e20447e080ed231e372c13b846d025a09e4094844308ca09ec399873516e22dcc188878f229e058a232cbb316de2ccc1cc8a7f14e909de13c8407168a29f46df817508be0e1c0b6819d032a4ddc623871d0bee04b41a38b8d176604a413b8b3288c309e42038b4514fa36fc0ba845f02da11841c3937710ce311a230c8650376000460783551769117e051845da2be4d9c076443d833e064c5d580ef16650fce1f98233046e3f521a3c7330e5a0fca18cc407141e2d146df80a314fa10f40b6817507d60d1c2da9367062a10dc15e83190636068442f845d0bf226e405c857d090d0d1e0b683471a0d10f618a8dbf1f82101c5078b45014605b40ba83eb086e0af418c831b060a06841808a710bce17cc10a935108ba02e495284e92a0e49ac88f871f087a0c4222ecb45042a179c53e81991b7e014c0238dcb24d61fcc32283110412097421ed107153510de0ca8863085f000411b962c8813049c49c44079a3634821f9d0d3045e3f9a1f5d3cb29350f7e2a383f287b7105c32f82ef0d0d0f5e053809f17490d16325865d0bc64c2c8d9838715fd0b26034806d04da4b3413a42b3863a4dec0fd82be837709ec0654199835606bc5a24189899216ea0b1c52b045e4352096ca2918f608dc1178fde821b02a45b68b3d025a2d9c0868b7107b650ec4b38969126a258490281630886174c22f8129111a446493b931324da02c440c962f0aee2d920b1cb3d286a117c094410d96ce170c59e80cb13fe148c36984430252045c086818916ca44740b1879b0f4259f43828dea8313032c0cc8785193d058e06589ff0da604a442687bf16ce44742c086a315be46ec3cd87a11a0a2da41788705098e27cc8858079282104b606589ff02c605640968b51102229641c48b7110d60f6c55281cf0f49058e5b680cb13fe2c9c0d080ef1a5504b61a980a8821b032c42687bf01ce4e4c5b2911d056646ea054cb6d0152) (q (ReplayFast.packedGroup 6 0x2d1419e90cb03ca03dc04a41e589d6543207bc199008e3f4c5a280a3005e036c09980f71f4e0104a2980411cbd00260898081020e2d147c886e921861d9c24d950d0b12015c5cb80090d4a07945cd8191069500267c8810721861ba40408b4502261d9ca8685890936015c5cb805d00da3fdcaad88d30d4a22645cd80ef0011079602386a70129044e0408047020e416c7c886e90226430c24d872d1732429425f85890d7e0ffc0ce80948227020402381070dd2044c0f7806d03d610948498b450146066473f8e83017218942ea825903924f3c8c390b116920d041619086822702040838b451f223f4c7fb83331e1e42ea083c6e903ca3bac040827901623e447e98e7d1d0207f408381e70402424c8618b591fee432c4a080630c6a1ab4359962b26ca40b4121856f0fae1f64207840b035e071c46e887521aa42ec140815f02260b2c3288a171691041e0f28eeb01023e447e982012196079c31a8ff703d22a3c2d4810683d33e447fb80811fa611e4083c107217507962008fd3006e3e4404090d703ca07a4111805f048a3fdcab188d31112226403e83dd0011088e01b805f0926126c8618761066613dc27a90bb080a11441e541e99fa600dc7c8805f010240b4111845103d2124c24d90c30ec211e427b90bb080a0f2e320867683d302747e9803700be07a2111cf91205a02747e9803700be088c0f4cb0701863fdc44b81e91186514c86542238926126c1118761218507960ce812902e2583c7d38137212607fc0f290cb1c323fda040cf911fa63dbc6df81b3079610dc2258eeb0ebe017c01e8099048a3fdc58395630926234c4448081080a13cc228829c889736fc1008437836636fc1228fd3219618d47b7803d07c910061da90d687cb51c47fb43cb9f223dbc04c90c31f2242341228ff6810b2d2420c808505ea0bdc9f0827c810b021434482f31b0d0f06865888f217611e419d439d856a43521c7c0610ce10df65788218868b07ac7fb433d8eba435a19dc079219606f432f888f22a6082c85d88d50dfa257c20282b10d0a18c486a4337880a105c1f290ba866b01f4441888912fa224c4ae88e32ac60024300827d1fee0d9412c90b085bb0b1c7054231858e197c701420784b63fda0ecc4a321a9074e94c95d2825b04b41db82af1aa104b601d83430d765a2c05b80e70d920ecc15c864f28a221e42008b0114ae05c40c9887b033606243ff83c7088630440718b4d025a022c8878b890ab22f32096cc7f1ae2306c5748d7481c7379473485c70a22251434591b512ce17b41e58d73241a332a05bc64b056a05c403294891b2a00fc35d930b0dca02dc0e9812d055a33e4071833b14ae49ac311887a81c70ad40b880b7025a545407183af248504b60e980b7056a05c4a4486bb0c961b9401f8d9500ca175435d930b0c9604b425c837d11d9074e15a817129121aec985864b0dca02dc28e851b2a2a06263ab80e319f21222096c6bb2616192c8d984b90c56213493540d7888625ec26d40b7856a05c4a4486bb0c961b942ea930b2a2a00fc6ca806501ae21343f384b904261e6c4c780b719b5035e35d864b0dca1754985805725ea21843bc8344816f07640e940ad8f0a0f1c0b88a6d2bf63e92052cb3716c24b8c5a6404f850213940ba80a5040e139405680b7168a29f4691804f10c2057c051845d231e1c341ce869b0cad02de5a2843709c9013e2728281168a348c53e804f2146117a027c4e505022d140518d2314fa066402780d7016e1bcc023950d0baa04b41648625230d04b61408b4509ca543402380a31a4629f40cc80ad040e057c10a93cf0ed2098c56d8171071e0682027c4e505022d140518d2314fa09843b4845f02be0cf419c93cf057a013c05c40b789ca0a045a28d2314fa035c05b845e81af577427240b789ca05c41408d2302be2d141a084e514fa04b42d1918f014602b410382bf01ae04cc05b83bd0ed2098c19a83371fd608bc83e40b78b460d040af80a3016e062422794370e1e12bc0f6827481af168c0af819903420a5c14c87a5016e062422780d70d361a444f2412d85022d141a084e51a4629f407640ad89ca0f0409684c302e20afc11883c1025a130ca1b80ac846307fc118412d850204b427380ad8782139402b8a6f0bbe2d1469180a3182a02b402782bd057e0b7422586f301d90f0610380a5043f214c2294207840e36fc1da830a840f05c418a82be814b0f0414086a50eda21641e0828109ca2d1435287670e1e1db442b884d02e20af43798b4504c2028c12e821f04c6348c53e8199014a02dc56d820703410f0626185071b7e0f04185450782e20c6c15f42dd85ba0ce46b345058d8a03b227ecffb04823c8a274cf270482400a272c2811b7d137e7b0908f04824262114c001045240f41208f3e845308a4554422586aa0892266c6a903ea2a8c4858c1689930a04a5140f5808e027c07a44c18982440c880872720f11306883907d0e461cc483f44bb8a8e4eba25cc2191eb6457c8cd44b58eb61d644dc420d8416073410681b90c46158a0b2c165142112b63de8b2b048208ac79a44ab83ea584a063c98f00750316a568e9e808b0114a294009818a002406344a590b62a52251d05f04723dca250c69110b9127e9a8915e893b1d7427b4499846e08ac7cb4497843a3b6a245cf9b043a3e82232c4650e66) (ReplayFast.packedGroup 6 0x21bc44f888907820cec7b78451055e00cc3cf80b31f4e1014007890b0a1603ca024c05f0092435c1d9909303360e540208eeb006e416c094887f026e3fdc7d3825b14a9017e024819f21ae0ecc84983af033601047758037001206ac3748e7f1d061c842128649025204dc7d38055056a05ac0b981711e3203ec08782a903c6029c62c80c505ca127c4678071084e10b497686950c41012601b905b033e435c1d783b32126066c1ca80411dd600243748f91025204dc7d382b502e243547b7804904fa10940f18274809302640208eeb006e416c02f90d711c2237c4c1888711261e649d380c321961014249849c808300dc82d80090dd201040fd90cb084a196c0248f9103c23fdcaaf88cd11aa1dc44af90d707660ebc849803d0f32083c60394b921a9012601b86e9001201040fd8425072a416c0238f1903ee424c12f81e121620b747fb40478096027c21f80472d8a064ca9e404783364d3a020c009035600dc0208f19008e03d4025807d269e047c3748049013e01a473f8e83087e18940ce847b2d7e435c0c8814b2a7a10bc13784e1107a218a03ec0370dd200240fd8425219601247fb804700823c642028429217618cc2fd8451087d01260f08008808f00dc02080092d7607847fb4041841e002401b905b0dd207ec86584250cb607dc0f090931fee00f47c8804121aa1e644bf897d2ae24d02020c0090096083c0fd90cb03ee424c0f08ff7007a3e4405380690056196c15a8fa70556421c0b0963b058a54f446688d504be124c8b58911216247d430083ad07360dac616403d8cb6002473e8e812aae018c46688d111aa25f48b5895f1222237c3cc90d5056a3e9c1559087058a037c1d6828d0bfe181c3ba93b92ace43a437a87db07da288c01e88a713aa55b413e403d826a047201bc009006e07cc7754037801200dc1228ff703ea432c02090bb0666016432a8f6f007a0cdc543403d806e010485d83331ede09147fb8451049200f2020c009006e07d486582451fee0d240048037080207d486584170c6607c41228ff70cc2130c0d586e92c863dbc1ed82ef0fa228fc34290d72c1e43543908ddd09ea21943298249048e0fdc9f7865d2c9900de00481f103e607d40ee90931dd6432c7fb826900c255e446988d51112257c01b8041217618cc20b86872caa28fc1ce8fa68083002402c865513460cdcb2a810f1f4d00de004902d03e63bac0ee8ff72af223343b881f503e21acc22882ed08f23dbc04d8211006e094c01ec29d1f2100deabc88d111fa424c00490b1203a0b1c15582a921aa3e9c51f813705fd00267418e7f001200f40208b451b7e0f5c01b8eeb0332011607a804702e254340b6817508be0ef41a081612bce54f426e8716806f01247fb8009008236fc01e8fd3006e0112026c0ed0682117a024c0090082096c5a240419fa601047758037007a002412782491fee06cc022d579119a2304089847900a61082020c0410402432a020c00903fa424c01e8fd304a6079c85882491fee06cc0e0809f008e02e446684791182011485d403d80fa3bac01e81fd00fa3bac01e83450012430c03e8eeb007a1ba482d8dbf0e5a2d141018fd3219618d40cc80f5008e0f5c0348e7f1d0605249a784050172189422896c50baa461c2fd953d217605c40b08341231d00f6004807d1dd6424c0348fd31cfe3a0c01e8fa7008201240538081012a516c0da90d50c5a190485d842b2a5601349aa85190a2a00ac08f82010cce36fc0b68cfe812b002412d8ff71fa622fc4be80dc810301247e9803d1f4e0104004807d1dd601a486186e921962d6431a865b28a6231446482bf1142257c3428405081e42ec026865107ce4d54015850b0266036c07840499fa600f47d38041116e002403e8eeb21861ba40d9804701ea036c04a90cb16b218d432d9453118a232415f88a112be1a14202840f269e42ec099865107ce142c078403da12601f477580812196041c45f809500fa3bac024800900d2096c0158ff701b6038484382c507c6233401e916b2b35041e04090cb00fa3bac00490931fa625f404a825b1fee03760e09340812b08045a24081a1863f4c33a86350cb61ca401e88c912be1a0c3428a3f0102435201ecfd3036a00f40b88f6e810310142078dc5217501f603e905b001202041248fd30012093c7fb803703660e3c07b81ff212502067e9803721861ba48658b590c6a196c20c94be80fb01e40048279168a53dc0048279168a081c004827907ae36fc5a28fd321861cb401b8e7f1d06232c1c7887f0822069407b83952176424c23890d70fde03b400c845d009e087c06e40099fa602040838b4500123bac01b807d00db416c861872d1f22028c3748e7f1d06025407b909300da3fdc46589410832104435690cb217608640d2848108e22242036d05b21861cb47c8849b0dd239fc74181e5097a168c2da85b7231e01b20f2d18d17310256861872d0936017c19a407d9f22041c0048eeb1fa600dc02f8081168a0254099807d110a23041998113936e42ea04acf91020e00247758fd3006e02045a28129066642ec32080f7212602541f240f7826e05c47d34095820e416c7c880091dd602045a2833300db42ec0d481ed2195002608380810dd2002404a806d008e2d140518e7f1d0602e423d846d04ea05b407f40958012044c0408047020e))) (q (ReplayFast.packedGroup 6 0x2d14051845d006f178c1e9884a80372134b084019832a067400c801b006705f44298129166a2ee436590a316960f845af401b8032214c7488e8d0b9e59fc0ce81950bea04a400d8b2d16520fb426486cb0cea2a0c591401b833a04a442980570bce00149e390a316a900660cf805700062dcc36a8b668007003c001801b001e00641ca819d0006104c86b401980061c84007801902ce129486b40198032000a004cbbb19ee2ce2001c0090066003c00190d321ae20ec0cf885e8013003c01b819d0252067c019800321a61c740048b6f16e22dcc5b480410f0a207c4e1896122322cf40ca8b272c2e003c0ce8129022a067c0018b7300821e1440f89c5133249345b289c312c2446459e89bd22b6434c86b883913fe39f47408b510882201c5b38a030886583c0ab817f0b8e1252020c00f10924352004d0d7001e00dc0ce81510006434c0948033106a06540048bb316ba2ccc53f946b05222d22004d0b10006434c13d905b0496002493195c316be0be41829092806f00cc01b885f21ad00de0cf800e806700cc007817d033e00dc858842302ce179c54d800321a606ec82d824b001253341b082d9169d00de007819f02fa059c2f38a9b0006434c12a827b20b500ce0ca800e8037214c86b401980061c34869400f801e435c00c87d1075e42c41d99093072a000c869801b04c609747c888ff1fed006e00c87d1001e435c1d790b10766424c0cd8129076a0e545a28f1902e23e9c09b8eeb03f607848658ff70cbe0b1c47c95708033003c86b83af2162064c1d99093033604a41da905b072a00645a28f1902e201447d381371dd607ec0f090cb1fee09b411887350842027c9a790c309ba54f200cc00f21ae064c1d790b10766424c1da905b072a000c86986c104c609747c88ff700c60b1cab088d111a625f4487889911be09f439080190066006c060836f012e0c9410c4033975a2d1c67282e505260a540db81b905522a940ed401b8006434c00782631f22435c1d790b1072a0ecc849825d1fee0b1cab088d111fa03bc17e400f8006434c019800f01962c9c38680e516e257e401b400f801e416c86b800321a6006c41d870d21620e6c53c9092803700cc86b801b16622ec40c880fd176221845d795f9100251a200dc03321ae000c869886310c21d2c3a3870f218600f4099856d034201045cf8bbd0996131c6988d33170a2e4c3ff8b630b02006c09340418ada4b0401c95f9169900f6094803d015e064459b403d83222ce201cc8011a6100ce00190d321ae05ec0d08033216220ec007905b0376218c3a390cb0e96430c065826b04ce09847c88ff7205a3c6404e81711f4e00e41608e192aae0e4c77588cd11aa0c940a4877112be084484985fd05ea1a5a01cc00321a600cc858826b1f220984816809d001e435c41d82671fee018c0df88d31132030c24988cd22d605ec78c81711f4e06843a587472186432c70c8eeb00722d1c1c98093098e022c64940398282052400190d30e12098478c81711f4e2d1413380390aae100c1758e3905560c8422140398296000c8698e7f1d0618f417087c7210e105406f945f21a900ce0bd81a1001e416c86b800321a600e4019803d07360d94849870d028a05240a6830f169d00f6065884d06e100e61608361006f02a45b94033806609ec1b28cfb176d003e86b800321a61d3412a90b1049600240bd81a1001e00cc43195cb282a570a019cbf70195003e1b3836d06c22d4421a8b748013000c86982571f22092c816809d04a23fdc031941b0182197c44b90cb10e607fc18690928007000c00481dd001e00cc82d400f8006003c00486e9006b078c3b34033801e430c3968003001207840ef81e303923bac84980852195000e00790c300121ba47fb803320b61cb401a8eeb2af221fc46988d51286257c00190b10736424c0fc90cb0ece0cec20c93eb1c32559c228843307aa18c406b40038006003c8618ff70066416c39680351dd621fc1ca86e904be40b4a4f882721ae00dc54d85e710c500de41383950ece1a940338860800700d47758ff70066003c861905b0e5a3e444a0908d0d66000c04c902d00da3dba01acff70066416c00790c30e5a002437481fb03ee432c8498037216200d47c88271041e00f201ac0351e7100de1cd82dc806b01a4374800f001207ec3b3804b2186416c39681ab1cfe03d404f843f02b617540238b6f073642c486b818b01b253c43c6934f106e03e4b3983928067003c86180331dd600240fa90cb083200d45438f6e806b00240198eeb03e2424c07b8129071e040c01a8fa6806707cc004400f801e01240208eeb006e416c26180090dd2017c065806103c600e47fb8f6f10fe00cc390838f1196435cb078133080a068424e84f927b212c4a2b4061819610945b7876510a621345b68b7116e615ac51f8997021a0e0c5a840398012078c01c8ff680bf00dc82d827b006e416c0079093073642c4261960f21ae01240208eeb0012017c3ae81e31fee55e403088d3111200e47b7827702660bcc5ca81a08073003c84980411dd625540b890bb1f4e00e409b838e80bf00dc82d800f21260e6c85890d70092010477580091cfe3a0c865820b04ca3e440d490bb00b204bc23c8ab502da0ef429188370601003e0208eeb006e002437481f903be432c2128ff7111e55e485d88cd11a6) (q (ReplayFast.packedGroup 6 0xecc0b782b6809701fc062843d032601fc0308bab0096027418b80c522be02fc06b83af014e01540b880b30576405c668809b2ae6117a02ac0d900c22eac02580d7014e0ebc05f819300fe027418b8523018a030c80b82170f860dec02a8059182d036606c80611756012c06b80a7075e064c03f80c5038e290c12d80c3259e405a06cc0611756012c06b80a7075e02fc0c9807f013a0c5c06286c104ba071c0619017178a036417240c3875e026c06180c081af01845d5804b013a0c5c05f80c500fe0edc06b81c702c9035e3fa83ef03f6097c0d78259042e06dc597845f099a05ac0b99186817f064c03f80611756012c04e83170a4603140d780bf038e590c0b6817500a214d436086c324ae405c06b83b704be2afc26086a909ee167a06bc3af0fd20d1a05fc2ab056a064c5d5809d02ca0ebc05387e9017e01f41a340bf8326097496682e5154a405c54580c3013501fe0308bab0096027418b80c5076a2b8c12580d700fe091400083ab0326117ca5780db05560b9405f901709fa137c162908b04823d6206dc7f501b2599206bc0611756012c04e831701ae0afc1da80da81af0ed40308bab0096027418b80d7056e036e0b8830a81af01845d5804b013a1e6c5718317018a0ab406b87c3076a0c2c278845e81af092c1248a3719a20a841238a5b1972448480b8175047d03160308bab0096027406283b51bd2035c25540d98552133206bc0c5076a0eac0c98de901ae0004155828300fa0f3206bc04b00c22eac18b809c818b03141d98a76818b29dc0c98f19168a012c0308bab075e05c40ba8a3d014e405c05ec05110ba1f0c1bd80292791029e428809d9ae2298c3688002809701845d5809d0356012c13f8a7707660ebc0c9819b147a06e4053828f01ae000c3688d0b18fe0d9c66640a78fa22172025c27f017a457c04e87d100c22eac0b28051038e028c36086c3062a50840c983b7033605b40ba82590982029c0fd86d11d76012a05ed15f013a06ac3e8806117560ed41d983af032602f4062800301361b446858c7f1a7a21741b385d5091e333432a828e818b0ecc1da8f63033602740d587d100c221741e182f7017e06e491a82951ad902f61d7915f0fa201840e386c10d8600dc42e409d8aaa19f404e83b50179027633e8555061608f422f406185020314a858061013a1d941308a76813b00043528a6280c30184062809d2a160ea40cd8a7722be098412c876503f600041e180bf05ee3d8c02880a302da05d40258e65046e38ba06bc3c3017e0bdc03dc07b0456087482740c5813a0ed41d983af10aa21640cd8193014e405c51e809b07860d4c6868d09192e2ba462240c3848208d483340c19ece3d1c11b8f76817f33341a98c9680c315540308281017b36fc691845e813b0de41408303076e02746df82052ad102760c9819b0606295ca8d80a7013a02e6a4581b923ea072414a8fba814f342c6a18d748137026c001409da48a457c181951b0326000c36a809b0166029c04e8cf28167014405181d506f60b94675854d0099029e8af947518ce02762ea848f091a13ac4858bd903921244a7c409ba69639b4735823908be3d9a04ccf6d047214ba04bcf570472410204acccd18360bdc6b84087846e1a62042d0e504823de2040c0070d6e2b641d7885110960f7c5d0407da3ea405a03dd007046e408a038c1790c5216dc046858680c71124b41406185022d12018d51515ea45ec35d81af014600cc364806104b609740e586e50c5a192c326864319b60af415f829703d600bc0188063101a3e4c77690d121b20fec83040638ed6018c8388ee32be63f2c4ec841721b9018e1178fdd1da23f947f681a91f19018635d950d1c0a1b92019d51515ea45ec242847d08e61b6c36c8af5035e5784a75803280bf314c747404b835e03fc12f8b2e8067057c3f9401983e607dc22a83b70d76066c44e94b280271b6414285d5062a08641db8aa504b2043c1058753271d00260cf819d0012214c2094009801200640ce819500ae179c0be80610026018c02f8443032a00cc3c7804a80c74b6c3bc877723a1012e1aa90da802701840be85f50032173c8de819d00ae12d42ba967909b20194476804b06b2142c0be85cf237a04a40ca8057001a1b2c851806317222e0c5188b3717722d345b0857107da0b9c17c81571866449c05e80bf290e140403d801280c715d40be8129032a173c390835500c62cd4036cb25122e2c8a031c17d0252075c59d8a7f16bd01860be819500ae2fca00cc19500ae179c004817d17a6002400c817d032a015c2f3835500bf252c5c840098b9e46f40ce8129032a015c2f380cb00ce2e145c9800900be22c42bf8443173e0f24043831b169e30f4179909e80bf179c02b81950196019c29180088097015c2f38b9b170e06540028b2c809318ac43040458f4e4bd470e401b8bc61394386828103322d14051801b04b6097c691845d008a141402440459a462d1405181990ece011410440498d361df4188401b85022d1438688270006006c12c804907e64172024c0491f1e08cc7c440498e4201247f882331f650126031888a8083066441b8abc80370a040cc870d00362af4423401b8e1a0a042728b450332006c00c8855008216d42db86c51096506432e85470d361d9c2368b4501460684b4d83f501710106386828109ca) (ReplayFast.packedGroup 6 0x1ae4291816b0c4a008c0154037802a06b41d78035062a064c0cd801f036e06ac01d85d510a22154a28804d14be086c0ae816b0c4a0c9c52682c9148100d618a801f036e06ac00a803b0baa00d400083af035a214442a8ad9000e51445d186110d6e1ae401b804d02d6189415d8707010221f414d4035806a000200cc1fb0c9e00ec22a801922e60984b654035862a007c0db80150c9e06ac01d85d5035a00d455282bb280e45a403087d110b21fa400380550baa1144241847d02da24a403493a11ba23a1473786811cf101a66e9806918d901868b48aa5280e114442e8ddf0db21d5c3a88f5b00c2120c23980ed1ba631b473b80699cf6310473840618baa015614d8628806b007c00a803b0baa05c40b5804d0ea2216401a404d800e514435b86b91b3619b42dd4035862a05c408780e7006a066c00f81ab002a00ec2ea885d18221d043ab84430b7e443c4b3868b0a220f1c98a818900970a6c66d4035862a064c00a801f0c9e00ec2ea80350f0a00041d781ad00fa0aec7368e6b02e205ac10d93a1063221644fd8bac806b000402583150326005401d83af035a01f485a8e6d1cd600d42418473232a3d6c076404b802a007c327803b0baa11f423b803521b636a40c49172806b0c540c9801f002a00ec05b82ab154a501c22a83af00fa086a015ca41034d008e038806900dd00862f1847d08e61b6439f876b0e0a20fc4ab401f803e09fca44805515e9007e13f80150076501c55280b7003e0ecc0d682b8803f00548bd827f2a29005613f8015003e05d401180a3259a012c22f80351c6a000c7438e9300561c9c02680208097028c96685090a06348c00580512c86167c78684f701aa0dda01ac015004605d40b6801f08be526c5728035005608dc1a995af0042394a01ac193006a56bc1a98cc1164900d60108eba804700540b8802300c2000c7cc82211f39008e0c9801f0096008c0018a77075e28f401580350da201360c98131166621441b58bb6806b064c001802b14ee0ebc51e8b3701de0dac5dc8851177900ae5ae86d116c1008e01183af14ed008e18a807b01ce005402583b7147a066c011813700560d4c5e680ef06d629a44288c288057005418a8175033628f41db8b45003e293442880bd17de2f42011c17502da0f645a2807303c209bc136809f087e55aca9e86bd0e3a11343c6401f862a0054025801f075e015442a88590336064c0b88023147a00ac03d804d00c204dc01a807380e6125c7704073845608dc76a40618932122a026cba7149a03bc1a98bcc8057007c1d78023147a00540b881930336216442a8055062a012c01590491f3a00d476e8137174e29340778bcd017201845df403583c209bc136870f2a9500ae0018015062a007c02a819b0326008c0b88221203e3e641d7802b04da078476b8137034d00ae1d78a3d072a10fc015870f09c200d4137402b813e5564a9e802b00ba01cc76b87471fde04dc126902a808b09cc015ce0f2ab1008e00a801f00aa01440b8817502da064c42c8855075e0c54025915f038e028c9b392cd2c8602cc30f8cc9235e00ac8e1870719a2008c026402b82ea05b48af80a326ce064c2cf8f1100470084ad785c3004500861d795730135007e3908315002a0e541db816d02ea05c453b915f038e028c9b392cd04b20de430f8cc90eca1da41998e1d003e1c1c9bc8cd1009a07ec6c88ebd1ca621fc6ff401f81464b34b084015802a0ecc13f8164802f097496682e5003e005c1548628802b09fc0b281931e32030c1d78dbf033200540cd804b037206dc015804500ea0a3c8fa81c910ba0aac154849129f218a400f82c904161a9c485802080eb012c0cd801504fe36fc0b28f190186064c022802b1ec601d442a8b1b16920bdc6bb8c831c2a343a03ac1651ec6217403a83bb1a2a0e7c1b482f717dd01d678c915f02ca3d8c2e18075149a15b403f82f71892345a03fcc9901de30aa03acf6306a6201c00186d500c201d41b58c31186e123476f875d0fb2026203accd501de30ea030c36906ce322c6808bce808b0ebc42c8851163601145a4863b1af6321c70a8d12808b47d492b81c905520182015c27f02ca064c78c80c3075e36fc00a85d502e600ac42c8851008a495c0e48061899a2f12022cb4905c618ec0078d7b06a6344a015c27f02ca05cc6df81b9036e29242e985a503263c6406183af0096008460b87a70eee00ac42a807f109500ae2de8023998225e2010cdbf23ea0aac60b401584fe00ac0118021003e00543908f1902ca457c10c92cd26ce0ebc307861f0592072c13a820b019e01d404e885d17ae0a3c42582a10a8e01145248427091a0b6c0304045808a10c415d84f502e6123a04ec5230d52127475980918d7e0182015c27f0e42012c78c816522be01fc0158061221a0cb2015c04b0e4205940c9807f033236fc0db86251e32030c1d781b922be130c04e84f526d6178462c825b005659f43148a432ce63c442de8a4905c6003c2218a2f0122064c4288cc1189a2c8c3058b24813b130c6df81b71e32457c0cc85d5091e029c314407f9b7e06e478c915f03321b0413192cd00fe130c04e85d5091e2a94053c3c701ce043caba8442813b13d427c871d0e36217430d89490f363bc203fc061221a0bea030c06100fe34e47b5407f84823032030c00f20e608d47be405582e2)))) (q (q (ReplayFast.packedGroup 6 0x6740ca804b00de0184b0b805e80df01544e592a7180501a60338a9e80c301545e18c63033a014202fc05513964a846174055800e2d92007c82716fa017c2b0910f12ca456c8da819100aa01846178365001d018602892091701017e0c8815f16fa110c2338c9c80bb09ec4934025ac2e2df402f802514b22e12012c05d167e2ca4291832525320d842eb8c0515a62b546aa8d4f0ada2abc01282f30e9246ac4b2815522b603a4a1c405f96fa017459f83630f722e0c4d481c480bb2a4c3698b850322148c221910f12ca456c8da8b3f00ab56049118c6480a32e0c01480ef16f90136148830906fe0b644e683c50426336a025c27b16fd00a6594804b16fa013401482d3170900a6026804b032201542218b8506b20d7c1b180510f0a001c2e98159021e53e4536888d0a92014ca12802900ba3244548967308110176b458111125901563c78b8505a601462b585c314f60e5c764404d8322012c0268b3f00aa1f4402885a5031e01745be4001800e219c000405d800e59cc1a888071dbe1e3c3c281590886043c536893b00a6223202ac7d100a220445a94051800e068c9249352809b2df43e8943b0f6a25c43c7891b2b162d4c00383890306056440a95d30a8e1974b4d84428097065459440478daa000a022c2f3124d00ee08d856d05e6577a00ac015006f0af43f682b6806b001c4088861002500ce0ac84fe805b001c0d0402b895a1d8478c40238a92156c50540218416072c3124015816e0ae2009c0310029001e0038013040a0ecc1da80208027004c00380228027067caa480128047067c009815f07620ea457a951500be57840b88815002a00ec019848726160af200ac7eb004600547ec4023810e58b2010c2b7057205c405b8dbe803f1fd43fd87c10d61003e5c28b8316fa52c459f4007800e0dcc0074007a7aa001c007c19f0025001e0038051076a06ac0dc800f182a10fc0159262801f057c40a819f0336064c43c81b9003e001c1d983b5035602d40078785055621ec4098623006a0734106802322d21c6c0104023808e09d2010c7ff2a7a09d4374870910ba148c0108bab16362d24045856d190a321c98387b926b900863ff8023088600845d786d10b8e20744de91b5168e2cc49068bb08043022c01085bf12ca259c8da91972d922d346468a8d18e5008e3ff84c3005a0f1c2218023175e022c5e040238da2171c40e89bd138e46d48ef894d221e143c296856726863072007c007016a057c40a817102ea067c0c988790372007c192805107660ed40d58395057606b414c82970c3600bc32c8035039a017410680f5011a008c13a86f30dd21c2438d885d09ee458c22b8c09087600dc8258045001e1b442218cab0e6a43fc877850d1f59003e025800f06ae243443981c320023fec7fe8f950a1a331a025c7330e5e41946c48cc6808b011423286d1046e2d342bd8ff2808b43e4221403797562d240458c85190e135c6308c7110021ee4a2140358e2a1282015c623004707341364021a5de022c9448bcc803f204493191cb042a06ac0dc8299003347545784007800e067c00f91cb0025001e0cf83b3076a06ac0098019004206e41a1924326a21b0c0118a571292001cb3e82b510e23bc43aa848f1d3e0242011c0130032490c01182b529d9008e0dc801303560084311885d0d221c8432c80190b5616c49218879064a064c1d983b50576039c0158787025a3d8c0e6820b00f2008c01b800f046a03047928f5d18423e0c1678035088900de11b8239012e3dcc0608f210dce45b4ab840239ec614bc01b8045048203040118f530fb21182022c62f012e3fc40ec86e70fb223bc4af8696806f003c309904520f6419c22282c3006b206c5ed8ccb1a3e30da015c147028604fc33740239ea63d3c40c8f448043004c43d80198042008c00f801905560a8c1548013052205941148245067e0ce41958787032605e40cd85d5012a44ac1cf83d1010a0b1c2744021803e0a8c1548013005600841d594dd29d900ae15194288047004c155801f0552057c3c381790baa00ec89583d11a5a09047d891092bf643ca010d42b28a1007e15582a900260ed40d68f19067e1e1c0bc85d52256305a00cc2ab05460aa40098019076a06b478c81b9003e2a8c2bc82151175007e15482ab00320ed40d680131e320cfc0db81b9076a05e45248c1680331c0400940158466000a009c27f002a007c327803b062a00d401183b70042115400c917304c232d400940218c9e06ac8bd847302da05c4aed8cfd000e00842268ce0804700d418a801f0356005401d83af035a008c8bd847d02e20aec8b4802b0a82152c041800b1bbe205c18f8a1b043a0ca4674402b82e205b48bd83af032600ec2ea802b0f1a0112015c64f0b561adc62788550899008e00a81ad062a007c0d5803b0baa008c3a08751005605e401b844919f2012a01bc02310b20c540cd8015007617540158179021e304405b80e70ea21d5c3a086d9006e06b41d780350326007c0db81ab0d92122475983c7009a290c8fa81e1039a110c16680c70f061ffc07180a507762eba026c859075e064c52f821b064e01f48fa807f0586364c560402b804600543a88741062a007c0db81ab007617542d985ad0b6e16e431289210535008e01b8015006a0c540cd801f036e06ac01d85d515b2001ca28885d009a) (q (ReplayFast.packedGroup 6 0x3c64a44873f0e82016400a80212912001c02c85ad0b66169c312808d011201ac44685171215005623b800b0b4e0abc0fb81df05460ac48f8898f22f2020c8f5890a8017001c02b807b0056193436c847f002e1d643a08065002a002c018804910c220dc013860c80631d54aa68090804f204441b8833105a290a00ac0570056193436c801700f61d64032803f0c2a1d64013803506820052013c0070ea21d043ac940727fa009c2598031009221840e68837148500c63ac80158636005200bc02b002e00c4005c00700160b7c8b740318056005c03d807e802f00ac00b82810061005e015847f0c9a11dc03d80631216554400386a703561b6402b894705021dac0208ac304ba082c04984ef000e1dac02b8ac303561ffc36c8f5b04c2005c0408d1906622c5a041d1792321018e03d810f2cf900ae003808300c613ac02b807b08ea002c16f846b0b7600ac0424041907e23b2015c90b098619543b0874b0056148c00381ab00922184361804110220a22031c06300f60216140816480c7001c03d874f01060b7c00580590caa06ac02b85d502f2443403180fb021e0aa415782b519b634a422388cf011a1a9c25d94950f06218438286190c35020e03d84e480ff01fc6dc8df304763a4a03fc46f00fd00fe6ca8dbf007e45ba03fc30b08fe45bc69383231d1d01ee03d848308f2120402b807f035619540418085010e188c3158281000e16ac2d88ad10d7a3d6c048886114ed0246352831b1175021e384869108f2120c2034085800e028c22e80c905021c24568408380fe19540d5807b0106028c9b380c910261a440e6870322f1020e03f87550caa06ac03d848300ae0a0404180070d22012453b4083800e0a0403f87550caa06ac03d848308f2015c3b687670e120122040c007019607141df8bbb2a422d2a03fc07b090611e402786510502013c3bc805703322d140519367019200d4381868d0ecd01ee241847108f2014c2408cc900f6152c28485030016089c0d780a3009e00bc9cc808d29b5002e281800b121501ee23884810b7601ce00382de80d3158497b4067860a0afa030cb232bda2c9200fc31b003d015646c800e80a31354afb95170b8100a600393970dd2134a012c7e3229a326a007c07300ce009400793cd1701003e5c18055001e00a2012cb29001f01845bf8051001e0024012405180122df403992ab01de2e02007c00f16a50096012815700aa0d745be807301de01446a98c030a4601a46a69423196d014602a835d00122df403994d3079e3002012c05506ba2df456794d3148d003e007806700aa01440128b80808f1b8c1aa8046801f003c033c06116fd003e007917d17090096012805480c3019c0c8806080cf015403d806700fe0bcc040407f80f601fc040c12b17c101fe03f805500e605f45be827b065e01542b683a71232477c9838b8280ff018400380730e42065403f8867259101fe5a9807b80c201ec0ca8b7c80f72e0c02a806100ce50740c88b1080c30184594406780ce2cfa030c067167e2e0c02a806106c2089203ac3610e7900ee13d803a80c32df40ce805516220bcc03a8b7d00e605f402a80612c3233ba030c05500c229fa03acb7d033a04ac02a8073064a05f41b0811b04f6116c1d294831aa5019e0338073801e2e12033c0551706019c03980ef16fa067403a967b162101d69258b5280e72e0c02a802900cf01cc03a8067165101d60be819518c501ce02a8b8300e606740be8c01249633bc13d8e3c80e72e0c3e582c100aa2df40378b5307061ba402a88e902422de2038c7ff00f501be1ae815706a2201c45994d323ce456c4818119228101a602a8b7d01de354c9258cf123b6456c4b28523221e3532033c00703220b0439085d900e613dc03390c900d2219a033cc7d02b225d4037405f82360d8422d404b899e1ecc8db92ee801f01c402a800f00ce2df42b6805f004a148c0998b53088616fc65d8068801f0154025800e80e3003c02a804b00ea0154033805f004a148c5be80af00e101d6594805f0322065a034c007034257e459f405b833a065a007c05f001e016c026c37f2d160132007c05f0a46015403a8b7d00d2003c2b68045196632dc03ec80100f70d546504075801e01540ca807518ca1c946174075801e01540348365022a499422d8cb6801f016c007805517aa3a9c601400f80aa0674007406980aa01d4033819500d2318403d9265169101ee02a807500ce2b2402d804d00bd01d602d805f00aa2df40078523004a352c58d8ac90ace01145a4804d809a0c24b05841d0d4101ce5be890728662de202dc05500b606545be806f00e60d7c8bb8b8280e701bc02a805b032a2df40c8805f17c24b04afc8c9080df0154030c06100aa0d445c1405b80be148c02a805b033a2df403783a306aa01c6678957b1a9901be02a805b033a2df461f835f00de317c2b085bf0ddd01be291805e80b7015402d806716fa01bc02a805b00ce2df45e18c3f0ada0d7c8df8c6480df29ac1d1806186aa33c202dc05500b633b461f8be106ca045422d8cf080b70154535800700aa0d3c1af805f034215fc2e785df14ce3184a0b8797122a2de48cb8c652756298436885c718ba000c62f805b278618945e3405f80aa2e040288067032a0674025805f00c20d3c4dd406180aa30fc4e58be080bf01545c0805100ce) (ReplayFast.packedGroup 6 0x31c0038b4d16c20d6c179897112365852003c03b166e22f45ce806d072205645d780bd025215b40638b4d14660104a1f8213000e2ed404784cf04f61ba413192ef00a200cc4b48b91240a596c0e74007902201b401d8b37072250fc96480a902b2205445e8b9d175e02f409480c7169a1c34426800727a2009c3e280d104b603244b49205262601e438940c98ada28cc9ac910f148a130c2658443172213b4007403b817a04a40638b4d00da2ebc020815306c2009c0648b61253200ec5da40c9818e2d34020812905e6586402040bd818e2d340368baf0082064459b80bd004e03245b087af191103260638b4d008201b40c880bd004e4aac5da87bf166e2ebc88d827b0dd201440458b90818f572ca718041166e04a4063835d08d1031ea71806d00822cdc5d7924b16c256fc8ad8965021223dc013406d82fa01b2062c38d062604943e685850f960ba2060c19d03220302061c785005a58dc221878f01832cdc05fc0ef175d01b6004806d176902f659b8153175d02e66c59083074102de0ca8443033a04a40138049016e23cc59c40b7833a04a4013804905f2002459984430f1e15cc03080b724962c8c3d8827b06aa22e205bc04902a22c92052c575013e0674094802705f2173c00485df0da20d540018bc702b22c944758b3900c2054204fc19d0252173c00480272cf6027c221857513a22d8c030805f0da20d5459d8c5b0005027e0ce812905f21e3c4a7406d80c206540ce8041166e01b40a88b6080db0674094802713220c9449f804080c3009c0ce812900ea0e440308b3711ee0e1c5b0406180ea009c1c8838d013e0d640ce828b070e116c2e7819d02520a2c03084430aea01b2030c2f908b6018204fc19d025200245998bb52cf60e1c5ae40758082002401f819d0252009c1c8838d070e01240318059006a003c8c591fe806b067409485cf0afa4c046d683b8804f00d45dd8075071a027c5af8027033a0544032409f806a2eec92580759696009c00480b300ca065459a805f177100d601a802700ca0d943134035804e00240598065033a04a40ca8b35022a116c5dc4027975a01945dc80351696009c5af941d025206445dc802716be201c01a8b4b014a2eb40328b3526e6328c52888b50442465c4e0402780ca2eb45dc80a5006a2d2c0258bbb004e04a4082844303222cd488783612846259c2cd919701162812013c065175a2ee405280351696012c5dd881102be009c5d9856d05e6045c4808aaf166a25a44b88389287e481448d870d027a0e9c9da93d100f209e43e2825b00bb2054389404ba58202ba01acbad1772170c0528027176600d4099856d155e259c8cb804b16be53d45dd803911ce00b4364878507020744027404b806a01945dc8bad155e25948ad80a5004e2ecc8ed8b3502b24aec2c580bb00622eec1af8e24806b2ee40138bb3175a019409480af024a2eec0c88b3529ea2d7c45982f128c5009e390804b004e00d402e402780ca09ec0258129004e2d7c1a7834d00ea2cd2013c7212496009a03acbad009604a42b68721004e00d402e923d016d012e3908bad176601945dc8191166a012c5af806f80ea01ba025c027006a2ee40c88b351766019491e805f1695009e5dd8bad00ca009c0578bb8804f2eec0138bad17660194099805d013e2e6c267804b016a4bbc5af80bb12ca494c20f8b34813f009c099809f00b902d626784a7016902de5af806503461ffc5dc83510da234c202ec065169602dc02e8b5f06b60d3c85b405d969600b4094806505e62eb42b68bb300ba4b245dd40b782522d2c5d680b701720e145af40b986b20194179856d05a22ee205bc359025201945a58bad176600ec59a40b592ca4bba046c08d00a502ce2f38a9b02fa2eca055c089226e0212003c00703a502a60038162814f001c0dd40a5800e0efa051c0070845028600380ca813f001c4b6409d800e043204dc0070151025e00380e4812b001c57e4093800e1342048c00715a1023e00384d2811b001c57d4089800e2bda043c00715e5021600384e28107001c4464081800e22ba03fc0072ba501de00389fc80d7001c4ff4065800e2dc2031c007167901660038b5080af001c5b64053800e2d9a024c007164d01060038b72807f001c5b74037800e2da201ac00710cd00c60038860805f001c42f402b800e218a013c00710c9007e0038392802f002c2d385b30b5a16e414080270906005c0159488802f009c36c864d08ee005c01786a50eaa007c4a480910e821e8c358890b07f246440f08672805f001c01384830502005400585b90b5a16cc2d38057158600ae0af91b2804f001c14080150016015c01087431b7e13ac32a805907ce148c4308164804305b40054017835606bc00b8021000e06ac0d781b1002a002c2dc85b70b5a16cc02b81b31bd221840bb80368043120c3ac9504802b0a0400a80178332120c0324015802a1b6400b8021000e256c00d4021800e005437f86d9001616e42db86c7015646bc02b80591216056c0ac86250342048c047401782be002a00ac0150db61954328804e802b002c00b801508aa120c53b40158e1a001c0058017002a120c5a280a108f2014c32e85b90b4e015c3b391af109607ec0f186911216186c3ce95911c464884292802f0a8a152403b818d0341005e055870d06f9005632e800b00ae))) (q (ReplayFast.packedGroup 6 0x15c0c88129013a00fc2e1809b284e01a44b3868b1a7e1e1440c8015802a0d4c02c401785e23bc200ac0a1032a015c2918443284e25ac4cc8969240a0f1c2b687bf071250fc9da86c10dd2005409d81390e6e02541788079197d004e050806b032a015c1608191025215b408b852308861efc04e803f0b86026c0ac80e7021603ec006942712ce25a44b5868b240a266469f88190f0a004c02c83891cc22044a1f93b52aba2b8415286c10dd204e439c807904f22092009c2c1032a0d4c04d400d811a022406680aa80170654003800100160034009801716b6307c1a8835b01ce040c4568128802f06545ad803b032a0d441ad82f3022e006c01385730f625b5c22185d3247e0094262891712261e142bb88f114da003c16a867f050e2eac15e80172cdd006e0ca85230886171c9e68351175614a455d40138036004c0058195102200340ac8007024e073c0238b8a8037002c408810b024d004e0058a59004e00043d88191071204a408b82f31cc20a1c4088159000e0a64009844328ca21b44d5807911e20b5c0de828100b9004e0c1819500a100360058001000e179c0c88129001a060c0098a59004e50d402884428027002c0068183287e0e240038001032204a43a480e70bce056404786c10026110c28185d302d201443df8fff002a2dea009c00b001a50fc2f38389011e1b040038191025200043a480e7286a009c3df80150026011c5c640138e92039ca1f86c1286a009c3df8015155e1ba44b589990bce004a00ac183287e0e240ac81cf154a378456d4013917a0b6c96a400d832204a40008007155e25a44b5899912c21d24073941d001600345ae88bd07222d5c00980270a46110c03887190dd2444a009d435223247fc02a8442801b04a417981170ada2abc4b49205027a25844b389350e92039ca0e85e702b24f340139435223248cc22187850ba6149c04180b1002a1e148b2800f16aa59bc9d9801b103258ba005c03b000e0d540008007287a002c0ca8bb08017000408b82f3000e012c2b68aaf283a28e44b4897116c6481448d813d07420e9c03c835904f252440068027286a110c2e9800a801b0c6c352820c8017001c000874901ce044455789690bce148c01380310f6a49b400987850a9253cc4964001832a001c019806306aa00840198063000e2d1c00085230886443c4b8891b13de05640058b4900fa32543688b4f06b2000c3df8fff011e37848b492e100465092005c5230886443c4b3919714b22d3c56e8785032204a42b380390d92056436a804f001a2d040db800b0e8a049a006c6a50636148c221910f12ce465c52c8b4f15ba1e2c3c281910252159c01c86370d921c843e889ef13da05642f2800d0daa1b340278b410372175403d840d23c21fe42a089eb0cb24c3405690b8804300cc0318007168e00042918443221e25a44978965236a064409485670b8e1f444f6800d16760d4469989970d9218dc3c2878b1c8e2d240108b4f2b0a302c080818124321ba435782f104f21ea429c87b7257a1a94048930d001e130c20d80ad0131008629184431c8e4f345a44001806627bc0318007004e01040ca8b470b8615aca1d896712d225c449a919712c2246c0c8812905f200ac1d083a706b2011422185d3010602c403680511676265c45e8785168629b48b283c7001e132c000913f00422d02036c007004e2d1ca1d89711236018c17c83a704f225a44b08965236a15ac5a7803128fa00e499596050d921cc43748675295501460ac85e5102250fc78886c500fe151cb4d865c808b018c3c783752b7a519440f87df169e2cec3d48731294e4ed2020c03300c60d540034033800e06440ca812929c60284afc802700620be4b40402b81ce043c9158442800f01b45a6800700a2009a003c033000e2ef4020802b175e00245da8195184e2cda015c0330ae61f44099802b05e2001c5de80410bce00c40368b4d06c6011463a879104f22a8496c86750f0a110c97785d3021e130c39a80831a921db45da406d860a00aa02ac78522ca003a015c02b006704a40ce806c8057001c01980a7176a01540ac8027177a010417c8195175e00ac1b18b4d257602ec05a8cae805701540038bbd0066029c0ca8baf176a009c020969718ea00ac1d2873526b62d82053c0550066009c0038bbd00820024140803100da0be482890970732426c1c58385169a202c5b0406d975e01540bd8007007a010202acb370066009c02a8009017d015659b8033004e001c5de804100aa2d84060812910d2585c5a64055800e2ef4020814f176900ce019805500da01045da8007177a2d840a78b3680db001c5de805516c257e45a6928113aa477c2918443221e06545d7402b870a0654015909a80ab01345a6805180662ed40038bbd0082148c2218051175e16fc2b09447166e064409480a7008901460038bbd033a04a40289331053d014602082f3000e2ef41b189132c4500ee0c88128806700cc5a695f9000e2ef40048baf0a46110c0198b4d166e55ec0268b608067001c5de87b900820d8c0048baf0e42176c291844309f616fc2b0910f288e25944b48b3711e246d49028191236220c4094880905e6045c6b5813d133a24ac07588cb07da0fa2003c06d175e02f4094856d00762cdc45e8b9d000e443c9778a450886132c5c8810f00a9001e02080bd0252) (q (ReplayFast.packedGroup 6 0x140038b3b2cf6476c013915b12ca2abc5a3817d003e0542006c007000600040998005001a0d84179800b0029003600b85e30002279c006815f1022006c2218f11003a05f40308575282a51ac36282992d36006200ec0030266007200dc0170002000c09980070a1600b40be80b6801b000c0028001000e2c94a0e8b3102fa003200bc003000a0bcc003801710020d8c3dc8536802f001400182f3000e000459c8013001604cc00ac28b00221e1400b4011800604cc00080152b1e00b2001c00b000a000400381290006004400d80af169e2ce40a98361004e148c04584431726443ca1189670b362fb200dc1290206002c0ce8b47000e00140018bb12b02273c8cb88010042009c50f8011154e29cc5c540118252000c0ce800b000235640948003001600140008007015e2d3c59c8b6302a61ebc00880268007006c00180268037006c0ce800b000a000400380ef1646030c3da40038036148c22192ab221e25c448d85850f7e040c18e83f1000a001c1aa8023004a32843688c950ffe000c1ac88e50e310096005800500022ccc5a4808b0f5e2d72011c005000e0d54371804700061b445c6401b80020674598800b168e008401392ab00362eaa010c001033a2cc40058b47023600141b0800705ea030c00bc35501710056002800706aa110c0058005000e005400b801b00422cecb3d806f004e05f45a34021802e006c099800700e6002c002800102be204400e85e702fa009c652878f05f200ac4e481cf1d1211641de90c6803b0004016401b800e017c0024017822a04cc00385c7000a000400b801b0f761e3c013817d0059006e00580010035005e005800505f20bcc0138c9f169100562218133001600140008015002e0bcc00dcb49001200b200bc013001600148e083a11536244c0048b4726622ec200ac013022a00540034013801600141b08365169d002e00080130012002c3e880b3000a001c00b817d064a028c11640178016000400b804d1649005e005801302fa000400b804d0145005e005801300b6045400380090fa202cc00ac45b0009004e0058001005a040c00a8013000a001c00585230886443c4b39197026602bc9048a930f0a4f7c0628b62802b001c00585230886171c000802d020604949bd9209062600145988b5b06a20d740ab80130f0a24241438c3503c20ada009c12505660faa005c005000e009c000800b0252067406180131662339450f8015176259cc1838103154a005c5ad815f052200740e787d523c5005e4c589cf232e0d444dd8a230442207a00ac00b2b9604a2009c0270002002c094819d0186001400380ef0b8615ac983803d12ce465c8e680811649002e0028027000204cc17c802d0012002c006400f800a2a5c003400d8012009c00282f9000e00040068b5d2c422cca006c09f014a02da005c005000e492c0179680800b002c01380a1000a00342c58096801b0014050800d24960162006c007001200fc368800b000a009c03580a1100e0d4c0018611174627d4327864d0c963bdc2218e6901ce019a002c00b004e000402480a1000e018c006800900ea00fc368800500b20d4c1b380350006003c5d18af90cfe42ba002c007001a002401f86d1001601ac050807500020124031811b004e00142ee807728d60a1c14c8013002a1534a37401582be17542f187c913d5004e0ce812905ee15cc3d884510c5a1bec22184fb0b8e1e3ca4b856528ca010c4d589ad136a23c4290919708720b5c40e813d0cc62014401925527d100360058027000e027404b400b800a000402480a102fa015c005808b00b1002e0068037001600fc050817d000e015c00285d506a63204368809b0006157c2b0838d18b6110a006c0a102fa015c3df80010092003403185230886004ca068058802723a4050400d81421efc00688e900b1003600580a102fa001c3df8005001a0494189929d007e015c2e1800f010a294a006c00b007e02840be800700ae170c6348128801702840be80072d4a0272002c001009201ac050800700a6002c261800500ca05f402b808d098e0ff401b400580a6028400285e7098e02340498037013a0fdc0c3896f0e1601642d785b50952160c1ac94d30251002e02980010092002c0138005004e000407780488017001c02985c900d602840058063018a0284925805902fa015c0038129257e259cb529197157600fa005c0a102fa015c3df800700a6172400080490a46110c2b0942712ce1a2c00580e702064e4c2898129001e1e1400b8668801702840be80570a46110ca13896522b60004024937300b2028403585cd194d000600380010582002c0ca809d0136025c0328013002a0234006401580d602840ac81cf154a0d4c02c881102221e92006c0070016000416080a1032a027401f80530d9e015c04b80650a46110ca13896b1332259c49a81910252045c009800d0136005402c83890052006c6a282350dd9006e286823508c50056003800b00020b040508195013a00fc02986cf012e019402b81910252045c009800d0a46110c2e18159100e35142868989030a00da006c19500ae0644094856d0a46110c04e803f0b86026c0ac800d039e014c04680d30d9e01a44b3868b1a7e1e1400a400d81421efc0358195013a006c043808d01120214055800d154a12dc2c085090c71006e2918443032a) (ReplayFast.packedGroup 2 0x6002c0028001000e003459180150026009c07782f9168e00240078b49169e0184008946b0f0a0a9c1aa89c92121004e00e800b001a0004591800302660a2c00280070bce00240be8a9b0026116a00ac00b0002003459180030266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41536 : (runProg 6 (evenMask 217) (s41536,get4 s41536 0) p41536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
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
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h72 h78 h80 h84 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3108 45),Z7562,(R u1 Z3 1)⟩,⟨(R u84 Z1034 84),(R (R Z4011 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z1830 107),Z5026,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2495 49),Z6402,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3339,(R Z7687 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z4484,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z1987,Z5306,Z1987,Z1987⟩,⟨Z2649,(R Z6587 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z496 78),Z3587,(R Z7845 u64 64),(R u78 Z496 78)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z4716 u126 126),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5738,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2816,Z6886,Z2816,Z2816⟩⟩,⟨⟨(R Z747 u16 16),Z3794,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1610,(R (R Z4873 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u107 Z2276 107),Z5982,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u113 Z2937 113),(R Z7030 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3181 u64 64),Z7591,(R u65 Z25 65)⟩,⟨(R u22 Z1099 22),(R (R Z4031 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1863,(R Z5052 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3417,Z7754,(R u65 Z225 65)⟩,⟨Z1306,Z4544,Z1306,Z1306⟩,⟨Z2015,Z5664,Z2015,Z2015⟩,⟨(R u84 Z2670 84),Z6630,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u107 Z545 107),Z3633,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1458,(R (R Z4750 u8 8) u72 72),Z1458,Z1458⟩,⟨Z2203,Z5763,Z2203,Z2203⟩,⟨Z2840,(R Z6950 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z3843,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z4889 u8 8) u72 72),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6058,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2987 90),Z7234,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3255,(R Z7634 u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1115 22),Z4076,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 Z1899 45),Z5260,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2532 49),Z6472,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3489,(R Z7782 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨Z1360,Z4588,Z1360,Z1360⟩,⟨Z2048,Z5688,Z2048,Z2048⟩,⟨(R u113 Z2720 113),(R Z6712 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z596 80),Z3684,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1510,(R (R Z4841 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2226 107),(R Z5784 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2868,Z6971,Z2868,Z2868⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z3875,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4926,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),Z6132,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3033 107),Z7426,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3313 u126 126),(R (R Z7659 u64 64) u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z1189 87),Z4210,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1965,Z5281,Z1965,Z1965⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3547,Z7809,(R u65 Z440 65)⟩,⟨Z1398,Z4652,Z1398,Z1398⟩,⟨Z2078,Z5713,Z2078,Z2078⟩,⟨(R Z2783 u86 86),Z6825,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u109 Z657 109),Z3739,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1578,Z1578⟩,⟨(R u43 Z2243 43),Z5854,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2886,Z6993,Z2886,Z2886⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z3974 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1778,Z5003,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6300,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3075 u64 64),(R Z7478 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3119 45),(R Z7569 u94 94),(R u1 Z8 1)⟩,⟨(R u84 Z1038 84),(R (R Z4015 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1841,Z5032,Z1841,Z1841⟩,⟨(R u49 Z2500 49),(R Z6414 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3357,(R (R Z7704 u64 64) u94 94),(R u84 Z175 84)⟩,⟨(R Z1275 u26 26),Z4496,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1991,(R Z5310 u126 126),Z1991,Z1991⟩,⟨(R Z2653 u20 20),(R Z6594 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u90 Z501 90),Z3596,(R Z7851 u64 64),(R u90 Z501 90)⟩,⟨(R u90 Z1443 90),(R (R Z4734 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5744,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2820 87),(R Z6908 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u80 Z755 80),Z3800,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1614,(R (R Z4877 u8 8) u72 72),Z1614,Z1614⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2949,(R Z7073 u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3229,(R Z7599 u94 94),(R u65 Z29 65)⟩,⟨(R u22 Z1103 22),(R (R Z4036 u8 8) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1876,(R Z5056 u126 126),Z1876,Z1876⟩,⟨(R u113 Z2520 113),(R Z6448 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3432,(R Z7765 u64 64),(R u65 Z233 65)⟩,⟨(R u90 Z1341 90),Z4556,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2021,Z5668,Z2021,Z2021⟩,⟨(R u84 Z2674 84),Z6662,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u107 Z554 107),Z3641,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1468,(R (R Z4775 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u43 Z2210 43),Z5771,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2846,Z6959,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1657 80),(R (R Z4893 u8 8) u72 72),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2319 109),(R Z6068 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,(R (R Z7264 u64 64) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3262,(R Z7643 u94 94),(R u65 Z63 65)⟩,⟨(R u87 Z1177 87),Z4088,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1925 109),Z5265,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2552 113),Z6482,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3496,(R (R Z7786 u64 64) u94 94),(R Z326 u23 23)⟩,⟨Z1367,Z4606,Z1367,Z1367⟩,⟨Z2052,Z5697,Z2052,Z2052⟩,⟨Z2734,Z6725,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z608 80),Z3710,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1516 u94 94),(R (R Z4845 u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2230 107),Z5802,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2872,Z6975,Z2872,Z2872⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z3879,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1742,Z4932,Z1742,Z1742⟩,⟨(R u45 Z2337 45),Z6182,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3042 107),Z7432,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7664,(R u65 Z115 65)⟩,⟨(R u87 Z1193 87),Z4220,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,Z5288,Z1969,Z1969⟩,⟨(R u113 Z2604 113),(R Z6568 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z463,Z3557,Z7819,Z463⟩,⟨Z1409,Z4676,Z1409,Z1409⟩,⟨Z2086,Z5718,Z2086,Z2086⟩,⟨Z2787,(R Z6850 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z664 109),Z3760,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1585,(R (R Z4861 u8 8) u72 72),Z1585,Z1585⟩,⟨(R u43 Z2247 43),(R Z5860 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2890,(R Z7002 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z3983 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1782,Z5008,Z1782,Z1782⟩,⟨(R Z2456 u64 64),(R Z6316 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3089,Z7484,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3147 109),Z7573,(R u1 Z14 1)⟩,⟨(R Z1068 u23 23),(R (R Z4021 u8 8) u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1850,Z5044,Z1850,Z1850⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3375,(R Z7735 u94 94),(R u84 Z183 84)⟩,⟨(R u90 Z1281 90),Z4518,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1995,Z5654,Z1995,Z1995⟩,⟨(R u84 Z2661 84),(R (R Z6599 u64 64) u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u90 Z505 90),Z3613,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u84 Z1448 84),(R (R Z4742 u8 8) u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2177,(R Z5748 u126 126),Z2177,Z2177⟩,⟨Z2827,(R Z6937 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3823,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u87 Z1618 87),(R (R (R Z4881 u8 8) u72 72) u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2306 45),(R Z6028 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2960,(R Z7141 u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z35,(R Z3236 u64 64),(R Z7603 u94 94),Z35⟩,⟨(R u22 Z1107 22),(R (R (R Z4041 u8 8) u72 72) u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1885,Z5250,Z1885,Z1885⟩,⟨(R u49 Z2524 49),(R Z6457 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3439,(R Z7772 u94 94),Z247⟩,⟨(R u90 Z1348 90),Z4568,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2029,Z5672,Z2029,Z2029⟩,⟨(R u49 Z2688 49),Z6682,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,Z3656,Z559,Z559⟩,⟨Z1477,(R (R Z4779 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u43 Z2216 43),Z5776,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2853,Z6963,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1668 80),(R (R Z4897 u8 8) u72 72),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3009 43),(R Z7289 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3297,(R Z7651 u64 64),(R u65 Z67 65)⟩,⟨(R u87 Z1181 87),Z4104,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1943,Z5270,Z1943,Z1943⟩,⟨(R u113 Z2556 113),(R Z6490 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3503,(R (R Z7790 u64 64) u94 94),(R u87 Z343 87)⟩,⟨Z1381,(R Z4616 u126 126),Z1381,Z1381⟩,⟨Z2060,Z5704,Z2060,Z2060⟩,⟨(R u22 Z2749 22),(R Z6792 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨Z1523,(R (R Z4849 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u107 Z2235 107),Z5810,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2877,Z6979,Z2877,Z2877⟩⟩,⟨⟨(R u84 Z971 84),Z3883,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,Z4991,Z1755,Z1755⟩,⟨(R u109 Z2360 109),(R Z6198 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3052,(R Z7456 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,(R Z7672 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1197 87),Z4236,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1976,Z5294,Z1976,Z1976⟩,⟨(R u113 Z2617 113),(R Z6576 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3572,(R Z7826 u64 64),(R Z483 u26 26)⟩,⟨Z1413,Z4696,Z1413,Z1413⟩,⟨(R Z2097 u72 72),(R Z5723 u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2795,Z6863,Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3764,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1599,(R (R Z4865 u8 8) u72 72),Z1599,Z1599⟩,⟨(R u43 Z2251 43),(R Z5866 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u49 Z2898 49),(R Z7006 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4003 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u43 Z1801 43),Z5012,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6346 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3097,(R Z7503 u94 94),Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3176,(R Z7577 u64 64),(R u65 Z21 65)⟩,⟨(R Z1093 u86 86),(R (R Z4026 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1856,Z5048,Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3388,Z7744,(R u1 Z195 1)⟩,⟨(R u90 Z1287 90),Z4534,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2003,Z5660,Z2003,Z2003⟩,⟨Z2666,Z6612,Z2666,Z2666⟩⟩,⟨⟨(R u43 Z525 43),Z3618,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z4746 u8 8) u72 72),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2198,(R Z5752 u126 126),Z2198,Z2198⟩,⟨(R u87 Z2831 87),Z6942,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u80 Z810 80),Z3829,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1627,(R (R Z4885 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u45 Z2310 45),Z6050,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2972 u26 26),(R Z7218 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3242,Z7619,(R u1 Z39 1)⟩,⟨(R u22 Z1111 22),(R (R Z4046 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1889,(R Z5256 u126 126),Z1889,Z1889⟩,⟨(R u49 Z2528 49),Z6464,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3464,(R Z7777 u94 94),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4580,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2043,Z5680,Z2043,Z2043⟩,⟨(R u113 Z2713 113),(R Z6698 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3675,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,(R (R Z4783 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u43 Z2222 43),Z5780,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2864 u64 64),Z6967,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z3866,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1678,(R (R (R Z4901 u8 8) u72 72) u126 126),Z1678,Z1678⟩,⟨(R u109 Z2327 109),(R Z6100 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3018 43),Z7417,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3308,(R Z7655 u94 94),(R u65 Z71 65)⟩,⟨(R u87 Z1185 87),(R Z4116 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1956,(R Z5275 u126 126),Z1956,Z1956⟩,⟨Z2575,(R Z6534 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z348 u72 72),Z3521,(R (R Z7795 u64 64) u94 94),(R Z348 u72 72)⟩,⟨Z1385,Z4632,Z1385,Z1385⟩,⟨(R Z2072 u8 8),Z5708,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2763,Z6812,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3724,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R (R Z4853 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u107 Z2239 107),(R Z5830 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2881,Z6984,Z2881,Z2881⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z3894 u8 8) u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1770,Z4998,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6210,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3067,(R (R Z7460 u64 64) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z141,Z3325,(R Z7681 u64 64),Z141⟩,⟨Z1201,Z4252,Z1201,Z1201⟩,⟨Z1982,(R Z5301 u126 126),Z1982,Z1982⟩,⟨Z2634,(R Z6582 u94 94),Z2634,Z2634⟩⟩,⟨⟨(R u90 Z488 90),Z3581,Z7838,(R u90 Z488 90)⟩,⟨Z1432,(R Z4703 u126 126),Z1432,Z1432⟩,⟨(R Z2101 u72 72),Z5731,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2811 u23 23),Z6872,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z3771,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u87 Z1603 87),(R (R Z4869 u8 8) u72 72),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2271 107),Z5870,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2924 113),(R Z7015 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4007 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1818 107),Z5018,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2482,(R Z6366 u94 94),Z2482,Z2482⟩,⟨Z3102,(R (R Z7538 u64 64) u94 94),Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3111 45),(R Z7563 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1035 84),(R (R Z4012 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,(R Z5027 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2496 49),Z6404,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3351,Z7691,(R Z165 u20 20)⟩,⟨(R u87 Z1236 87),Z4488,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1988,Z5307,Z1988,Z1988⟩,⟨(R Z2650 u20 20),(R Z6588 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3589,(R Z7847 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1440 90),Z4720,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5740,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2817 87),Z6897,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z748 u16 16),Z3795,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1611,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1611,Z1611⟩,⟨(R u107 Z2277 107),(R Z5994 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2942,Z7032,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3182 u64 64),Z7593,(R u65 Z26 65)⟩,⟨(R u22 Z1100 22),(R (R Z4032 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1867,Z5053,Z1867,Z1867⟩,⟨(R u113 Z2517 113),Z6442,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3418,Z7755,(R u65 Z226 65)⟩,⟨(R u90 Z1335 90),(R Z4548 u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2017,Z5665,Z2017,Z2017⟩,⟨Z2671,Z6638,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z547 107),Z3635,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u84 Z1459 84),(R (R Z4772 u8 8) u72 72),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨Z2204,Z5764,Z2204,Z2204⟩,⟨Z2841,Z6951,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3845,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z4890 u8 8) u72 72),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2988 90),(R Z7237 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3258,Z7635,(R u1 Z44 1)⟩,⟨(R u22 Z1119 22),Z4078,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u45 Z1904 45),Z5262,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2549 113),Z6474,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3491,(R Z7783 u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨Z1361,Z4592,Z1361,Z1361⟩,⟨Z2049,(R Z5691 u126 126),Z2049,Z2049⟩,⟨(R u113 Z2725 113),Z6718,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z602 80),Z3694,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1513 u94 94),(R (R Z4842 u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2227 107),Z5785,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,Z6972,Z2869,Z2869⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z3876,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4928,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2332 45),(R Z6134 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3035 107),Z7428,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3314 u126 126),Z7661,(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),Z4212,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1966,Z5282,Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6554,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3550,Z7812,(R u65 Z449 65)⟩,⟨Z1399,Z4656,Z1399,Z1399⟩,⟨Z2080,Z5714,Z2080,Z2080⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z6828 u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z3756,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1579,(R (R Z4858 u8 8) u72 72),Z1579,Z1579⟩,⟨(R u43 Z2244 43),(R Z5855 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2887,Z6997,Z2887,Z2887⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z3975 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1779,Z5004,Z1779,Z1779⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6302,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3077 u64 64),Z7479,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3121 45),Z7570,(R u1 Z9 1)⟩,⟨(R u84 Z1040 84),(R (R Z4016 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1843,(R Z5034 u126 126),Z1843,Z1843⟩,⟨(R u49 Z2505 49),(R Z6416 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3359,Z7708,Z176⟩,⟨(R Z1276 u26 26),(R Z4508 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1992,Z5311,Z1992,Z1992⟩,⟨(R Z2654 u20 20),(R Z6596 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3599,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1444 84),(R (R Z4739 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2155,(R Z5745 u126 126),Z2155,Z2155⟩,⟨Z2821,Z6913,Z2821,Z2821⟩⟩,⟨⟨(R u80 Z758 80),Z3811,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u87 Z1615 87),(R (R Z4878 u8 8) u72 72),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2299 45),Z6007,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2952,Z7078,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3232 u64 64),(R Z7600 u94 94),(R u65 Z30 65)⟩,⟨(R u22 Z1104 22),(R (R Z4038 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1879,Z5247,Z1879,Z1879⟩,⟨(R u113 Z2521 113),Z6450,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3433,(R Z7769 u94 94),(R u65 Z237 65)⟩,⟨(R u90 Z1342 90),Z4560,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2022,Z5669,Z2022,Z2022⟩,⟨Z2675,Z6666,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z556 107),Z3644,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1469,(R (R Z4776 u8 8) u72 72),Z1469,Z1469⟩,⟨(R u43 Z2212 43),(R Z5772 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2847,Z6960,Z2847,Z2847⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1659 80),(R (R Z4894 u8 8) u72 72),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2320 109),Z6070,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3002 43),Z7279,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,Z7646,(R u65 Z64 65)⟩,⟨(R u87 Z1178 87),Z4092,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1930 109),(R Z5266 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2553 113),Z6484,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3498,(R Z7787 u94 94),(R u87 Z340 87)⟩,⟨Z1368,Z4608,Z1368,Z1368⟩,⟨Z2054,Z5699,Z2054,Z2054⟩,⟨Z2742,Z6742,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z609 80),Z3712,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1517 u94 94),(R (R Z4846 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2232 107),Z5803,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2874,Z6976,Z2874,Z2874⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z3880,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1748,Z4934,Z1748,Z1748⟩,⟨(R u109 Z2356 109),Z6184,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3044 107),(R Z7433 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,(R Z7666 u64 64),(R u65 Z116 65)⟩,⟨(R u87 Z1194 87),Z4224,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1970,Z5289,Z1970,Z1970⟩,⟨(R u113 Z2605 113),(R Z6570 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z474,Z3559,Z7821,Z474⟩,⟨Z1410,Z4680,Z1410,Z1410⟩,⟨Z2087,Z5720,Z2087,Z2087⟩,⟨Z2789,(R Z6852 u94 94),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3761,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1588,(R (R Z4862 u8 8) u72 72),Z1588,Z1588⟩,⟨(R u43 Z2248 43),(R Z5862 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2891,(R Z7003 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z3984 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1784,Z5009,Z1784,Z1784⟩,⟨(R Z2457 u16 16),Z6320,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3090,(R Z7485 u64 64),Z3090,Z3090⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3150 109),Z7574,(R u1 Z18 1)⟩,⟨(R u87 Z1082 87),(R (R Z4023 u8 8) u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1851,(R Z5045 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3382,(R Z7737 u94 94),(R u84 Z187 84)⟩,⟨(R u90 Z1283 90),Z4520,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1996,Z5655,Z1996,Z1996⟩,⟨(R u84 Z2663 84),(R (R Z6600 u64 64) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z512,Z3614,Z512,Z512⟩,⟨Z1449,(R (R Z4743 u8 8) u72 72),Z1449,Z1449⟩,⟨Z2178,Z5749,Z2178,Z2178⟩,⟨(R u87 Z2828 87),Z6938,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3825,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1621,(R (R Z4882 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u45 Z2307 45),Z6042,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2963,(R (R Z7144 u64 64) u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3238,(R (R Z7604 u64 64) u94 94),(R u1 Z36 1)⟩,⟨(R u22 Z1108 22),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1886,Z5252,Z1886,Z1886⟩,⟨(R u49 Z2525 49),(R Z6458 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3460,(R Z7773 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1349 90),Z4570,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2032,Z5674,Z2032,Z2032⟩,⟨(R u49 Z2694 49),(R Z6688 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,Z3671,Z565,Z565⟩,⟨Z1489,(R (R Z4780 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u43 Z2217 43),(R Z5777 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2856,Z6964,Z2856,Z2856⟩⟩,⟨⟨Z883,Z3862,Z883,Z883⟩,⟨(R u80 Z1670 80),(R (R Z4898 u8 8) u72 72),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3011 43),(R Z7402 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3298,(R Z7652 u94 94),(R u65 Z68 65)⟩,⟨(R u87 Z1182 87),Z4108,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1946,Z5271,Z1946,Z1946⟩,⟨(R u113 Z2557 113),(R Z6492 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z344,Z3505,(R Z7791 u94 94),Z344⟩,⟨Z1382,Z4617,Z1382,Z1382⟩,⟨Z2061,(R Z5705 u126 126),Z2061,Z2061⟩,⟨(R u22 Z2750 22),Z6800,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u45 Z631 45),Z3718,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u22 Z1528 22),(R (R Z4850 u8 8) u72 72),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2236 107),(R Z5814 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2878,Z6980,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z972 84),Z3884,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1756,Z4992,Z1756,Z1756⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6200 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3054,(R Z7457 u94 94),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3322,Z7674,(R u65 Z126 65)⟩,⟨(R u87 Z1198 87),Z4240,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1979,(R Z5296 u126 126),Z1979,Z1979⟩,⟨Z2626,(R Z6577 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3575,(R Z7829 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,Z4700,Z1419,Z1419⟩,⟨(R Z2098 u72 72),Z5727,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2801,Z6869,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3765,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u87 Z1600 87),(R (R (R Z4866 u8 8) u72 72) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 Z2252 43),Z5867,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u49 Z2902 49),(R Z7007 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4004 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u43 Z1802 43),Z5013,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u80 Z2479 80),(R Z6348 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3099,Z7506,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3177,(R Z7579 u94 94),(R u65 Z22 65)⟩,⟨(R u22 Z1096 22),(R (R Z4027 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1858,(R Z5049 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3390,(R Z7747 u64 64),(R u1 Z200 1)⟩,⟨(R u90 Z1290 90),Z4536,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2006,(R Z5661 u126 126),Z2006,Z2006⟩,⟨(R u84 Z2667 84),Z6614,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u43 Z531 43),Z3619,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z4747 u8 8) u72 72),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨Z2200,(R Z5759 u126 126),Z2200,Z2200⟩,⟨(R u87 Z2832 87),(R Z6945 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3830,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1630,(R (R Z4886 u8 8) u72 72),Z1630,Z1630⟩,⟨(R u45 Z2311 45),Z6052,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2976 90),Z7223,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3246,(R Z7626 u64 64),(R u1 Z40 1)⟩,⟨(R u22 Z1112 22),(R (R Z4047 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1890,Z5257,Z1890,Z1890⟩,⟨(R u49 Z2529 49),Z6466,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3465,(R Z7778 u94 94),Z300⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4582 u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2044,Z5682,Z2044,Z2044⟩,⟨(R u113 Z2714 113),(R Z6700 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3677,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1506,(R (R Z4838 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u43 Z2223 43),(R Z5781 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2865 u64 64),Z6968,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z929 90),Z3868,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4902 u8 8) u72 72),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2328 109),Z6118,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3019 43),Z7419,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨Z87,Z3310,(R Z7656 u94 94),Z87⟩,⟨(R u87 Z1186 87),Z4120,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1959,Z5276,Z1959,Z1959⟩,⟨(R u49 Z2576 49),(R Z6536 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3522,(R (R Z7796 u64 64) u94 94),Z406⟩,⟨Z1386,Z4636,Z1386,Z1386⟩,⟨(R Z2075 u8 8),Z5709,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2772,Z6814,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3733,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(R (R Z4854 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u107 Z2240 107),Z5831,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2882,Z6986,Z2882,Z2882⟩⟩,⟨⟨Z982,(R (R Z3895 u8 8) u72 72),Z982,Z982⟩,⟨Z1772,Z4999,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6218,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3072,Z7464,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z156,Z3326,Z7683,Z156⟩,⟨(R u22 Z1216 22),Z4474,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1984,Z5302,Z1984,Z1984⟩,⟨Z2639,(R Z6584 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3582,(R Z7839 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4704 u126 126),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5733,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2812 u23 23),(R Z6873 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z724,Z3773,Z724,Z724⟩,⟨Z1605,(R (R Z4870 u8 8) u72 72),Z1605,Z1605⟩,⟨(R u107 Z2272 107),(R Z5871 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2928 113),Z7018,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4008 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1819 107),(R Z5019 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3103,Z7542,Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3113 45),Z7567,(R u1 Z5 1)⟩,⟨(R u84 Z1036 84),(R (R Z4013 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1837,Z5028,Z1837,Z1837⟩,⟨(R u49 Z2497 49),Z6406,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3352,(R Z7699 u94 94),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1245 84),Z4492,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1989,(R Z5308 u126 126),Z1989,Z1989⟩,⟨(R Z2651 u20 20),(R Z6590 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z498 78),Z3591,(R Z7848 u64 64),(R u78 Z498 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z4724 u126 126),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5742,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2818,Z6904,Z2818,Z2818⟩⟩,⟨⟨(R Z749 u16 16),Z3797,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1612 87),(R (R Z4875 u8 8) u72 72),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u107 Z2278 107),Z5998,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2946,(R Z7033 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3184 u64 64),(R Z7597 u94 94),(R u65 Z27 65)⟩,⟨(R u22 Z1101 22),(R (R Z4033 u8 8) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1869,(R Z5054 u126 126),Z1869,Z1869⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3420,Z7759,(R u65 Z227 65)⟩,⟨(R u90 Z1336 90),Z4552,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2018,Z5666,Z2018,Z2018⟩,⟨(R u84 Z2672 84),(R Z6650 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u107 Z548 107),Z3637,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R (R Z4773 u8 8) u72 72),Z1466,Z1466⟩,⟨Z2205,(R Z5766 u126 126),Z2205,Z2205⟩,⟨Z2843,Z6955,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3847,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z4891 u8 8) u72 72),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2316 109),(R Z6065 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2992 90),(R Z7260 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3260,Z7639,(R u1 Z45 1)⟩,⟨(R u87 Z1175 87),Z4080,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1918 109),Z5263,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3493,(R Z7784 u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨Z1362,Z4600,Z1362,Z1362⟩,⟨Z2050,Z5693,Z2050,Z2050⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z603 80),Z3707,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1514 u94 94),(R (R Z4843 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2228 107),(R Z5788 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2870,(R Z6973 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R Z960 u20 20),Z3877,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4929,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6136 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3037 107),Z7429,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3315,Z7662,(R u1 Z101 1)⟩,⟨(R u87 Z1191 87),Z4216,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1967,(R Z5283 u126 126),Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6556,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3553,(R Z7814 u64 64),Z455⟩,⟨Z1407,(R Z4668 u126 126),Z1407,Z1407⟩,⟨Z2081,(R Z5715 u126 126),Z2081,Z2081⟩,⟨(R (R Z2785 u86 86) u126 126),Z6833,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z3758,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1582,(R (R Z4859 u8 8) u72 72),Z1582,Z1582⟩,⟨(R u43 Z2245 43),Z5856,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2888,(R Z7000 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z3976 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1780,Z5006,Z1780,Z1780⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6304,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3078 u64 64),(R Z7482 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3143 109),Z7571,(R u1 Z11 1)⟩,⟨(R u84 Z1041 84),(R (R Z4019 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1847,Z5042,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3372,Z7719,(R u84 Z177 84)⟩,⟨(R Z1278 u26 26),Z4512,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1993,(R Z5312 u126 126),Z1993,Z1993⟩,⟨Z2659,(R (R Z6597 u64 64) u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z503 78),Z3601,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1446,(R (R Z4740 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2175,Z5746,Z2175,Z2175⟩,⟨(R u87 Z2822 87),Z6933,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z764,Z3818,Z764,Z764⟩,⟨(R u87 Z1616 87),(R (R Z4879 u8 8) u72 72),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2300 45),Z6008,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2957,(R Z7081 u64 64),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),(R Z7601 u94 94),(R u65 Z32 65)⟩,⟨(R u22 Z1105 22),(R (R Z4039 u8 8) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1880,Z5248,Z1880,Z1880⟩,⟨Z2522,Z6454,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3434,(R Z7770 u94 94),(R u65 Z239 65)⟩,⟨(R u90 Z1343 90),Z4562,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2025,(R Z5670 u126 126),Z2025,Z2025⟩,⟨Z2681,Z6674,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3653,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1470,(R (R Z4777 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u43 Z2213 43),Z5774,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2850,Z6961,Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3859,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1660,(R (R Z4895 u8 8) u72 72),Z1660,Z1660⟩,⟨(R u109 Z2321 109),Z6072,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3005 43),Z7283,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3295,Z7647,(R u65 Z65 65)⟩,⟨(R u87 Z1179 87),Z4100,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1931 109),Z5267,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2554 113),Z6486,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z341,Z3500,(R Z7788 u94 94),Z341⟩,⟨Z1369,Z4612,Z1369,Z1369⟩,⟨Z2055,(R Z5700 u126 126),Z2055,Z2055⟩,⟨(R u22 Z2743 22),Z6758,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u80 Z610 80),Z3713,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1518,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2233 107),(R Z5805 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2875,Z6977,Z2875,Z2875⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z3881,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1749,(R Z4935 u126 126),Z1749,Z1749⟩,⟨(R u109 Z2357 109),Z6186,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3045 107),(R Z7453 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,Z7668,(R u65 Z117 65)⟩,⟨(R u87 Z1195 87),Z4228,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1973,(R Z5290 u126 126),Z1973,Z1973⟩,⟨(R u113 Z2612 113),(R Z6572 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3560,(R Z7822 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,Z4684,Z1411,Z1411⟩,⟨Z2089,Z5721,Z2089,Z2089⟩,⟨Z2790,(R (R Z6855 u64 64) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3762,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1591,(R (R Z4863 u8 8) u72 72),Z1591,Z1591⟩,⟨(R u43 Z2249 43),(R Z5864 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2892,(R Z7004 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4001 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u43 Z1789 43),(R Z5010 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6334,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3091,(R Z7487 u64 64),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3151 109),Z7575,(R u65 Z19 65)⟩,⟨(R u87 Z1083 87),(R (R Z4024 u8 8) u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1852,Z5046,Z1852,Z1852⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3384,(R Z7739 u94 94),(R Z189 u72 72)⟩,⟨(R u90 Z1284 90),Z4524,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2000,Z5657,Z2000,Z2000⟩,⟨(R u84 Z2664 84),Z6602,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3615,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z4744 u8 8) u72 72),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2195,(R Z5750 u126 126),Z2195,Z2195⟩,⟨(R u87 Z2829 87),Z6940,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3826,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1625,(R (R Z4883 u8 8) u72 72),Z1625,Z1625⟩,⟨(R u45 Z2308 45),Z6044,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2968 u26 26),Z7211,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3239,Z7608,(R u1 Z37 1)⟩,⟨(R u22 Z1109 22),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1887,Z5253,Z1887,Z1887⟩,⟨(R u49 Z2526 49),(R Z6460 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3462,(R Z7774 u94 94),(R u78 Z282 78)⟩,⟨(R u90 Z1353 90),Z4572,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2038,Z5675,Z2038,Z2038⟩,⟨(R u113 Z2708 113),Z6690,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,Z3672,Z568,Z568⟩,⟨Z1490,(R (R Z4781 u8 8) u72 72),Z1490,Z1490⟩,⟨(R u43 Z2218 43),Z5778,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2859,Z6965,Z2859,Z2859⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z3863,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u80 Z1671 80),(R (R (R Z4899 u8 8) u72 72) u126 126),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 Z2325 109),Z6094,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3015 43),Z7411,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3299,(R Z7653 u94 94),(R u65 Z69 65)⟩,⟨(R u87 Z1183 87),Z4112,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1949,Z5272,Z1949,Z1949⟩,⟨(R u113 Z2558 113),(R Z6498 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3506,(R Z7792 u94 94),(R u87 Z345 87)⟩,⟨Z1383,Z4619,Z1383,Z1383⟩,⟨Z2063,Z5706,Z2063,Z2063⟩,⟨(R u22 Z2754 22),Z6806,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u45 Z633 45),Z3719,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u22 Z1534 22),(R (R Z4851 u8 8) u72 72),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 Z2237 107),(R Z5816 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2879,(R Z6981 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u87 Z979 87),Z3885,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1768,Z4993,Z1768,Z1768⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6202,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3056,(R Z7458 u94 94),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3323,Z7678,(R u65 Z127 65)⟩,⟨(R u87 Z1199 87),(R Z4246 u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1980,Z5298,Z1980,Z1980⟩,⟨Z2628,(R Z6578 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3578,(R Z7832 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(R Z4701 u126 126),Z1420,Z1420⟩,⟨(R Z2099 u72 72),Z5728,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2809 u23 23),Z6870,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3767,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1601,(R (R Z4867 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u107 Z2269 107),(R Z5868 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u49 Z2908 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4005 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1807,Z5015,Z1807,Z1807⟩,⟨(R u80 Z2480 80),Z6350,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3100,(R Z7534 u94 94),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),Z7584,(R u65 Z23 65)⟩,⟨(R u22 Z1097 22),(R (R Z4028 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1859,Z5050,Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6436,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3412,Z7748,(R u1 Z206 1)⟩,⟨Z1292,Z4538,Z1292,Z1292⟩,⟨Z2008,Z5662,Z2008,Z2008⟩,⟨Z2668,Z6616,Z2668,Z2668⟩⟩,⟨⟨Z533,Z3620,Z533,Z533⟩,⟨(R u90 Z1455 90),(R (R Z4748 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2201,Z5760,Z2201,Z2201⟩,⟨(R u87 Z2833 87),Z6946,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3831,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1636,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1636,Z1636⟩,⟨(R u45 Z2312 45),Z6054,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2982 90),(R Z7229 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3250,(R Z7629 u64 64),(R u1 Z41 1)⟩,⟨(R u22 Z1113 22),(R (R Z4048 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u45 Z1892 45),Z5258,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2530 49),Z6468,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,Z3467,(R Z7780 u94 94),Z315⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4584 u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2046,(R Z5685 u126 126),Z2046,Z2046⟩,⟨(R u113 Z2718 113),(R Z6708 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3680,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R (R Z4839 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u43 Z2224 43),Z5782,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2866 u64 64),Z6969,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z936,Z3873,Z936,Z936⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨(R u107 Z3028 107),(R Z7422 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z88,(R Z3311 u126 126),(R Z7657 u94 94),Z88⟩,⟨(R u87 Z1187 87),Z4206,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1962,Z5277,Z1962,Z1962⟩,⟨(R u49 Z2578 49),Z6538,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3528,Z7804,(R u1 Z408 1)⟩,⟨Z1387,Z4640,Z1387,Z1387⟩,⟨Z2076,Z5711,Z2076,Z2076⟩,⟨(R Z2781 u126 126),(R Z6820 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3735,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1575,(R (R Z4855 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u107 Z2241 107),Z5834,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2883,Z6988,Z2883,Z2883⟩⟩,⟨⟨(R u84 Z1016 84),Z3906,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1774,(R Z5000 u126 126),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6230 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3073 u64 64),(R Z7473 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3328,(R Z7684 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),Z4476,(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨Z1985,Z5304,Z1985,Z1985⟩,⟨Z2642,(R Z6585 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R u78 Z492 78),Z3585,(R Z7842 u64 64),(R u78 Z492 78)⟩,⟨(R (R Z1435 u20 20) u26 26),Z4708,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5734,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2813 u23 23),(R Z6880 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z738,Z3774,Z738,Z738⟩,⟨(R u87 Z1607 87),(R (R Z4871 u8 8) u72 72),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2273 107),(R Z5872 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2930 113),Z7023,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4009 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u107 Z1827 107),Z5023,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2491 49),Z6394,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3104,Z7548,Z3104,Z3104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u45 Z3115 45),Z7568,(R u1 Z6 1)⟩,⟨(R u84 Z1037 84),(R (R Z4014 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1840,Z5031,Z1840,Z1840⟩,⟨(R u49 Z2499 49),Z6410,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3353,(R Z7701 u94 94),(R (R Z167 u8 8) u20 20)⟩,⟨Z1254,Z4494,Z1254,Z1254⟩,⟨Z1990,Z5309,Z1990,Z1990⟩,⟨(R Z2652 u20 20),(R Z6592 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u90 Z499 90),Z3595,(R Z7850 u64 64),(R u90 Z499 90)⟩,⟨(R u90 Z1442 90),(R Z4732 u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5743,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,Z6905,Z2819,Z2819⟩⟩,⟨⟨Z750,Z3799,Z750,Z750⟩,⟨(R u87 Z1613 87),(R (R Z4876 u8 8) u72 72),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2294,Z6005,Z2294,Z2294⟩,⟨Z2947,(R Z7036 u64 64),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,(R Z7598 u94 94),(R u65 Z28 65)⟩,⟨(R u22 Z1102 22),(R (R Z4035 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1875,Z5055,Z1875,Z1875⟩,⟨(R u113 Z2519 113),(R Z6446 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3427,Z7764,(R u65 Z232 65)⟩,⟨(R u90 Z1337 90),Z4554,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2020,Z5667,Z2020,Z2020⟩,⟨(R u84 Z2673 84),Z6658,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u107 Z551 107),Z3639,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1467,(R (R Z4774 u8 8) u72 72),Z1467,Z1467⟩,⟨Z2206,Z5767,Z2206,Z2206⟩,⟨Z2844,(R Z6958 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z4892 u8 8) u72 72) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),(R Z6066 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2993 u126 126),(R Z7261 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3261,(R Z7642 u64 64),(R u65 Z62 65)⟩,⟨(R u87 Z1176 87),Z4086,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1924 109),Z5264,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3495,(R Z7785 u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨Z1365,Z4604,Z1365,Z1365⟩,⟨Z2051,(R Z5696 u126 126),Z2051,Z2051⟩,⟨Z2731,(R Z6722 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z604 80),Z3708,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1515 u94 94),(R (R Z4844 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2229 107),Z5792,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2871,Z6974,Z2871,Z2871⟩⟩,⟨⟨(R Z962 u23 23),Z3878,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1731,Z4931,Z1731,Z1731⟩,⟨(R u45 Z2335 45),Z6154,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3041 107),Z7430,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3316 u126 126),Z7663,(R u1 Z104 1)⟩,⟨(R u87 Z1192 87),Z4218,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1968,Z5287,Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z6560,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3555,Z7818,Z459⟩,⟨Z1408,Z4672,Z1408,Z1408⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨(R (R Z2786 u86 86) u126 126),Z6842,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z3759,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,(R (R Z4860 u8 8) u72 72),Z1584,Z1584⟩,⟨(R u43 Z2246 43),Z5859,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2889,(R Z7001 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z3982 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1781,Z5007,Z1781,Z1781⟩,⟨Z2435,(R Z6314 u94 94),Z2435,Z2435⟩,⟨Z3079,Z7483,Z3079,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),Z7572,(R u1 Z12 1)⟩,⟨Z1042,(R (R Z4020 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1849,Z5043,Z1849,Z1849⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3373,(R Z7733 u94 94),(R u84 Z181 84)⟩,⟨(R Z1279 u26 26),Z4516,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1994,Z5653,Z1994,Z1994⟩,⟨Z2660,(R (R Z6598 u64 64) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3610,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u84 Z1447 84),(R (R Z4741 u8 8) u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2176,Z5747,Z2176,Z2176⟩,⟨(R u87 Z2823 87),Z6934,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z776,Z3821,Z776,Z776⟩,⟨Z1617,(R (R Z4880 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u45 Z2301 45),Z6014,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2958,(R Z7109 u94 94),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3235 u64 64),(R Z7602 u94 94),(R u65 Z34 65)⟩,⟨(R u22 Z1106 22),(R (R Z4040 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1884,Z5249,Z1884,Z1884⟩,⟨(R u49 Z2523 49),Z6456,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3437,(R Z7771 u94 94),Z244⟩,⟨(R u90 Z1347 90),Z4566,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2026,Z5671,Z2026,Z2026⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3654,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R (R Z4778 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2214 43),Z5775,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2852,(R Z6962 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3860,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1661 80),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2322 109),Z6074,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3007 43),(R Z7286 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3296,Z7648,(R u65 Z66 65)⟩,⟨(R u87 Z1180 87),Z4102,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1939,Z5269,Z1939,Z1939⟩,⟨(R u113 Z2555 113),Z6488,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3501,(R Z7789 u94 94),(R u87 Z342 87)⟩,⟨Z1371,(R Z4614 u126 126),Z1371,Z1371⟩,⟨Z2057,Z5701,Z2057,Z2057⟩,⟨Z2748,Z6787,Z2748,Z2748⟩⟩,⟨⟨Z615,Z3715,Z615,Z615⟩,⟨(R u22 Z1521 22),(R (R Z4848 u8 8) u72 72),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2234 107),Z5806,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2876,Z6978,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z970 84),Z3882,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z4936,Z1754,Z1754⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6188,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3047,(R Z7455 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7669,(R u65 Z118 65)⟩,⟨(R u87 Z1196 87),Z4232,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1975,Z5291,Z1975,Z1975⟩,⟨(R u113 Z2616 113),(R Z6574 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3561,Z7823,(R (R Z482 u14 14) u26 26)⟩,⟨Z1412,(R Z4688 u126 126),Z1412,Z1412⟩,⟨Z2092,Z5722,Z2092,Z2092⟩,⟨Z2793,Z6857,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z702 78),Z3763,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1593 u23 23),(R (R Z4864 u8 8) u72 72),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u43 Z2250 43),Z5865,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2893,(R Z7005 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4002 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1793 43),Z5011,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6336,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3096,(R Z7492 u94 94),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3153 u126 126),Z7576,(R u65 Z20 65)⟩,⟨(R u87 Z1084 87),(R (R Z4025 u8 8) u72 72),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1853,Z5047,Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3385,(R (R Z7740 u64 64) u94 94),Z194⟩,⟨(R u90 Z1286 90),Z4532,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2002,Z5658,Z2002,Z2002⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨(R u43 Z522 43),Z3616,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1452 90),(R (R Z4745 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2196,Z5751,Z2196,Z2196⟩,⟨Z2830,Z6941,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z809 80),Z3828,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1626,(R (R Z4884 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u45 Z2309 45),Z6046,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2971 u26 26),Z7215,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3241,(R Z7611 u64 64),(R u1 Z38 1)⟩,⟨(R u22 Z1110 22),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1888,Z5255,Z1888,Z1888⟩,⟨(R u49 Z2527 49),Z6462,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3463,(R (R Z7775 u64 64) u94 94),(R u78 Z291 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4576,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2041,(R Z5678 u126 126),Z2041,Z2041⟩,⟨(R u113 Z2712 113),Z6694,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z579,Z3674,Z579,Z579⟩,⟨Z1491,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1491,Z1491⟩,⟨(R u43 Z2221 43),Z5779,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2861 u64 64),Z6966,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z3864,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R Z1673 u94 94),(R (R Z4900 u8 8) u72 72),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6098 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3016 43),(R Z7414 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3307,(R Z7654 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z1184 87),(R Z4114 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1955,Z5273,Z1955,Z1955⟩,⟨Z2574,Z6518,Z2574,Z2574⟩⟩,⟨⟨(R u87 Z346 87),Z3519,(R (R Z7793 u64 64) u94 94),(R u87 Z346 87)⟩,⟨Z1384,Z4628,Z1384,Z1384⟩,⟨Z2066,(R Z5707 u126 126),Z2066,Z2066⟩,⟨Z2755,(R Z6809 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u45 Z634 45),Z3722,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z4852 u8 8) u72 72),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2238 107),Z5828,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2880,(R Z6983 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u87 Z980 87),Z3886,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1769,Z4997,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6204,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3061,(R Z7459 u94 94),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z139,Z3324,Z7680,Z139⟩,⟨(R u87 Z1200 87),(R Z4248 u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1981,Z5300,Z1981,Z1981⟩,⟨Z2633,(R Z6580 u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u78 Z486 78),Z3579,(R Z7836 u64 64),(R u78 Z486 78)⟩,⟨Z1423,(R Z4702 u126 126),Z1423,Z1423⟩,⟨(R Z2100 u72 72),(R Z5730 u126 126),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2810 u23 23),Z6871,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z715 78),Z3769,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1602,(R (R Z4868 u8 8) u72 72),Z1602,Z1602⟩,⟨(R u107 Z2270 107),(R Z5869 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2921 113),Z7012,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4006 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1815 107),Z5016,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u80 Z2481 80),Z6354,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3101,(R Z7535 u94 94),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3180 u64 64),(R Z7588 u94 94),(R u65 Z24 65)⟩,⟨(R u22 Z1098 22),(R (R Z4030 u8 8) u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1862,Z5051,Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6438,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3413,(R Z7753 u64 64),(R u65 Z221 65)⟩,⟨Z1293,Z4540,Z1293,Z1293⟩,⟨Z2009,Z5663,Z2009,Z2009⟩,⟨(R u84 Z2669 84),(R Z6628 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u107 Z542 107),Z3632,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1457 84),(R (R (R Z4749 u8 8) u72 72) u126 126),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2202,Z5762,Z2202,Z2202⟩,⟨Z2834,Z6947,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3842,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1647 u64 64),(R (R Z4888 u8 8) u72 72),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2313 109),Z6056,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z7233,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3252,(R Z7632 u64 64),(R u1 Z42 1)⟩,⟨(R u22 Z1114 22),Z4056,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 Z1898 45),Z5259,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2531 49),Z6470,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z318,Z3488,(R (R Z7781 u64 64) u94 94),Z318⟩,⟨(R (R u90 Z1359 90) u94 94),Z4586,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2047,Z5686,Z2047,Z2047⟩,⟨(R u113 Z2719 113),(R Z6710 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z592 80),Z3683,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1509,(R (R Z4840 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u43 Z2225 43),Z5783,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,(R Z6970 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z3874,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4925,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2330 45),Z6124,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3031 107),(R Z7425 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3312 u126 126),(R Z7658 u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z1188 87),Z4208,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1964,Z5279,Z1964,Z1964⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3545,Z7808,(R u1 Z414 1)⟩,⟨Z1397,(R Z4644 u126 126),Z1397,Z1397⟩,⟨Z2077,Z5712,Z2077,Z2077⟩,⟨(R (R Z2782 u86 86) u126 126),Z6823,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3737,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1576,(R (R Z4856 u8 8) u72 72),Z1576,Z1576⟩,⟨Z2242,(R Z5852 u126 126),Z2242,Z2242⟩,⟨Z2885,(R Z6992 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z3973 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1775,Z5002,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6298,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3074 u64 64),Z7475,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3333,(R Z7686 u64 64),(R Z163 u8 8)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z4480,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1986,(R Z5305 u126 126),Z1986,Z1986⟩,⟨Z2645,(R Z6586 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u90 Z495 90),Z3586,Z7844,(R u90 Z495 90)⟩,⟨(R (R Z1437 u20 20) u26 26),Z4712,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5737,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2815,(R Z6883 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z746 u16 16),Z3793,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1609 87),(R (R Z4872 u8 8) u72 72),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u107 Z2274 107),Z5978,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2934 113),Z7027,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4010 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u107 Z1828 107),Z5024,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2492 49),(R Z6400 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,Z7549,Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41536 ok41536)
