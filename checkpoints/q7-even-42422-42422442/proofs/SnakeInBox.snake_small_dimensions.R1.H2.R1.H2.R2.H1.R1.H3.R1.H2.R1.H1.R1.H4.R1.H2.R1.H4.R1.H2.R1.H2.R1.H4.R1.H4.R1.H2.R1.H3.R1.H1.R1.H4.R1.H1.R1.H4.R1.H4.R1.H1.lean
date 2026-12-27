import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s37556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506746634698944) (lf 1062940778772791334) (lf 57349)) (node (lf 26940786647049) (lf 1144021520219095098) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 9371810780636921724982) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 8707628889501600137224) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 3178809) (lf 936856486444302384) (lf 110511187370117)) (node (lf 16040419495) (lf 123155503644696) (lf 16040419495) (lf 16040419495)) (node (lf 12322920488879339945998) (lf 8855392024062220468288) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823949) (lf 114358739238926) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 3408241) (lf 1062963874020294718) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 17181597856) (lf 2023647) (lf 2023647)) (node (lf 141303419117745) (lf 882798996190953514) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960982613777367054) (lf 1144021518340046878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 113261912113206) (lf 140200686117023) (lf 140200686117023)) (node (lf 2072797) (lf 127557509644348) (lf 2072797) (lf 2072797)) (node (lf 8389615731) (lf 7010528450110397169700) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597579) (lf 3244303) (lf 8707655929791062081578) (lf 1597579)) (node (lf 101716168335497) (lf 1080973874818842696) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 9298167919530025418806) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 855758700152324104) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3293509) (lf 1044932977064640562) (lf 13624500363)) (node (lf 7583703081) (lf 8855274908481676066840) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 9372081006510169096264) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573222) (lf 8707601874500905631764) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573011789929414664) (lf 3416479) (lf 1071986467645800556) (lf 10330573011789929414664)) (node (lf 12416639129) (lf 9298023791147809767454) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 116009617293350) (lf 14564368537) (lf 14564368537)) (node (lf 1675403390463279188) (lf 140749300826160) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 15100813465) (lf 12214362166) (lf 15100813465) (lf 15100813465)) (node (lf 35738222010417) (lf 112163071557696) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709622460577) (lf 17181696208) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347516) (lf 828752495416639524) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1351813) (lf 3359007) (lf 8707718980185845383210) (lf 1351813)) (node (lf 8560118009301034123400) (lf 1144030866671910996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 9371846811632964010042) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 1071971069651173384) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892706439) (lf 3424597) (lf 140751448506424) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 9371846792941266337816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 950356287525617672) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 1062930883168141332) (lf 17114718439) (lf 17114718439))) (node (node (lf 6789122479188201341064) (lf 878288798956634136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 109962437656616) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 1044951123436044330) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089207) (lf 882809991307231294) (lf 2089207) (lf 2089207))) (node (node (lf 92370051022980) (lf 16107462768) (lf 92370051022980) (lf 92370051022980)) (node (lf 1153027620231119024) (lf 131955086458956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 666607515668217864) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 8707718976887310499876) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 7010591507102250238000) (lf 13355835527)) (node (lf 7315365937) (lf 92369177608216) (lf 7315365937) (lf 7315365937)) (node (lf 1495254456089550916) (lf 9372080998813587701818) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16040943819) (lf 1071944681774759950) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 130855843250236) (lf 7748434236364146507923)) (node (lf 65425170178103) (lf 92369580261406) (lf 65425170178103) (lf 65425170178103)) (node (lf 974931) (lf 1062965520469164052) (lf 974931) (lf 974931)) (node (lf 132507192107217) (lf 1098968479770247204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550660251) (lf 878294296917508126) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 7600923341861002149928) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 1062972119417978928) (lf 1810525) (lf 1810525)) (node (lf 17248985273) (lf 140753058922600) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282290311) (lf 1008906378532012067) (lf 12282290311) (lf 12282290311)) (node (lf 117111747322053) (lf 139654083887216) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 7010501413119470108680) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002353) (lf 765703200144965670) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8707718977986822127654) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 927848738507571264) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 9371846809433940754486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 3277119) (lf 1062963873080770608) (lf 900803497552822404)) (node (lf 12819161231) (lf 6863008534118911098904) (lf 12819161231) (lf 12819161231)) (node (lf 114912858300559) (lf 9371954901322555981888) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399416036) (lf 140747018305550) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671562903) (lf 3539313) (lf 1153049060707205182) (lf 10671562903)) (node (lf 35737953558553) (lf 7379535385880762466334) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 950356289404665892) (lf 2023575) (lf 2023575)) (node (lf 9445818464106941382832) (lf 1098971778305130538) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 105014166282383) (lf 837761900606865448) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 138550679928886) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 130856044576828) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 8781415881189735350308) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3440913) (lf 828755793951522858) (lf 1089541)) (node (lf 97318121808009) (lf 954875284275494988) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 7527136375461634375738) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 1062924286098374664) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3375437) (lf 140751448457266) (lf 1171471)) (node (lf 4362477609) (lf 7527136356769936703512) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353741) (lf 9372026965513663807564) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 6494019607249497178132) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954929301) (lf 3359103) (lf 8781713156148537688168) (lf 88520954929301)) (node (lf 864792845495894168) (lf 8855337962174994251806) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777865) (lf 1062940778773078054) (lf 1777865) (lf 1777865)) (node (lf 16443662549) (lf 101165807665208) (lf 16443662549) (lf 16443662549))) (node (node (lf 1335331) (lf 12886237248) (lf 1335331) (lf 1335331)) (node (lf 1441187619047669808) (lf 131954281152576) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8302034753247350751392) (lf 1099008065611399276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224768245) (lf 8707691955289546227748) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8707746001783609655338) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 1135039060579942512) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 8781713103371979554824) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 149536802717704) (lf 3424599) (lf 1062953972912341052) (lf 149536802717704)) (node (lf 133602945163411) (lf 9371864807339775852568) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 116012436488200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 1062963871201722388) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576584) (lf 878301993096364056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998013082) (lf 123156577386536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056413) (lf 140751649718314) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 1071961175657136190) (lf 16577880247) (lf 16577880247))) (node (node (lf 125355399856260) (lf 17046683683) (lf 125355399856260) (lf 125355399856260)) (node (lf 1153027619828400288) (lf 123159127523406) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892515) (lf 792721504474628104) (lf 1892515) (lf 1892515)) (node (lf 115457101795695841518534718) (lf 8707745998485074772004) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3260715) (lf 1153022671488221232) (lf 1122313)) (node (lf 11879669927) (lf 7527028270378879615000) (lf 11879669927) (lf 11879669927)) (node (lf 15906480331) (lf 9298059838636526469184) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 936838891976294414) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243006692703223812) (lf 3178857) (lf 1099005860212703292) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 102265185058846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 116010289201200) (lf 581655) (lf 581655)) (node (lf 141303419363537) (lf 91270203015206) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1319067) (lf 878301993499017246) (lf 1319067) (lf 1319067)) (node (lf 69823216705567) (lf 9371810772940340330536) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 140752455073840) (lf 6241820749) (lf 6241820749)) (node (lf 17248887001) (lf 6494001601647080685604) (lf 17248887001) (lf 17248887001))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 7527109351664846848054) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549)) (node (lf 17249067233) (lf 936845490656772134) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8707908129171172032550) (lf 1335429)) (node (lf 57728185999369) (lf 1080971125838446656) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 7822347328837284118582) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 936846588155150344) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3440961) (lf 8707908134668730171440) (lf 1138699)) (node (lf 1071961176731369638) (lf 8264961083723387158552) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8191291231262545068174) (lf 9298077857433082495048) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366860) (lf 1044949472289554446) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12282159251) (lf 3277173) (lf 1062963874422947908) (lf 12282159251)) (node (lf 1405158271937331240) (lf 9297996769550045495326) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 5973385289) (lf 950363985986175012) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 96767761154096) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843072142) (lf 918841537642201128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 112162668904506) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 17180647484) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 7010555471708161441828) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 114360618287146) (lf 2483200005)) (node (lf 128104447385737) (lf 1144026468625399884) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 8855301948771138011194) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 936853185225015304) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301723143) (lf 3539277) (lf 1044936275599523896) (lf 5301723143)) (node (lf 12953460905) (lf 8855301930079440338968) (lf 12953460905) (lf 12953460905)) (node (lf 1080987069898670284) (lf 9372081009808703979598) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194343) (lf 8781415872393642328084) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715631349911) (lf 3473791) (lf 1153055660864077932) (lf 101715631349911)) (node (lf 33539064487979) (lf 9298113863140357341214) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 950357389318963242) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 1071957877122252856) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 13691543628) (lf 417827) (lf 417827)) (node (lf 106115691323553) (lf 113263120072776) (lf 106115691323553) (lf 106115691323553)) (node (lf 876647) (lf 140753327874156) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 114360215633956) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 8707908131370195288106) (lf 2617368583)) (node (lf 3288686629) (lf 86871619387416) (lf 3288686629) (lf 3288686629)) (node (lf 13893197963) (lf 9371873833230728282170) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 747685508603494414) (lf 7449976939) (lf 7449976939))) (node (node (lf 18254004232) (lf 3318163) (lf 114362363183164) (lf 18254004232)) (node (lf 1089973376418857106) (lf 9371873814539030609944) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 140751649439752) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 792723705108496420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080595979) (lf 900827138058944536) (lf 2080595979) (lf 2080595979)) (node (lf 68723839311931) (lf 6863008542915004121128) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826971) (lf 122607358148656) (lf 1826971) (lf 1826971)) (node (lf 17249001717) (lf 1071964474192019524) (lf 17249001717) (lf 17249001717))) (node (node (lf 10847144904496058220550) (lf 837769597188259894) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 114359947821064) (lf 1990851) (lf 1990851)) (node (lf 140204578824383) (lf 1071971071530221604) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4899020805) (lf 3506477) (lf 1044931877553012784) (lf 4899020805)) (node (lf 12819243175) (lf 9371702677753190219800) (lf 12819243175) (lf 12819243175)) (node (lf 15906513101) (lf 9298077853035035983936) (lf 15906513101) (lf 15906513101)) (node (lf 8389533805) (lf 936839991487938574) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268876947) (lf 3342697) (lf 140753326932028) (lf 10268876947)) (node (lf 105015777091751) (lf 113260301500446) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827033) (lf 14966587452) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 1062940782262845478) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1810581) (lf 900809546275553310) (lf 1810581) (lf 1810581)) (node (lf 12953575611) (lf 8265042157312772997160) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1004407182856798264) (lf 15101305037) (lf 15101305037)) (node (lf 1153056760913527000) (lf 8560036937906308562980) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57727112241189) (lf 878307492936286266) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 8855274924974350483510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 936839991085285384) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 828753594928267302) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 7010555475006696325162) (lf 1335431)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101460469257547055112) (lf 9371873831031705026614) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911047) (lf 7010591485112017682440) (lf 16040911047) (lf 16040911047))) (node (node (lf 1400971) (lf 3547567) (lf 1153052358302613552) (lf 1400971)) (node (lf 1071961176328683662) (lf 7379535382582227583000) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858317001) (lf 9371873840927309676616) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 792721505279934484) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 1153051260133146692) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 7600923336363444011038) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 1062972118612672548) (lf 5973286937) (lf 5973286937)) (node (lf 2007157) (lf 1044931881311469616) (lf 2007157) (lf 2007157))) (node (node (lf 15100813471) (lf 1135014319756378152) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1099000917779185732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372081034555501134010) (lf 8707655926492527198244) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 1098971775351881770) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 1080980471888609364) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 7600959380553625829434) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 8707745983091911983112) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3457359) (lf 936856486981173304) (lf 113810124955787)) (node (lf 131954281685160) (lf 7600959361861928157208) (lf 131954281685160) (lf 131954281685160)) (node (lf 679955) (lf 9298240000213807661152) (lf 679955) (lf 679955)) (node (lf 140203773485263) (lf 1153018271562596372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101715631349897) (lf 107212987195422) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 9372080983420424912926) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 950363986388828202) (lf 679963) (lf 679963)) (node (lf 8523800691) (lf 127554087092284) (lf 8523800691) (lf 8523800691))) (node (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 141300197695665) (lf 138551887888456) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 639585917903945736) (lf 1892581) (lf 1892581)) (node (lf 1153060609606910172) (lf 1098968476816998436) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 6789203556619568693296) (lf 11208302727)) (node (lf 7315218469) (lf 7526983234382605828120) (lf 7315218469) (lf 7315218469)) (node (lf 12249124504285601153092) (lf 9298167921729048674362) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846266603) (lf 882793497424855054) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3473761) (lf 1098986069003108412) (lf 10134659219)) (node (lf 31339772796967) (lf 9371954879332323426328) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 116008006680590) (lf 729159) (lf 729159)) (node (lf 1657386792662138928) (lf 114360216453156) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1269899) (lf 1080971123154092056) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 8264979106917989695528) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 116012436815920) (lf 2056395) (lf 2056395)) (node (lf 17249001657) (lf 130855843659886) (lf 17249001657) (lf 17249001657))) (node (node (lf 11342766215) (lf 900827140072210486) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 131956428636256) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069)) (node (lf 9445881521099197104318) (lf 8781713118765142343716) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79791760605869319544422404) (lf 3277107) (lf 140749300006960) (lf 79791760605869319544422404)) (node (lf 16040583345) (lf 109961363914776) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 8855365002464456196160) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 792711603769704462) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408773) (lf 3244399) (lf 936856487383826494) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 138549069316126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 127558315409512) (lf 1728711) (lf 1728711)) (node (lf 132507057660081) (lf 801734202898137130) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 34636696838159) (lf 1008913529518686238) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691372703) (lf 102266795671606) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 122608297689148) (lf 16980353237) (lf 16980353237)) (node (lf 1153056760108089528) (lf 1153012775078117412) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 31338833174537) (lf 1008913531397734458) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 6494019600652427411464) (lf 15906676933) (lf 15906676933)) (node (lf 141304224555201) (lf 855775192826740774) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 1071947978161750054) (lf 90119)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 7822320307239519846454) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 792708305234821128) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111941) (lf 3277113) (lf 8707746005082144538672) (lf 110512261111941)) (node (lf 12819193999) (lf 131951596797976) (lf 12819193999) (lf 12819193999)) (node (lf 12322920488879339913230) (lf 9298113881832055013440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 1044913185855340558) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080563219) (lf 3457393) (lf 1071971073275052094) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 17181696160) (lf 1826967) (lf 1826967)) (node (lf 9445818464107210014896) (lf 114360619106346) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 86441664369572064459407374) (lf 11275624488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325111) (lf 116560447045686) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 127558314950716) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 936842191987621924) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 3293455) (lf 9002803834970951778346) (lf 1335443)) (node (lf 128105521160359) (lf 1135017068199903304) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 882780298319200264) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1679499) (lf 3342661) (lf 1062947375842558002) (lf 1679499)) (node (lf 532529) (lf 9297996766251510611992) (lf 532529) (lf 532529)) (node (lf 132506252353743) (lf 8855446073854818779212) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503521126143666995278) (lf 8781388850795878055956) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573028832560988180) (lf 3473789) (lf 1099008065410072684) (lf 10330573028832560988180)) (node (lf 12953526441) (lf 9371810767442782191646) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 122606687060006) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798484) (lf 97867272781874) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15101075617) (lf 13087719478) (lf 15101075617) (lf 15101075617)) (node (lf 11806208975238779568176) (lf 113262583201856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441441) (lf 1062977069569114216) (lf 141302345441441) (lf 141302345441441)) (node (lf 14020088513050675216444) (lf 7010591500505180471332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1613957) (lf 3408159) (lf 9002866885365735079978) (lf 1613957)) (node (lf 8560118009301034107016) (lf 1080987068958376032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 7600977394952135344186) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1098992667415445512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892837519) (lf 3473749) (lf 8781713129760258621496) (lf 13892837519)) (node (lf 92487031319406406267060242) (lf 7600977376260437671960) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1744981) (lf 1004399483054063624) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 1071938082557100052) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969714099905612644488) (lf 878294296514854936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 112161460944936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827037) (lf 1062965521945559082) (lf 1827037) (lf 1827037)) (node (lf 2023655) (lf 114361961283646) (lf 2023655) (lf 2023655))) (node (node (lf 125355601207458) (lf 16107724912) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231119008) (lf 138552156323916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 936830095480487944) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 9002866882067200196644) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 936849889374437424) (lf 11208417415)) (node (lf 7315365925) (lf 6862945483724127797272) (lf 7315365925) (lf 7315365925)) (node (lf 14027432139) (lf 7822320312737077985344) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 140748226936846) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3195235) (lf 17181573180) (lf 1220629)) (node (lf 31339772698647) (lf 7084306415907579953182) (lf 31339772698647) (lf 31339772698647)) (node (lf 679959) (lf 116009483894820) (lf 679959) (lf 679959)) (node (lf 132507192107185) (lf 140748495519780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12550627475) (lf 10940039198) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 8265006128515753967656) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 1071972721602969648) (lf 6510321749) (lf 6510321749)) (node (lf 16443580633) (lf 1071986464424575084) (lf 16443580633) (lf 16443580633))) (node (node (lf 15503646887) (lf 1008913531129298998) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 7231862342004387381256) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002337) (lf 8707628905994274553894) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8707745999584586399782) (lf 1106053)) (node (lf 31339370061833) (lf 954868685058244672) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 7600977392753112088630) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8707655911099364409352) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812293645844612) (lf 3350935) (lf 1071971072335527984) (lf 900812293645844612)) (node (lf 16040386703) (lf 7084369463003828371480) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967695) (lf 9298239982621621616704) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152652) (lf 1153025967741452302) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268893319) (lf 3178869) (lf 8781713133058793504830) (lf 10268893319)) (node (lf 31339772715033) (lf 7822257243650597011486) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 1004399484933111844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818463007429755056) (lf 140748898172970) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8191075032088930599054) (lf 878304193193394216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 139650191573046) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 134154579509308) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 1153014974101405732) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 8707691958588081111082) (lf 1409359877)) (node (lf 128104984289445) (lf 1008918479804039244) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 7600923351756606799930) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 1071931485487333384) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080497675) (lf 3391821) (lf 855785088431390776) (lf 2080497675)) (node (lf 62126769446953) (lf 7600923333064909127704) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 9298113889528636407886) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 765693304540315668) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122774184073) (lf 3383707) (lf 1153051262549065832) (lf 84122774184073)) (node (lf 1531963) (lf 9298059819944828796958) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 140752454991910) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 855785095008075832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 1441187618913452080) (lf 138551351017536) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9445746397716005191840) (lf 1099008066416705644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224768237) (lf 1153022670682914852) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1105927) (lf 3522847) (lf 1044949474168602666) (lf 1105927)) (node (lf 12550758539) (lf 1144046259834699888) (lf 12550758539) (lf 12550758539)) (node (lf 15772262603) (lf 7822347331036307374138) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 1153051256106614792) (lf 15638012073) (lf 15638012073))) (node (node (lf 18253725704) (lf 3473751) (lf 1071961172301299772) (lf 18253725704)) (node (lf 837769598262853778) (lf 7822347312344609701912) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 114358336872456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 1153051256911921172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822190145161560200) (lf 837759151089598488) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126002723126591642) (lf 131952670539816) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 140752455024682) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 140750240350270) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 131955220676686) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 87970057519112) (lf 1990891) (lf 1990891)) (node (lf 141304358985975) (lf 1153029267752779812) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1677795335) (lf 3309867) (lf 855780690384879664) (lf 1677795335)) (node (lf 12819243179) (lf 7600815246673852039192) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323589) (lf 9371846814931498893376) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8707601871202370748430) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 3211625) (lf 140753058463804) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 122607358967856) (lf 974871) (lf 974871)) (node (lf 141303419363505) (lf 855775199403425830) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269909) (lf 837759151492251678) (lf 1269909) (lf 1269909)) (node (lf 69823216672799) (lf 7527172394363048755240) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 140752455090226) (lf 8389369941) (lf 8389369941)) (node (lf 17248886969) (lf 6789149506826970382372) (lf 17248886969) (lf 17248886969))) (node (node (lf 26940786663461) (lf 1135014320695902262) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 7600896327959819272246) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517)) (node (lf 17249067201) (lf 8560081975002093977638) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 8781713119864653971494) (lf 1597573)) (node (lf 97318121824421) (lf 1135012670153392192) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166948361) (lf 8265069186607118663734) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 8707664918298619166728) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3473729) (lf 1153049059767681072) (lf 2885804043)) (node (lf 1071953479747289230) (lf 8855256894083166552088) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297806) (lf 7822347338732888768584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1062963870799069198) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3309941) (lf 140751448604740) (lf 10671546503)) (node (lf 1405158271937331224) (lf 9371783745845017919518) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5973385241) (lf 116012436717604) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 855780696961564720) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 954870334661230632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 113262180548666) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 17181696060) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 7231916400593078714404) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 1044928579018129450) (lf 4630683653)) (node (lf 101716705222793) (lf 1135020366734786638) (lf 101716705222793) (lf 101716705222793)) (node (lf 119311039013001) (lf 9298023806540972556346) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404841) (lf 8707718961494147710984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301854223) (lf 3359055) (lf 1062950674377441336) (lf 5301854223)) (node (lf 16174686377) (lf 9298023787849274884120) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898670280) (lf 9371954912317672259668) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203907735759) (lf 792714902304587796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715094462601) (lf 3506559) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 8855446048566051340318) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 950360687853895722) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 104464342564924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 116561655005256) (lf 141300197744817) (lf 141300197744817)) (node (lf 942183) (lf 140753462091886) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 1044925280483246116) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 8781713122063677227050) (lf 4765048839)) (node (lf 4094042155) (lf 6862900447727854010392) (lf 4094042155) (lf 4094042155)) (node (lf 8634004080183119200394) (lf 9298113878533520130106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 801728704132038670) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3375457) (lf 1044942872669356092) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8855392002071987912728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406036) (lf 87970460360718) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662171752) (lf 828752502127525924) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3959676955) (lf 918841536568459288) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 8264961092519480180776) (lf 8389107771) (lf 8389107771)) (node (lf 1728715) (lf 950363986791481392) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 140750643003460) (lf 16577896681) (lf 16577896681))) (node (node (lf 88859811120682653817520134) (lf 878304194132918326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 131955623329876) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1062937482117349384) (lf 1990819) (lf 1990819)) (node (lf 140204310388927) (lf 140751448342564) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2751668233) (lf 3162419) (lf 1062946276330930224) (lf 2751668233)) (node (lf 11879637135) (lf 100065759117336) (lf 11879637135) (lf 11879637135)) (node (lf 14832738501) (lf 9371864829330008408128) (lf 14832738501) (lf 14832738501)) (node (lf 7584194637) (lf 8707610878401625505806) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408787) (lf 3178861) (lf 1099009158747635772) (lf 14295408787)) (node (lf 101717107859607) (lf 116558836432926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777863) (lf 116011631378500) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 1071947981517602854) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120957017735316) (lf 900827138461597726) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691405471) (lf 9298059825442386935848) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980386013) (lf 1062965522885083192) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913526968) (lf 8707610890496253411364) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31339370061863) (lf 900827140340645946) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 9297996782744185028662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 8560118003799113007142) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 7231916403891613597738) (lf 1597575)) (node (lf 101716705222823) (lf 954873083104755784) (lf 101716705222823) (lf 101716705222823)) (node (lf 12101532535098123534344) (lf 8265096208204882935862) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781927) (lf 936849886690082824) (lf 16577781927) (lf 16577781927))) (node (node (lf 1663115) (lf 3178821) (lf 1153055656837546032) (lf 1663115)) (node (lf 1450033) (lf 7527109335172172431384) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 9298113886230101524552) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 87970862825492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1253401) (lf 3219847) (lf 1062977069367787624) (lf 1253401)) (node (lf 12953526455) (lf 7822284265248361283614) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 140751649669156) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415253) (lf 1062946279820984368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 106113677910169) (lf 1144021519011135528) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260921) (lf 138550948364346) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556818524) (lf 129756533751916) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072701) (lf 9002803831672416895012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 140748897353770) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 1135023665269669972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 7822320309438543102010) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 1153029265873731592) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892706443) (lf 3539279) (lf 8707746009480191049784) (lf 13892706443)) (node (lf 1466419) (lf 7822320290746845429784) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 9372026976508780085344) (lf 1745107) (lf 1745107)) (node (lf 17114718443) (lf 855765297222090772) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307817394313) (lf 1335363) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 100066832859176) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 950367284923760682) (lf 1007691) (lf 1007691)) (node (lf 8523800679) (lf 129753110380604) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 139651399532616) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925349) (lf 936826796945555464) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 140748494700580) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 801737494722134064) (lf 13355786375)) (node (lf 7315365931) (lf 7822131139562495524888) (lf 7315365931) (lf 7315365931)) (node (lf 1495245658989871172) (lf 9371954898024021098554) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 15906726091) (lf 114359947870222) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3490145) (lf 140750642249788) (lf 12013707411)) (node (lf 31339772796951) (lf 9298239960631389061144) (lf 31339772796951) (lf 31339772796951)) (node (lf 974937) (lf 122609506304014) (lf 974937) (lf 974937)) (node (lf 1657386792527921200) (lf 1044925284241702948) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1532059) (lf 1134996726496591896) (lf 1532059) (lf 1532059)) (node (lf 35738356244511) (lf 8855274917277769089064) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 122609506582576) (lf 1663131) (lf 1663131)) (node (lf 16577798329) (lf 134154378543220) (lf 16577798329) (lf 16577798329))) (node (node (lf 15503532199) (lf 918841538581725238) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 6272631650169745866760) (lf 7315726437) (lf 7315726437)) (node (lf 9445881518900173848766) (lf 9003074047650059616292) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 936853187909369904) (lf 92919001325703)) (node (lf 16040468623) (lf 112160387203096) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 936845489046159374) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954846693886673028) (lf 3285391) (lf 8707746012778725933118) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 139648580960286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 129756533358700) (lf 2023635) (lf 2023635)) (node (lf 141303419314385) (lf 828755800662409258) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117047) (lf 105565330604086) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 116011630624828) (lf 1810645) (lf 1810645)) (node (lf 1153055660596461752) (lf 6494019616045590200356) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 57728185999399) (lf 1080971125435793466) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 8265006136212335362102) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 765686707470549000) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 882796790993616934) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 1098969576328626214) (lf 155655)) (node (lf 31338833158153) (lf 918839888039215168) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 8265042165009354391606) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 3359035) (lf 1153029268558086192) (lf 110512261243017)) (node (lf 16040583339) (lf 138548666662936) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644899552838074382) (lf 9371900858127027437632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590605) (lf 1062927584633257998) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 3482023) (lf 140751448555582) (lf 3691241495)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 950352990869733412) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 1044928582776586282) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88521357582479) (lf 13087604776) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 129756532932668) (lf 778319) (lf 778319)) (node (lf 8523833403) (lf 8560054952304818077732) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597587) (lf 3375377) (lf 1153018273038991402) (lf 1597587)) (node (lf 128104447402121) (lf 1135017070347386952) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 9372080996614564446262) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 114358336585736) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1679493) (lf 3375433) (lf 140749434224690) (lf 1679493)) (node (lf 7583834161) (lf 9371783742546483036184) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 9298167931624653324364) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584176538450182222) (lf 747678906030800916) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330573028832560988168) (lf 3506557) (lf 140753327751276) (lf 10330573028832560988168)) (node (lf 12953526425) (lf 7527172388865490616350) (lf 12953526425) (lf 12953526425)) (node (lf 1843417) (lf 122609506500646) (lf 1843417) (lf 1843417)) (node (lf 1675407238955302996) (lf 855781796473192498) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 123708011454617) (lf 12483584058) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047702584) (lf 116561118134336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345375905) (lf 1071984268823871592) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050138345532) (lf 936849888569131044) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 1153025969620500522) (lf 11074183301)) (node (lf 1400875) (lf 1135030264486920288) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 140751448113160) (lf 16175145161) (lf 16175145161))) (node (node (lf 927828394254614662) (lf 3490133) (lf 882809985133166652) (lf 927828394254614662)) (node (lf 102816619585683) (lf 8855355973274968883224) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 116007604027400) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718415) (lf 140747420958740) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 10939990040) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 113260972589096) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810643) (lf 1071972721200316458) (lf 1810643) (lf 1810643)) (node (lf 2023607) (lf 1044939577892864062) (lf 2023607) (lf 2023607))) (node (node (lf 1026913085091496068) (lf 16912769148) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1153027620231053472) (lf 139651667968076) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990887) (lf 738678308946083848) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 1153025969217847332) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 8560118009296671146032) (lf 13356032135)) (node (lf 1351139265060618276) (lf 7084306412609045069848) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6272631653468280750094) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074131) (lf 3228003) (lf 1062977062656868412) (lf 46730922074131)) (node (lf 65424767508519) (lf 7379454321087469649950) (lf 65424767508519) (lf 65424767508519)) (node (lf 778263) (lf 122606553661476) (lf 778263) (lf 778263)) (node (lf 132507192074449) (lf 765703206855852070) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627467) (lf 13087522846) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148511) (lf 8855301938875533361192) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1071979318672736304) (lf 6510321741) (lf 6510321741)) (node (lf 16443580601) (lf 140753327358060) (lf 16443580601) (lf 16443580601))) (node (node (lf 127005875298439) (lf 1080963977066709046) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 7084387493895012302902) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 936838891573641224) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002305) (lf 6789194543922755797030) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1044949473900167206) (lf 1138821)) (node (lf 57728186064937) (lf 954870336271843392) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1153018270757289992) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294652502150) (lf 3375425) (lf 1098992670099800112) (lf 900812294652502150)) (node (lf 16040583311) (lf 7379517368183718068248) (lf 16040583311) (lf 16040583311)) (node (lf 131405532717199) (lf 9372026958916594040896) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416012) (lf 936856484162600974) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12282175639) (lf 3195253) (lf 1153051259730493502) (lf 12282175639)) (node (lf 35737953443865) (lf 8264979101420431556638) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 116009483075620) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 801737501433020464) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843104918) (lf 878307491728326696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 105565599039546) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 17180549180) (lf 1827023) (lf 1827023)) (node (lf 16980598971) (lf 6789194542823244169252) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 855777391849996330) (lf 2483101701)) (node (lf 101716168319113) (lf 1080976073842098252) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 7822284280641524072506) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960348811304) (lf 1098953083654209544) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5301723147) (lf 3440973) (lf 882806686598266936) (lf 5301723147)) (node (lf 7583703081) (lf 7822284261949826400280) (lf 7583703081) (lf 7583703081)) (node (lf 1008921229322191048) (lf 9371900865823608832078) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735783) (lf 7010528441314304147476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094462613) (lf 3408255) (lf 1153052362060709992) (lf 101715094462613)) (node (lf 34638710399027) (lf 9298077834343338311710) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777817) (lf 950356289807319082) (lf 1777817) (lf 1777817)) (node (lf 16980549861) (lf 1044936279357980728) (lf 16980549861) (lf 16980549861))) (node (node (lf 319523) (lf 13423108168) (lf 319523) (lf 319523)) (node (lf 106115691389089) (lf 139650862661696) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005126304) (lf 140753326932051) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139105067245805) (lf 855774093315112996) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1062963872678117418) (lf 1006706695)) (node (lf 15772115115) (lf 1144052856904466556) (lf 15772115115) (lf 15772115115)) (node (lf 13758980235) (lf 8855364999165921312826) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1153055654153191432) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 18254004238) (lf 3490135) (lf 1098982770468175932) (lf 18254004238)) (node (lf 1089973376620322978) (lf 8855364980474223640600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 122609506254856) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 747687708834709540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 878304192119652376) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 138549740404776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 1004403883784994864) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 114362363936836) (lf 17114783927) (lf 17114783927))) (node (node (lf 10846928731713944436742) (lf 17046683715) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 138552290541646) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 855771899257929736) (lf 1925315) (lf 1925315)) (node (lf 141304358985967) (lf 1044949473765949476) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4899020807) (lf 3326251) (lf 882802288551755824) (lf 4899020807)) (node (lf 11879669903) (lf 7822176175558769311768) (lf 11879669903) (lf 11879669903)) (node (lf 14027432133) (lf 8265060184905422045248) (lf 14027432133) (lf 14027432133)) (node (lf 8389501035) (lf 747675607495917582) (lf 8389501035) (lf 8389501035))) (node (node (lf 1243039678052057092) (lf 3228009) (lf 1071986461069115452) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 109961766567966) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 122607895838776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507191877809) (lf 114360350670886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1319061) (lf 864780749256523806) (lf 1319061) (lf 1319061)) (node (lf 11732417495893935570974) (lf 7600959370658021179432) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8389369933) (lf 116010825252920) (lf 8389369933) (lf 8389369933)) (node (lf 17248755897) (lf 747687702123823140) (lf 17248755897) (lf 17248755897))) (node (node (lf 31338833174565) (lf 1144021519950659638) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 7822257256844736544822) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 6494001586253917896712) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904033) (lf 1153018272770555942) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 6789194546121779052586) (lf 1138823)) (node (lf 101716168335525) (lf 1135014321366990912) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 8855364996966898057270) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1153019370268934152) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171595) (lf 3506497) (lf 9003074054247129382960) (lf 1171595)) (node (lf 1071961176731369614) (lf 9297978751853001097240) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125265038) (lf 8855365006862502707272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 8707908115977032499214) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282224791) (lf 3252619) (lf 8707908145663846449220) (lf 12282224791)) (node (lf 1405154423445192728) (lf 7379562407478526738462) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510288969) (lf 122609506484260) (lf 6510288969) (lf 6510288969)) (node (lf 16846315699) (lf 882802294725836848) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805829785) (lf 1008913530189774888) (lf 10805829785) (lf 10805829785)) (node (lf 17114325151) (lf 116560715481146) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 122609506746436) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846315707) (lf 936845490522554404) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 1062942977796046890) (lf 4630814725)) (node (lf 128105521225897) (lf 1135020368882270286) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 9371810782835944980538) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1153025967338799112) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593097067773902854) (lf 3408207) (lf 1071957873766400056) (lf 9961593097067773902854)) (node (lf 16174817457) (lf 9371810764144247308312) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653896) (lf 9298239993616737894484) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 936845489448812564) (lf 17114734831) (lf 17114734831))) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 9371954882630858309662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 680011) (lf 116009885728810) (lf 680011) (lf 680011)) (node (lf 1135041812513980628) (lf 107762877497404) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1368227) (lf 13825761358) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 123158724870216) (lf 141300197744801) (lf 141300197744801)) (node (lf 942187) (lf 720654014831771656) (lf 942187) (lf 942187)) (node (lf 1153060609606975724) (lf 1062939679261163556) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9003074050948594499626) (lf 9597689991)) (node (lf 7315267627) (lf 7084261376612771282968) (lf 7315267627) (lf 7315267627)) (node (lf 1679437) (lf 9371900854828492554298) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 828750301896310798) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3408225) (lf 1062957271447273532) (lf 3422724115)) (node (lf 1499191) (lf 9298113859841822457880) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 122606285078542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992432) (lf 90170691387428) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302683) (lf 954870333587488792) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 7084387486198430908456) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1004407182319927344) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 127557308776552) (lf 16577896633) (lf 16577896633))) (node (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1071944681372106760) (lf 1597603) (lf 1597603)) (node (lf 9445881521099734106334) (lf 8707908128071660404772) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4899151881) (lf 3195187) (lf 1071953475719888944) (lf 4899151881)) (node (lf 16040468647) (lf 102264782405656) (lf 16040468647) (lf 16040468647)) (node (lf 15906480325) (lf 7822347334334842257472) (lf 15906480325) (lf 15906480325)) (node (lf 8389501005) (lf 765690006005432334) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876933) (lf 3162479) (lf 140753461166140) (lf 10268876933)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 14161674400) (lf 2023641) (lf 2023641)) (node (lf 141303419347153) (lf 140748629737510) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 9371846801737359360040) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843421) (lf 140752455139384) (lf 1843421) (lf 1843421)) (node (lf 1153056760913395896) (lf 8781397866791225835556) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 26940786663433) (lf 918841538850160698) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 9371783759039157452854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445)) (node (lf 141304224686305) (lf 8707691956389057855526) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 936845490925207594) (lf 1204363)) (node (lf 97318121824393) (lf 954873085252239432) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 9298113876334496874550) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8707691939896383438856) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3195205) (lf 855781789896507442) (lf 13624270987)) (node (lf 4362477609) (lf 7600896311467144855576) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595533) (lf 9371900862525073948744) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 738671706776043540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 3375485) (lf 1071984268622545000) (lf 31337759285257)) (node (lf 101717107875993) (lf 8265006123018195828766) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 140752454975524) (lf 14564368585) (lf 14564368585)) (node (lf 68727329300565) (lf 1071953479075741744) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 123705863954585) (lf 12214255651) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356260913) (lf 139650460008506) (lf 35738356260913) (lf 35738356260913)) (node (lf 193520556818520) (lf 130856850686062) (lf 193520556818520) (lf 193520556818520)) (node (lf 68727329366077) (lf 1153018272636338212) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 7231979454286396899370) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 8855337977568157040698) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 1044949471886901256) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480967) (lf 3375445) (lf 1044949475108126776) (lf 10671480967)) (node (lf 11289920815357227327522) (lf 8265042148516679974936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 882786895388966932) (lf 16040943823) (lf 16040943823))) (node (node (lf 119309428072601) (lf 107214597963811) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001528610987) (lf 102265856147496) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 116012436766762) (lf 614427) (lf 614427)) (node (lf 8523800631) (lf 130852622024764) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348921001831055364) (lf 15033720928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197630113) (lf 116561923440716) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990885) (lf 8707502788712033533960) (lf 1990885) (lf 1990885)) (node (lf 1153060609204256988) (lf 7231979450987862016036) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 1153019372953288752) (lf 10134610055)) (node (lf 4094042149) (lf 8855148807692109463576) (lf 4094042149) (lf 4094042149)) (node (lf 1495254455082893380) (lf 9298239979323086733370) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 15906726059) (lf 1044923084010487822) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3514795) (lf 127557308317756) (lf 12013723795)) (node (lf 34638441930791) (lf 9372026936926361485336) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 950352989795991572) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 1062939682751217700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579283) (lf 1135014318682636312) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 9371783751342576058408) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 1044951123838697520) (lf 2056347) (lf 2056347)) (node (lf 17248985321) (lf 17181573280) (lf 17248985321) (lf 17248985321))) (node (node (lf 100616656707719) (lf 954863187500105782) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 6493992579054663139336) (lf 7852597349) (lf 7852597349)) (node (lf 9408965512754617893054) (lf 1153051257985663012) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 8707718983484380266544) (lf 110511187370119)) (node (lf 12819194023) (lf 113259898847256) (lf 12819194023) (lf 12819194023)) (node (lf 12322920488879339946054) (lf 9371873836529263165504) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127639757) (lf 7010591488410552565774) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3342703) (lf 1153029269497610302) (lf 1237015)) (node (lf 9076653869361651925142) (lf 6863008537417445982238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 129757338665068) (lf 1728663) (lf 1728663)) (node (lf 141303419314353) (lf 93469226270762) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 14161674300) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 6789167521225479897124) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 1135009371618508858) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 8855301946572114755638) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 7010528434717234380808) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 114360349851686) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 140748628918310) (lf 548883)) (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 9298059833138968330294) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 936845488643506184) (lf 7449944167) (lf 7449944167))) (node (node (lf 756688309476966532) (lf 3391803) (lf 1044949474571255856) (lf 756688309476966532)) (node (lf 16040419471) (lf 139648178307096) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967755) (lf 9298167925027583557696) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368016167116) (lf 1071934784022216718) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893331) (lf 3506545) (lf 8707908142365311565886) (lf 10268893331)) (node (lf 35737953558569) (lf 7084387480700872769566) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1004396186398179364) (lf 1630359) (lf 1630359)) (node (lf 9445818464107209818288) (lf 1062942981286101034) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014166282391) (lf 878301994170105896) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866551) (lf 131953610063926) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 129757338239036) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 8707628904894762926116) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7158066364012550996100) (lf 3408145) (lf 8707664936990316838954) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 1144024269602144328) (lf 101716705222821) (lf 101716705222821)) (node (lf 119311039013061) (lf 7379562422871689527354) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040680) (lf 1044909887320457224) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13691338884) (lf 3424585) (lf 8707718984583891894322) (lf 13691338884)) (node (lf 925745) (lf 7379562404179991855128) (lf 925745) (lf 925745)) (node (lf 132505178579145) (lf 9371954907919625748556) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 8707610881700160389140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560971784) (lf 3539325) (lf 140753461969006) (lf 10330573028832560971784)) (node (lf 12416524441) (lf 7822320294045380313118) (lf 12416524441) (lf 12416524441)) (node (lf 15101272217) (lf 1062940778772979750) (lf 15101272217) (lf 15101272217)) (node (lf 16980549875) (lf 114361155977266) (lf 16980549875) (lf 16980549875))) (node (node (lf 1008911880453079192) (lf 13087752250) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1441187619047702576) (lf 123158187999296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9445746397716005191888) (lf 1071986467847127148) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088509751603462204) (lf 8560118002699601379364) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 936856486041649194) (lf 13221666949)) (node (lf 3959775243) (lf 1144037463741677664) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 9298077849736501100602) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 1153049057083326472) (lf 16175145129) (lf 16175145129))) (node (node (lf 3288457225) (lf 3359063) (lf 1044939574134423612) (lf 3288457225)) (node (lf 133603213631667) (lf 9298077831044803428376) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 114358336774152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017742) (lf 8707745989688981749780) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969822186296669536392) (lf 13087473688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 116559507521576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810635) (lf 1098994318964588586) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 1062953976402378814) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026913085091496068) (lf 16913031292) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602264933327044768) (lf 116562057658446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892547) (lf 765699906710355976) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 936856485638996004) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 8707691961886615994416) (lf 7305658333200028598407)) (node (lf 1351139265865973802) (lf 7379454317788934766616) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 13758980293) (lf 8855337980866691924032) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 738668408241160206) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074117) (lf 3309923) (lf 1071984262045827132) (lf 46730922074117)) (node (lf 34638307680295) (lf 100066161770526) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 116009886548010) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 828753601639153702) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805797013) (lf 819744752982736926) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705591) (lf 9298023796645367906344) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 140751649767472) (lf 8389402717) (lf 8389402717)) (node (lf 16443449529) (lf 6272640672762163413028) (lf 16443449529) (lf 16443449529))) (node (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 7379535399074901999670) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 8560027915313891016712) (lf 7315693605) (lf 7315693605)) (node (lf 17249067249) (lf 792724797909237798) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1062963872409681958) (lf 1204357)) (node (lf 57727649128457) (lf 1008913531800387648) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 9298077847537477845046) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 801715504489578504) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652502148) (lf 3408193) (lf 140751448440880) (lf 900812294652502148)) (node (lf 855780697633505422) (lf 7527091320773662916632) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125297862) (lf 9372081002112122585152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598604) (lf 8707745986390446866446) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546515) (lf 3228021) (lf 1153052359242137662) (lf 10671546515)) (node (lf 11511056563710617518104) (lf 8855274911780210950174) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288981) (lf 122606552842276) (lf 6510288981) (lf 6510288981)) (node (lf 8255348851) (lf 828759099197292592) (lf 8255348851) (lf 8255348851))) (node (node (lf 8191210140627843104910) (lf 900827139132686376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 109963645616186) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 17181597756) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 792723698397610020) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630585349) (lf 3358995) (lf 882798990016872490) (lf 4630585349)) (node (lf 128105521160357) (lf 1135019269370642508) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 8265006138411358617658) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 140746615652360) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2080497671) (lf 3457357) (lf 114361557811256) (lf 2080497671)) (node (lf 7583834161) (lf 8265006119719660945432) (lf 7583834161) (lf 7583834161)) (node (lf 1080978823360118984) (lf 9371954909019137376334) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192058063) (lf 8707628896098669903892) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520954929289) (lf 3441023) (lf 1153052362329145452) (lf 88520954929289)) (node (lf 34638710399019) (lf 9298086841542593069086) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 1004399485335765034) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 1062950677867495480) (lf 16980549845) (lf 16980549845))) (node (node (lf 352291) (lf 13423370312) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 112163608428616) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 140753327775852) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 882795691481989156) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 140751448391722) (lf 2617319431)) (node (lf 1053944578863022218) (lf 6198817661073102192664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 9298086856935755857978) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 738678309348737038) (lf 1925227) (lf 1925227))) (node (node (lf 149536802717704) (lf 3391835) (lf 140750239547452) (lf 149536802717704)) (node (lf 1089971177395601554) (lf 9298086838244058185752) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406084) (lf 1062965519663857672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 765702107344224292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080595987) (lf 878307490654584856) (lf 2080595987) (lf 2080595987)) (node (lf 4362575931) (lf 139649252048936) (lf 4362575931) (lf 4362575931)) (node (lf 2056415) (lf 116010288382000) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 1062957274937262148) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144912192706764834) (lf 17047249022) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1614019) (lf 139651802185806) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 882793497022201864) (lf 1925283) (lf 1925283)) (node (lf 140204578889967) (lf 1062963872275464228) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1677795333) (lf 3391789) (lf 114361020940336) (lf 1677795333)) (node (lf 16040468651) (lf 8264898033328603856920) (lf 16040468651) (lf 16040468651)) (node (lf 14832771277) (lf 8855355995265201438784) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930637) (lf 7010510423617259749390) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039678253408260) (lf 3309929) (lf 1099008059235991612) (lf 1243039678253408260)) (node (lf 101717107957911) (lf 112160789856286) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 14161281084) (lf 1777875) (lf 1777875)) (node (lf 141303419347177) (lf 1044926383753330726) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1810593) (lf 878307491057238046) (lf 1810593) (lf 1810593)) (node (lf 106115691405495) (lf 7822320299542938452008) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 122607895019576) (lf 15101305045) (lf 15101305045)) (node (lf 15638143161) (lf 936839992964333604) (lf 15638143161) (lf 15638143161))) (node (node (lf 22542605918217) (lf 864793393975787578) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 8264979114614571089974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 747672308961034248) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 801731997163995174) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 792726996932493354) (lf 1204359)) (node (lf 92919941079177) (lf 1144019869408149568) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098123534404) (lf 9298086854736732602422) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577847527) (lf 828737102253850632) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 3522881) (lf 1153051258790969392) (lf 1269899)) (node (lf 1071961176731336846) (lf 7084387477402337886232) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092016033906830) (lf 9298086864632337252424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856929871) (lf 765699907515662356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159239) (lf 3449251) (lf 8781713136357328388164) (lf 12282159239)) (node (lf 106115288719529) (lf 7527136360068471586846) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 1062965521542905892) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 114361021759536) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953329823) (lf 1080971124227833896) (lf 12953329823) (lf 12953329823)) (node (lf 9371810785588751548574) (lf 123157785346106) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348696) (lf 1062965523690389572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846250171) (lf 8560081973902582349860) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122437) (lf 3375385) (lf 1071950177185005610) (lf 1122437)) (node (lf 128104984289417) (lf 1008922877850550356) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 7527172404258653405242) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257833) (lf 936856483759947784) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480971) (lf 3440975) (lf 140749836877880) (lf 10671480971)) (node (lf 132504104607913) (lf 7527172385566955733016) (lf 132504104607913) (lf 132504104607913)) (node (lf 696403) (lf 9372081013107238862932) (lf 696403) (lf 696403)) (node (lf 16175194319) (lf 8707655917696434176020) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094446217) (lf 107212584542232) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 9372026940224896368670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007699) (lf 122606955495466) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 13959954492) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 13826023502) (lf 1400995) (lf 1400995)) (node (lf 106115288670369) (lf 131954818023496) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 6272532570977943535624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975708) (lf 1071946878650122276) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1153051258388316202) (lf 10134560903)) (node (lf 4093992997) (lf 7379409281792660979736) (lf 4093992997) (lf 4093992997)) (node (lf 59928551710789) (lf 8855446063959214129210) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 87970460172302) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 1071964470836232252) (lf 82814444134824463330082835)) (node (lf 34638441930803) (lf 9371900836136794882072) (lf 34638441930803) (lf 34638441930803)) (node (lf 729171) (lf 950352989393338382) (lf 729171) (lf 729171)) (node (lf 1657386792662171696) (lf 855774099891798052) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1269907) (lf 1008913529116033048) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 7379535391378320605224) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 950367285326413872) (lf 1728667) (lf 1728667)) (node (lf 17249001705) (lf 129756332032108) (lf 17249001705) (lf 17249001705))) (node (node (lf 12282306727) (lf 878307492667850806) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 140748226887688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099733975230) (lf 1153049058962374692) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4899282953) (lf 3227955) (lf 1098975073886765104) (lf 4899282953)) (node (lf 12819243151) (lf 105563317338136) (lf 12819243151) (lf 12819243151)) (node (lf 15906611405) (lf 8265069192104676802624) (lf 15906611405) (lf 15906611405)) (node (lf 110016824881924623630630988) (lf 8707628892800135020558) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295441557) (lf 3211631) (lf 140753863868476) (lf 14295441557)) (node (lf 135801968418983) (lf 131951999451166) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 14966980768) (lf 1777815) (lf 1777815)) (node (lf 141303419347121) (lf 792727003643379754) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 34636696870927) (lf 954870333990141982) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575607) (lf 9371954888128416448552) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 116011227922492) (lf 14832804045) (lf 14832804045)) (node (lf 1108019664322756792) (lf 9002758795676143108132) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 57727649128487) (lf 954870335869190202) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 7600923349557583544374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1153012773199069192) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686273) (lf 1153022670817132582) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 8560081977201117233194) (lf 1335435)) (node (lf 128104984289447) (lf 1008916280780783688) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 9371900852629469298742) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3260741) (lf 882803388063383602) (lf 11476885643)) (node (lf 401449) (lf 7822257240352062128152) (lf 401449) (lf 401449)) (node (lf 123709085573321) (lf 9371954905720602493000) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438324303) (lf 7010501419716539875348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 140753059315816) (lf 10330428896601853558792)) (node (lf 12416639145) (lf 8855301933377975222302) (lf 12416639145) (lf 12416639145)) (node (lf 1777877) (lf 950352991003951142) (lf 1777877) (lf 1777877)) (node (lf 1675407238955417700) (lf 1098975076840013872) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12953329817) (lf 12215148598) (lf 12953329817) (lf 12953329817)) (node (lf 35738356228145) (lf 109964048269376) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345441489) (lf 17181597904) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020088513050675347548) (lf 801730897652367396) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1220741) (lf 3522841) (lf 8560145027595900534826) (lf 1220741)) (node (lf 8560118005452542083208) (lf 1144030864524427348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 9298059835337991585850) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 1062963870396416008) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955783) (lf 3391829) (lf 1062963873617641528) (lf 113810124955783)) (node (lf 11289920813158002606098) (lf 9298059816646293913624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 950352988990685192) (lf 1990867) (lf 1990867)) (node (lf 140203773452495) (lf 1044916484390223892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428007049) (lf 734173610880778264) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816351084699) (lf 105564391079976) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 122609506533418) (lf 1007643) (lf 1007643)) (node (lf 2023667) (lf 17181179964) (lf 2023667) (lf 2023667))) (node (node (lf 125905424130181) (lf 15033983072) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194036617376) (lf 123158993305676) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876163) (lf 1152999579059339272) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 8560145024297365651492) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 828759092486406192) (lf 11208351879)) (node (lf 7315267621) (lf 9297870665461944008728) (lf 7315267621) (lf 7315267621)) (node (lf 1495254456089550922) (lf 9372026955618059157562) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16846282987) (lf 1062937482520002574) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 3539297) (lf 129756331606076) (lf 12013756563)) (node (lf 34638441930775) (lf 9372080980121890029592) (lf 34638441930775) (lf 34638441930775)) (node (lf 680007) (lf 116008409333780) (lf 680007) (lf 680007)) (node (lf 141303419363565) (lf 1071946882005975076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671579275) (lf 1144021517937393688) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211743) (lf 7379562412976084877352) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 1062965522348212272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248985305) (lf 1062977066146562152) (lf 17248985305) (lf 17248985305))) (node (node (lf 127005875314855) (lf 954870335600754742) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 138554572243056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 738665109706276872) (lf 7047258181) (lf 7047258181)) (node (lf 17249067261) (lf 1153052357497307172) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 110512261111943) (lf 3506487) (lf 1153025970023153712) (lf 110512261111943)) (node (lf 11476983951) (lf 116558433779736) (lf 11476983951) (lf 11476983951)) (node (lf 12322848423038629232654) (lf 8265096213702441074752) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091621) (lf 882783596854083598) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3375473) (lf 1044949475510779966) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 7084369466302363254814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 130856850292846) (lf 1827015) (lf 1827015)) (node (lf 132506789224625) (lf 855777398426681386) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399822) (lf 1135014319085289502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 112162400469046) (lf 17114341567) (lf 17114341567)) (node (lf 1810637) (lf 14966980668) (lf 1810637) (lf 1810637)) (node (lf 8523849851) (lf 765702100633337892) (lf 8523849851) (lf 8523849851))) (node (node (lf 31339370061861) (lf 1135014320964337722) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 9298023804341949300790) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 936842190108573704) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 1044926379994873894) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p37556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c0ad920ea42f06e438982ce81bf037c90ac1b90e2a0b3a907ccc9199a483490748a191a22282909d1cf109948460dc85bd059d483e06f84cd03720b3c2de85cb05ca1a2a06fc01d001e037c7129205038637946648ccd04ae098c6ff8e3f0682029c906c46908ee157a905c3ff0881482610d81e6a40b070c6f281b9240a37fc903c2571c49481671281c31bca098c71f91c78132471a901c4730abd48062008026a3ff0f3426283dca3fb1dbc28551fb86b60d6457344cd9c0e133471251f9838637942f58e43038637942f091f78eca38f2266c1c304ba37921fbc5f7038637940148035006238dc6e183cf099a0fda8fac51d0a1547ce2f8864c883f107c32651f18dba19328f7c7651c35461603281e68ef7011c8c247738ee613d43bd48ed922a23b28f6c6570d1105960b28163004d47ae1b88342900b201442b51e98bea1032402c80511020c428f3c57d0f6d479632a8e409007200c0044807900e00228f1c5fb0d11070e0e18e07081a17ec71f82611c4947860d682dd039e073430580511c820a1c6dd51df8d9e189a8eec3cf07ef11d41fb5137879a17a426283de922706cc89b4873923221ca41fc125102f205c41f48118e4603b43dec81112251ed63da85490f79071e0d981c6a3b7018428551d9879e0fda8ebc60f0c9947561e683df0e46244644f88fb1221203644f880d12221c828e9c5ff23a306cc02081c6a35306cc8d451a5836646928d9c0db2365473e48c8856a39b38f43ae8e44a3971b7c722480b9016216a8e4c687238b1964665c65b0abd07962eb802703ca175c013874f198f045c18041c9836617fc38981c9001e0b3a486c85910cb246c43241c38386205610981c1836601040e0480982b60d1a352c1b3039110360d9840c8387070c7218411836617fc206c04103910b9637b8e4485c721cc48c8880838737c40d991c505c638f411581c285c746c470d82dd1c6238940d6860903f60b8c3cd879d1c7e39142fd86f70d12193c32e8dff04ee36ec04991a310b22024432835304910b8e8d88e1b03f618242ee91bd1b862434315840b23921c94485880510ae46c470d85dd237a370c0fd8609121a18ac20591c90e4a2444406889f0c4e0b9417182dd0e32332c66391cb0e1e38dc1e68033082210341ef84ed1192205445b892f0d4a19cc71f470f879e012430083f28d4b23d447086c90c1217740d68ccb0bf61a2c32786570cba16dc7208dff0e1e468c3e186a5088e11fa8e5d1bd1b8611548e58e37079a00cc1ef51cba37a33241e780490c0247341fa51c98986131471b9181879e012430083f4921b17748de8dc3036623ac404890d0e4a131471b80492301471e32e824ea38b37c40d691bd1b86471c0f4822b1c7a177430491c90986131471b83cf009218041fa840b0c56471447451c99be2471c1158e3d0c1217740f48719237a370c66491c91c6e0f3c0248601239618ac20583f507e647362bb851f09a5472e0d688e911d6201440488571062110c00091caa393471c1158e3d0c1217740f481ad237a370c01991c90d92189c47488eb100a202442b88310886472e00280eca39346f46e18033238e08ac71e860903d206b48e283cd0bba226c474890b07be189c39284550cde1e6c8e551c7a37a370c8d88e1b038a38dc1e685e9006613148e18e3d0c1207ec8e387250f36472442b8805113623a41ef862708aa1b2433791cb8d1a38fa8e4ce1b03f6182441ac1ad039d20464088834a38f07ec30481ad121647164028857039d470e0d981c38bea070a431c91910c5470642c91bf923621d28dec16d1ba146ee3a282ff09ee1dda8dcc4f7060146de28e91b58af6134a8d9c71305a146c602091af844e46b60d981c0838b06cc0248601038946ae33380a1049d46a62ff871305a2003c0e451a7901623942db51a585960b3400785bd03911a462b7851b0b511a3634685bb0d21468e0d7805103a146864958840a33f13b442289171191467686090e3073644128cdc1b902ae056c1685199809e18240e851978142157a8cac58b0b4616843ea8559091d464e2c584bb0a36142a6f3c1f703d6379a8c8c58b0a4a1fec2d5518f8b16126c2248490a31b05540c54f678b1a45aa216c1ad035606bc7b3441f885a107c285518b8cbe1b1a8c4c34b230f1e5c3ca85d682bf057c01344438c12074a21ec44309e610f28c2c3cf099a17f41fb51838366460630081c88cbf198432f855ea2ff113c2af865f092d45f62958146a2f7055c0ac8026a2f314ac0a4517791aa18be49088be8c5b18bc2d7862ca2eb248446a5173888e116a228c451092d45c62c7850b0f96157a272c4eb09ca1f0a8b7c58d07fa112424c8490a2db162c24f916b87fa12528b4c3fd0b16127c24851678f261f628b2c58b094a15c42d351638f1a1eea8b0c44908f1457e2c7874d0f261f741438348a2bb1e4c38a82d0a2b704948acc841125620da8abc3210a5a05221a2c7c30297212446e89328283052c27b814086870d142ae8342a2ab043c0ae8192a2a719f434285d6a2a305840c6514f8a0a13d48a6c085087d452e0ca9144a2930d7c8a151478b06143c2b18598a28b05540c65143820a05f28a0c56508b544fe2c185170b3944f62b2913b8b06165628b8594812f025c04d855ea273173c2dd9137808a072289ac0db059d44ce2f285ed1fb1) (ReplayFast.packedGroup 6 0x157a90cc383068e0d241639218a54f185432652a580ea000a951c097004d4a8608a838f22894a7e3c487b6a53b1d143ba529b8efe486a94cc5710952169a941c63b2506175a94bc07502414a0e33c878b0f6545462c89150a4ab1dfc94191428b2f14542cb515186e64542269c57909a5236e44688951256237442088db24aa05f294ac59501fe237c0be884b9132212a949c74525230e0c17e528f8aba1eda43ec91710f94a36091928b91ae4a2648b883aa50f1d0c39f85d6a50b15d493652838296486a940c581250121a6434817c923f248448f87a4a5031e343db527f925605843c6887b05d249f61c482bb068d49ee44688951256237442088db02fa14cc2cc5279925621ec17451fd86c247f4912485790ae24a2487c915121d452e2c881090712452a30dc5910712186a93bc58f070206342ae87d6a4eb163c1c09144a47f48fc42052738f221e3c2eb5235897e1e3c38b4849909248d41d352718b1e1e4c1c687dca4df12ec2bb84d2a4db12ec269526b87c2133a934c10522e9499e2b392658b06234c2cd4f2b8bde1a22789cf2b07423c4a931c4bb099d498646e88daa4bf16043d9525d81b60b2a8acd1590245496e07f9174811f163c1ca86b50fb50236046800b011d49662c783950fad495e2b987b6999b18ec66651f18c1e17bc8f8525589ba1662929c621060a1de2928c7290e62493e35d86c10bad493603a8418a4971ad43ea52458fce1d042c787270e5a1e1c92252498f060d443d152478b021ee2922c7d524871a9c35685d6a48314b40a24e3d8b0e38f291fc92b11a50de62c88379022a063271ec59911a624ac42089291c7933262968cc89c83161c720523d834215d40b9523ba28e48e61d2923791b648d646e889490eb162c0d08874a46714a432287789c87162c2928e42a4631dfc8a3921b245f234c916c92b125148ae322870aa4531e34913c57d0d061ee2912c5870e7a0d843e1522391a6451a90fc3c50ec20efa90ec0f702e5486e2c3873d06d61f0a90cc24d0bad483e1c2811522a1390e0d18e42a41314cc3d1520786ee0bf2902c7c323fb24a48fbc92b111a0e928f7c3630b1239062b3861d1c82247c26d892111aa16628f2c0f501e2009a8e6c58b10e947061fe8440a37b370c3d151859242247a8bac58906b6054c0be4e438aea1ffc2d548c1922e2302265c4b70a1e132c8bb91469c83161c3bf861d0f8622fe48f8921125920e645f8921107138f60be84eb0f8538de1c587d69c231e4c3a0858f0fd60dd43eb48758a4a21d26f8c1090289370e8ba891e999b1d042c786310bae1e4435387d4999304340a248e58e4e1cb42eb487991ba212243ac5730fe216aa434c3a510b7210442bc92b11191a46086874d05f918763bf87a28c3704248a846058b161a422dac51d0af613422d8c57707c21342266c61d0c36142a221c79307ef1d343eb42c1836a18748c240038386379400184cc835717bc3454029836e370a001ce371c6200a47088857005238441fb8e430e22070c6f285eb1c6e38c40d58cc9199a16c46ff80031be206d413a8273088639046dd80930492219c48a887711ca0af416082d505ae001c70d85b70c0a181c9048e3d00ca018c3ad91fc800716c46ff80291c220fdc72187110386379471b8e3103560b9c15e887911f6217443485b51b7609ec72086550c16000a2dac09300a2486412445b1805238441fb8e430e22070c6f28e371c6206ac136826904de36ec6f88e4105ce014430582bd238207521fbc1c31bca16c41fb85e1239916c62d88e4104de481c6ff45b18052384471b8e3110ae070c6f281ab088637c42d880291c2238dc71882e70caa37fc1368dbb00a2075442c891b10ea16d415e444384d209d48f28dfe87ef38dc71880291c220fdc22182e705ae37c470d82751c82181c8fb44439c6e38c40148e11038637940d584431c8209bc13a827b1bfe37c46dd83330c1201440498e3d0492219c48a885b039a07b48f744438b6638dc71880291c22070c6f281ab0c1637c413482731bfe36ec19980930492219c48a887705790fde1fb84431c7d215e1968e248887070c9078de487ef0fdc42b8e3d088638920dec1ab0379110e71b8e31005238440e18de50356095c6ff826d04d236ec6f8805105ce07c422192130379215e1fb8e371c6200a470881c31bca06ac3798e2504ae37fc13682691b7637c402882e703aa215c48c884d037a487c0f482b88007075400182489c6f389471b921b1bfd38de0e18de504d61336703825d1c4900a601484cc9b87026412740df85ba182c8de409f813e157a014d205038637946648ccd02b6389413182571c7e37fc1a0920d01be386c0e18de5035602640538029008638dc2f682691b8637c442b81ed243948862968146a43f37441de8e44839f06ac4408883123223ec42b8851039e07342d78001037946ce0dc91b2a32b13cc27a9194a3f31d148f0c5290c961dda8dec1ab03da073a6e1c1c31bca09a41358df11c6207b48f042e58b021eda06fce2501be0bb46f8920505aa13340e18de50356332466691bd1b8600c49038dff067e0d048fc82631c7e483432e826f04da39041728dbb0c161a2c02885ef03aa38f442b81f1243b246442681bca40f070c9038de4a437070c12b8de4a43316c40ea40df8386379406f8e3f241f098c71240dfa40a)) (q (ReplayFast.packedGroup 6 0x4d2646982c2a673111c23e53318a0a1dda93dc04707e522064018880a487075c17c51d58c9610f28ccc44d004d460e3a28776a2ff0ff421c515f8616490a6f3c7190f3d333601c803d09a124ae08b892180b6142a48dc3eb24c524662b785a6922f0444013490588b211f409388a891fb1e6c99848fb8b0a4ce2267c4bb099d23d62c1927a91b7160c46d48f18bd24752473c7e71999132e2b184ca91c716348bf48e18082460a46ec38322bd165e2c1859691a307d46f3459d83fa46620bfc58902fd07360d681cc8587160c2ce41b183620b0a15fc1b1057d0af60d882bc83a306b40e841d5835a0752124c1af04910f6e1e683da87bb0f341ee43df879a0f7a23fc58508fd131e25b84c68b37160c2cd47c38b0e1f0a0c1c589030505ee2c4817a830316240c047c58b0e1f123e0c5870f811f262c387c8890b161424244838b0a120a23ec58508f912062c284809027237440948c992362322403c91b100d227648d889c9063246c418484f9236213a457c905115d20ae482882a905f245c417454192421502455c921115521be490886e81af24ac06b488592562212445c88b11f9233e44588f09147222c451482391a2208a40ec8d11039222647d8888910723ec441483391f620ca2dbc9190b6d200e48c8802919b246447a45b791c216da465c8e70b6d232647185b68a83233c2a044ed919613b2417c8c909d9204e46684ec81af20bc06b400990260022969c78502a64b4a9a3c60903a706b40e95345820a05f62c4817ca6871c4c06e82ef059d4ca60aa8195021206323e3c5870f8d45262c49148a60b14b4982516b894245aa664c321199149760dc925c8b6b12ec2da52ad8b164ab289bc033226d47e618f91f8a31b16448c651678b1e459a228c58d08a145760dc915c87df0f3c1f743f5879e0fd238bc4bf0e2d038626080e083cf06d40f345ad8b1616b22d5c58b0b5516a62c585a88b4f162c2d344d589761352268c4bb09a1114e1e9845287e30f3c1f843f3879e0fca248c58d092110261e88408849f06dc12744938b1a124a247c58d091d12562c68494892f163424b47dd8b1e1f723eac58f0fa91f662c787d89bcb070c6f242d183720b42169c1b905a50b3e0dc82ce859706e416542cd83720b3289ac1b92269455e0869156832316440c851458b2245120c5c591031506362c8818c831f16440c747d78b1e1f5a3edc58f0fb54b7e2919328a5a30e149684379832e0de2965c78725bd48d61bd92ca8e8f1d1c91a51c7836e471a8d5c1b7235545962919164a2ab16448aa5341804e47940838142a5071dd43b992e10e7e4a0a99fc115071e064e2c88192a67b147c3978774a6770ffc285533982f614f423f5337802e03ea921c1010b2b145c2c181252516165241fc517228e20fc46f4733806e021a395c7330e56490a99ac67925754cce2c683fd0a154cc63df877f10021e8c322932f8e321dda71bc58f0e8238da996c4250a154cae08a82fca653162c2b884a50b514c9e15686d8916722cc49253258c424c8e38c8772a533162c94c53218e821f9c98e531f821a051a98ec58f1c6f1e4c71b45998b06166298dc449263315c424d8478a62f162407f817c90af215c1d45315911a0e9a989c78b0f12175a988c54b0aba1eea453c917114d4c3e945811ea61b0ca485b43a387464ba409253018cfe4c0241dc83b122e22441d253018cf2175a8b5c6b722d524563f0878712294b963c3839525c924a6495858712521f0a925c58f0d6a4c0248ac58f249521de48a8876a6171fbc3c3858f0e82492a984c7850b0e0d9c39e87c29c7b38f4983c4dd09b60d12982c74506421de2981c66b0f710fde2c8839307ed4c061ca87d8a5ff049c452526b819a082c065516b8b22030c8b544c9896e1322267c4cf24d60f9c34552fd80ee034297dc0771c194b162c492c4a5f323fc36c52f78cae4aea97ac3fb0835134e28f84d2a5e71de4309850aa5e31f7c977c7410ee9105e1eb84168887163c3ef8442901f0024468880ea5d71e3497552958b124a52976c0ff02454bae1c592e4a28716241b59142918b141c0a148b391ba231244cc0d1105b22644164127925622ca08fc12709ba047a972c58f25c94ba6944889089a712ec269526b897649aa2d8c4bb0b614b9e46f889707554b963f086b50fb1240e4828902a5c713dc2848774a5c31d0c3188770a5bf163c3ef87410fad134e39784d290f721ec49592dd911a0ea296dc7ef244d4b662be87b8a5af12847b348698b1221a242dc35b01fe0e9442d9174a5ab461444752d386d20d162c38344a40b161c90252d18b2204540b08192a59f0ad41e052cd8892157a957c5830ace1dfc95742fb8d3a3cf217cc2f90a120bea1a2c34502f94b2e3a692b38b1e1f9495952c98a92152c1a3520f8b22483a963c3510749110e1c38442a58b05f442d83a8a587215c1d351b7897646da443c921110d4b0625b83d7098d4afe01b80a6a57b24ac43d521d8af64872463c92b118e13b295dc7470e96175a420c35f108249a295cd237075146d625d91b4a56f14fc90d51f78b1612ac29185a6908321041a891f6912f226444b52b5926222e648288b8a5671e1c3eb52b180ea049292ac58906d64952957c7c3245e1662956c7f90ae616aa950c58b03324a8290cd18724314aae1b783be86f305541bc52a9897e) (q (ReplayFast.packedGroup 6 0x2ba2a87d50f16f15466128825f04ba40d2a8bc25704b241ca99bc00b266d545602295138bfe1a92a88c00d003a03eaa87c36915cd543607f9159262d542e03a8594924f01d449355098a621662a83c4310842142a309c6130c22142aa82c491051a123aa81c8ab08bd53362f894ccaa03095c12e9024a9ff1a0c05354fd8e7a24a64948598a9f717ec35254f9a51a44f2a7ac10102452cc660e94f5166153de57c8b8906d62f8aa7ac36b196d53ce9458598a9e30f5c26454ef8e2644d2a76c4a30b5953ae2998531068953a60598e88a9cf00fc07d54e58a4616aaa71c35f020a23d41d254e182b651da1f4c3e901f216d2a6fc49509e6169aa6ec68322c1536e18d8745294924a649488d2a9b315f43418478a9af14a43228438a9ab0c5ca3152f78bee4bdaa69c2c70e694a7618d929ca6ab1c649aa54d185624d3aa67c36f078153362f787b4a9970e0496554c98892531e0618496a98b19748f154c389461adc38454c1a76e120aa5fc5470b4d1c1e24e8706a97b451ca5dd2b711a552e602c8732a96f0b3ca3ec01d001e029a959d47d0b021f943c387b90bee163c0ad837522ce0d249598657036e13ec95d94b587a6157aa59c317056e0f02a58c6b50fb500264678008a95f1ad48b354ad80ee033aa55c7fd29530c6c15a9460a94f237c41680cea94b1ff491954a3856a52861b883c0a93f1acc247549da47e451aa4dc3c105620232a4cc37f2595525e1bf86c50fb552563079272a92714240c9549183ae077417c948f858a009aa46c7d70fb651eca45c7790f221e3c30785f10bad52264418310a90f49cc3ea5485a28e0d940a988d323424d1243fc87f10fa21e4a41c92f228552060a983690f0a38f2a3fc5fb0819190e0eb823a8c7318e432185d6a8fb1f943c382e4a8f71fac97754798c860f8c21c54778f260d1aa3ac11503260a2c1805473855a51c603980d0a7df02cc9f78480a8df192c3bc546d8a7a117aa35c24d069151a605980caa8cf02cc0bd54658afe157aa31c2b107814f7e0a993dea8c30ddc1e0545f840241a2a2ec07328b703fc2ca515f80e6457aa2cc8a310a93ae684284c51d71515e3238772a8ab1afc35c85d6a8a717e41f954518812142a9afc10526bd513e05993909187131c4618460a89b041494d873d105e24ba9fbd3f702f5512e20280c1231d51262fe83eea88f1fa49775445a4c21662a21c10b011551060598e5aa87f1e4c3ee543d8a0a1102a1dc1d7047d50e60868148a86f0ff424754358a76117aa19d2610b3550c603d810b28014cd633f9334a85f13d42848142a85b010c1f8542b816605faa14c52d0c8e0c9c3bc53798ac6143c1eb9378a84f191c1938772a5071fbc94154258326508e05b80bd004d5086054941f893a11249bf541d8afe45ec0b953bf87f64efa8b0c49d22c1506e1c387dca8331f9ca0bc7410ef150560ec8066a8271f7c3c394118e821f52a07c58126b150361638716a817030c0c9540989e6141c0a354078e7a4dd2a02c6410bad500e2248496a80314b419381468c0318048ec53ff9eaa3bb40f88ed8a7fb14240a453fb917223629fcc10902914fde274847ea7eb0d940a99344a683042c9a053f38d3a4fc6241848109d24fbe29e817aa7db0ff425853eba45a049c3bf869d0f82139c2415389a71245f29f4c6c10d7623929f3c6570d154f9602c823aa7c723a446686a0a7c3141424b418d872606329efc369262d4f7602183f2a7b71c5489a48b3898e22cc3cf48138b0e040439e881312661f029ecc47d256a1f029ebcccd0485249e07f80b3024222de94488b6902f205c49340bf817e46329eac095014d4f4e2ba85230b514f460aa93cf822a0e3c0c653cd87f602cc45b88a7083522064538418815702ac0578880a797117c29d879ea71314a42838509087e4e243bb41df83be1d3c30f53c98e8a1de21f3c51d0e620f9c93153c78e9a0e4c3ee53c58152064a92cc78724b14ece0ad878d27654d7e0a9935ea787015404453c181fe4efe05988faa77b1e4c3eb53bb925e040441753b98fae1f541ab8693030212049dbc8b9108d4ed6989855ea7671ee43db855f0bee196c34553b188e2029a9d7c77f0f814eb61c78cc6a75714ec3e053a98a7e1f0a9d3c24b06914e9604b80a6a56f46849169143a56e450a9d1c7e30f0e1d341c887d69233146c48c53a1889e1aa4247539f82c2064a9cec03901114e6e22486c5092522de42288b711f546668cc855ea70b0dac9c2921aa733147c269872f01c6498c09083d5272f13a420c5395806e029c00a8088891b197c2468452a5c34b8498987b6a727028c01353898e324e229c8c3fb08fd4e3e31388c911d54e3601e83f0a71717dc344538987aa131a9c3c44b0abd245e08b8916a70b24cc43c8180a70714943fd85a6a70314943f885a6a6ff1adc2495177a2ee131a9bec8d3234205ea917d22f0b314dee22c88c3915e230a9bcc4c90c5e23542cc5377821e009a9bac77f0f854dce33786d6a6e30e54965536f8a52192c9b6d331087d4dae2fe83f2a6d31124247536781524d961fd8482a6c714949b0c5750b514d7e3c2836506894d76223847ea6b714f423f535982b605ca9abc10f01c14d5633587b4a6a71e1c3ec53518be60fca663c1d7060107760ee8cc6a69f075c120534b824a4a249a5534d8f0e1f5a9a5c8d70585) (ReplayFast.packedGroup 6 0x111c482563d88c258f48a3559582c216443c6857d0abd3c4e25e83d10a5a1d042854f0f8f0a56521cecf1307360e74787566d8986590ab35d04d2112094c86f56698a2e144c51b5477a8ee28bc3398a48accf147cab754778cea19c4516437582b60dd4a3b55918af6564298cc3cf07a64c62b32c51b0ade498ab31c1e711a1598619287410fd656b2b2fc7990abd51ee192852d28f559762c69648a23b446c84386cd2239382611481c69be7158c49448d19bb238244688f71040237cab2dc3cf07a214ac21f5659aa9245e23b3c4bd07a21d9c3aa850aacaf0da4b2ac7c32ca713ac0be459580e6165215bc2b707910cee19d855eaca335e41e2564f8f1a1ee2b26c52b079e0f44324914cac97163c25e83d12c631d34b1856498b020f4c25e964782b61e342af542b86d250aab22c49d29b1590e1e795a7137553661e783d329b159062978480ab231484ac8563f8f0e163c1e984bd0b0205542af55038aca111ca819146ac7b22bc46c4e099bb238247cb81ef1fd5535e1e783d129ad58ee11591c2ac73147cb1bc57b09a158d628f84d0ac6714b425e83d10e8a58c6086850aa93b52740be562f822a0c02b16cd79069558ae34483530ce240d2b14ca0707ae2832b13ca31144e0f5c52056258fce5042b11d5a90d0e19643ea5621894245fab0fc56f09a158760eb83830601586e3979280a80b18dca02548b8a4a1fa43a094470fb6522c3eb47a7854e56ba3d0c7a10a621e9aad7c6710dad34de2ba95ae9a5f0a0411d4d0f8a6214fc94a4d0b909624d43e24d079a16343c69b825d1a0d343e1298d0e9a17354468582571a5d35e61b891c68017002c6b0c015014d34666bc8d1904ba098c6b04d199a16098468c51dd808617e48ee4d699a3a364c12e8d689b5736ac68a46ab8d621aac2eb4cfd83ae0bfa678cceb19e2098467e56199a7e095c6bf4d4b9a96095c6c9558d8b1a162cac64db18b1a162c6d0958d1b61585e6d88d9304c63472b0accf119fa098c6725613837206dc1a551ef86aa47bab08c6690bad583e6758cf104ba33922cec1ad0b39583690981bcac0b01640434dab9ab609746bf4d99836e093c2e680269a1f09446874d799b0e354412f8d0e9a9b140427887af0eed0e866a683a09ae317642f685eb0bce36646d5804323b93556b0281bc874335e46aa83a11ae1582e141834aac13054c98b56078bea08c401d81c6abd30894af45605903a214ab01c5c30d15580611b95ff8dfe0ae2afec58f0b161c0440055fb8b1e162c37b8800abf310d404555f78c2a079aafac05900aa0a4aaf9c58f0b2227c450c836912dd57c60598cd4abdf574c59155ed86d22f92af5c80b03a957a630a95e780b2079aaf2c8a725e9578e01c808aa6bf1cf49af4d6fa426571a6a6cd6f1aa20e6c6a655e183b608eaaefc567290157761b1836106ba2bf2aedc5152ad957662b19480abaf0dac1b38b06abab013cae055d386ca30d2ae8c2dd106935be1ce839f1add573e2c6858b2b9b11c425655cb8d9e57263038628ab8f0144ae055c580a207325aec36316b9570e02881d0ab83182c0e855bf8d9256a2adec095018956ee02895b98c120742adbc59b058614bc26c847ea47f48fc0c055b58c5256ce4678860ab63015406255af8a4e16aaad6c52d0ef156ae06192d0ab53195c34355a78a3e15e43979262ab4b1abc201848eab4715dc224849d0d020fac23c53b58afa4ed2ad0c3f90d26125aacfc42f0be600f41fa536d8a524db2461c511118556762f785f70ee1566e28a9564ab331454161559789b213a42cc923f02f9565634e95950f82136c273859927f611f2acac931126622e4930847d09b21662ac9c6410eed564607b84d0ab07240c46c4ded8bf217f43da4dd99bda080c0fb820f1bb137b6ac1820903e237b2ac1d5831bb9563e2be86850f71491e3c39246ab1b11c42584135826a021a7c8d0191f22095c835558bab1656347e082611f59563612e825f2191562e7c8907d04c641aaac4d58906660cb48195589a18e0cc481f5587905a237a956c49b0b4d06960d292acab0b0a7c59e558383fa3da2ac0c229235955fe2fd91d0aafb15bc28d85aaaaf705841a1826d031d55e624095778a5e1662abac5650b3155ce022804909a155c603a8bbaaadf15ec931556da9761662ab5c5670aca2f0aab4c6710ce62f0aa81d50311a9559e2bd9358aacb159c2cc5563837206dc1a189a4aac3211c45c88450b1202cc1fd882f0a6a11faaafc53b08f955762a4854b0691556e0ed861e8b6314742d855598cb6114aaabc03f008613429edc34927b60d0aaaac5ef0479057ea9d8191031e044c0af55538f061e8aaa8c8cf10a9553e0aa857f02e555362ac8478aa9705840c7554989ee141c21f5345a93a4d12aa3c7f7244d551639e92ae85d31cf41745543832e54f2aa0d45907b54d5e0ae9356aa7f043c8a8553d8b0254e2a9dc10f228954e60aa8172aa6f20744775535891612c2a99c447090154c63c68346aa5f15643ec552d8d3a1f1aa95c10101fe2b9a9bbc11326ed54a61b883c4a4ef13d427b9276aa4f0e043eb55258186063aa91c5cb0d1554860ab84530abd5306a608182aa3f1a4c1bf87da918715a41eb88c2a2b304148ac9344924f0fec493551d8f221f72a8dc6750f49543ea8d950f1715546ea8d8b9d06ca2beaa8dc36706d6)))) (q (q (ReplayFast.packedGroup 6 0x578e0a4814506020784af148819102235ab8bc3e92e2e5aca334c44b049a19a2bd3c12727dd5e9615295aeaf470d8c95757a18cea50d4a8d579f85560eaabcec2a907515e6e1ad835f16f15e6636d882d12115e5e082979587f65adaaf6c36b2bd959f60ad967caf270f5c5cf57918d260e2c3ee578f888e5d6a8cbd1970abd5e361eb8c1aaf170e0c0eb82b3052d5e263a7933aad6f02cc22396b6af0f1d341c3943e87df17e41f7551b8ada0d54a8d57858ada4922bb9d7732eb55e0e291849f0b4d5adeb5b8180aebb1d341c8975caf03492496a83a4a32f1e4c8cb83492eff199c229577d855e0eaabbdd1870abd5de605984470ada16240a9835b0f0605fc26f884309c61502bbbc0b30199513e223944ea95f1fb4942c38b295d146e28d9284a4030f449005775a5120d5cbb253cb915646149e55773819a22c641688b0aee31e341a4824d0d155dbe41280ceaedb2094066576ba5764c72bb4c3fb27815c6e28d95572e355d9e2fc85ef08715d9644883a8aec71d341c887dcaec31d341c894b0aebf20ac067575d8fda52c2badc67308bd53b605480cca32b1fb435984a329da46542d35759854e034226fc589088e02ccb5c817b09be5d5e2a08842aeab1fb48fb575387aa1c64b3257518c921c12ba7c74d07221f6aba6c2511f755d2e3bf878318695a462239690ae931b7c14956d58ada5b52ba3c36306be308aba2c2a916ed54ce14e83aaa4f30aec93c491f911e14fc48f5335816605ec9db9532922b1e1c3f0933512295d0e407885eae8305642af573fae7e30bc1b18c5aae7f0d6c1b48c88ae2f245cb8b573d899a079ab2fc5d10b9a0f4cb2f573b892e1ba424857398452474a300c07714d901260248600ae6f0fc41f7870f007a17cc12157358dc21f52b99c0751bad5cc66f683eeae5f068c3fc83c8ae5b01140e3572b8bee575ab94c6730db55c9e02294faae4b036c16857238af613548db96f327b95c862e085cf0d155c7e0608066ae3b43bc84a825d1fb55c6e28d928526d6587a666c42b199a0fcab8cc16b0abd5c5e20091f4aa4716f4a91571584ba3f72b89c65d049d1186859906704ba3ea20f2c1b9058a079222ec45d0a5e1182b88d71106d20d94611571198b60dac5f756e9add22e5a9a8c4f509ee0bfa214c42926a15c3e15883c8ae130c8cb84570d82b61e4c1a4570b8bf2196c343570985620efab83c04501f55c16200807f087d5c0e059847eae03015404356ff83ae044617c830102220b42b7ec1e106015bee2fe804323b1519e07f9466adf31d343ed56f789e2157ab7ac58f235602642af8791049d5bce2fb85f909a95bc615a83c8addf1004220412386d6048ab76c099014d5bae36f8290add30da45ee56e78af65a0e8db9682a9072114a4156e5a076409412e8f8aadc7101424b56e1875a3cfab6fc57b0abd5b76ac08fbaadb7030401353e5a7ca090ab6cc0a92cff1284b3f56d58f065b528dcc4f523714f969f28088adaf0dfca5856d586a6546aa36d46d262d5b4e15a83c4a66b4cd43dc56d18cea117ab47c4a12d1d53e608094f8822705548a2818f012a044a4f3c379170d27964f289e7004d4fb621f93ed08795b3e02c808a9133226446f517787ae45dc2cc55a98926125c1fe84b4aa3b56a4a8e8686a32f163c3c9919706915b361a990c8ad97010cb3b56c9a30a22ac2b6867527955a0e38784d4a9a31484b414317862e5342b63d677008200dc12156c5823a032a267c51d099d5b0e945913aad83105406856bf89ea13dcb0e55dd81fe4b4a589c35f06b62fd2582d5dd160a2c4ab5ec35110b55aee291849f23815ae622380b302f65ade9db847ea2b3448c84b486986c621a429f9204824704040919159106e14fc916921aad6b054c1ad92c4a2473c6c2d290889d93448c76484c5222150d62989434ad6703cc07c8026a9cf19cc33a8c5ca69b1f8c9a650a7a9ce05ca810cf990972408273bd05521de095c7ed4da79abe368c3678da69cd73a1473582571ced409e8139041214e0cc48645027ad6640d41969026ad670ccc19790a2ad63093cb57c5bb0d495ab61e884bd0a15548600e84c12a415aae33986d6ad5309d413887dcad4f5644290936b2d054d0627b9340ad4b09ac1348300ad47041c0704f93a0da3e4c1319082ad43042c033541588025052b4fc1b9036a0bfab4ed06d20ee1314759569b9d76431426290cc918b13cc46256998802019ab4bc36306ba2ba2582c35b16095a162bd85212d095a5602a9693806e022ab48c4b70ad21502b47c6b7286d5a3634e87c7256a54cab45c3910e9a043418e8cc6ad1302ec228496992ce25a4013497d92fa25fc0135687821601f40a15685ab225a0c2fe955707e55a0e07b91b4ad030e24aa5567f8d6e3d9ab3ed40f007e59e2b3dc523093e16a2b3cc78d069259de12580a6a9e315a4a784113822603640134b0586b20d745825385820a4e12aebc65d0d15545e1b095d6826b00e409a44b984a2545a06bc4b901ad3c4e2c78f12aceb1dfc9125673843a52e2956c5712559560601d9580a88f1494a23418d822a06328a8c10922a1587e28d961e9a6f068469b41a58a4e06929c0c5732701557e34e955f0f8938f63bf83631c7959c6424817eacdf05540ca8172a2a3066c8a851f5897647d2246c3fb08f902762af809d091937c60ca8df0920b) (ReplayFast.packedGroup 6 0x48cc29488fc829f147c937406ba43601ac0ba8593034e053c5428a87128e2a0c2b3831b0b36234c46b88df11b2468409388a7105a240c9f98a7d08921a5c53082ad20c629e428a841a8d2f11242c6874506360dbc0ad857f2d7e075c15881dd2b420be411d82410eee0b1c01d85ff0112603439a414fa27e237c41688d3024e468428b836f2faa056c0a786972eb201cc34d93f3169d1a6e034807500e626145a28b410a52607c1fe84990d8610ec1f192188d2f1d1418d836f2faa056c2bf81d70562587417c85030d2e5b14054828f014602941a094b529211a5e1b797d500d201d418b86370c82192c4d79218829f1d1418d836f2faa270c055c0a3014a245c18082fd03c2523a035c06b150a2a1c5398567253601bea19893280d705d42c981a706e2486c89f88d311aa237c05591a1024e18bc4168be317162f842b3915f169e0c8c15897591716159c8af8b4f139e27244e6806900de01d40358bbb0a52192c12081d924d62f5c0a78bcf22de0a2cc0f414f8a2e03fc05993ef278205ec34d869707f205440a7843f101e0f5446584c6a4d75f540ad85b12d66092c9ed40ab8a2e05d42c981a711a6237c8d08127245a20b48a18b8727e62e040559473167502ae224858d134626844ce88d7251203fc1b8815b0afe07a419182b12b4261d45c1926b024a0484b62831101ce0394055526b80d201d45be852924d561d6c06851f16fa01d409080e324de0294a8993e4ab435f5431b8641230e51ac954526b87fa1264220441b80ee188c06786d9083602a4ad05063855a45bcc0f8499015209ec9359062b0e70c2c0924de78eee19c46f358718ce21e7a465c71b0e3a232ab62c0ff11be20b446b92892d8a0492c37c0b311a6468407f945d0a6605ea90dc1750b26069c90d986d8ffa0c6ca51545d8a2e03fc46f882d11ae4a2403996c50b29486e0ba8593034e056c2bf82b506e25f54c3087fd29460c14191921b11a60b0c2cd85170ace2a1290dd22d24362f345c0929b179d486e91691a1016614eca2e8105243605ec5438b4f0a661652a2ecb8914e62cec2b3945cb0d702cc9c258698c761dcac33c127234202cc9adc18102fe13a49ad586581fe0602c30c6b730c25ebac31c5172ac961862ac849d26d256941e891870d0211e42f98704af5f1634224849d2f5e4da291bd2370585617e2828494b0bb0104b76546da34222aca36585b860a0bf28ccc10d0e9a5a7c2c783910d220c0416881e1097e4662c2cc52b266552d625e94b4b0af0a8c06658558166313ac29c9cb27ee2f3a3f0d59107c231a2395c7870fc21f5435986ad0b1e12ec290872b0a16006420458519afa095c69e584fa1de40e412a9076ae6b1bd4b9a584d821a0c7467e584b8cd611a42388db11b3e157ac24c5670c39611e18e961cb08b0b14b51584383ae2d9ac20c44909254536295914cb07f2ff45f28bff06a619c43c1983d8ace55946e187a4b07720cc44f44c78ac6131ac1cc4492f5e125abe3c7830ce25f1abb5c67d0f5e5daac1bc1d92d415ed61a797b4b06b02a4059941f182d568e151835507554fde25d858d08921274ad295a2a59b1634966453b8166049c8d0853f0a764fdac19c4492d1d60c603a934aa7e702cc9f9582f88e211a424756db81765b6ac16c50500cd60ae44e88eab053067c542582781664fc2b94c2a72e51609648b8300ad570a9cb5556c5ad8a0482c11c67130430a9c36d581f88921264a1b4a9382a64fd45499467182953561bb94d4b03b01d4067581b8b021a0c224849d22c256949138ded262555de42391a11172234cabb847eb0331634ad292a8b02705ec07f8a86a7f71f543eb869306ae55e40bf85330a7a16649fd8480aef715942cc88d32342049cc0955a3ab465dea9d0c49d089256942c683fd27424aa434083e322c14aa62eb91872551605e2998598b02b1d341bd87dab027111cc08c0b327ed603e054937eb01b05b42d8580b82f64fbc299812711a644eaabcc847234222e44699578a93f112424e949eb0130b1407048819102165a951c4fd02164a8ac03c1cb0d260a4a9fec4f527f94e9e31086d282cb05949d38026b00b17e48ec580382b6584aae9d5ed2ba63002c00c2591df95ffe8d681c501f21352bfec02d2ff7179c0de57f980d20902a0dc74d28355fdeaec8bd2afeb0d3cbdd57f3912a4984acc57f191b60e9abf7c241047218f435257ed91a65662a86d50d25da14ccb6157eb869e2e72bf4c88b10c12d761ad8b5cafcf13449b5926ca88b511444a57e586b65f8e1b18b9cafc301148d65153a2a61eeabefc1b9036a0c0a589c36316255f761ad836318815f6e0fa95d4afb30e6c1cf8f10afaf0e7479957d5837206dc1a157d38a921f5abe8c3fb08315f3e2fc85f724c522ee45d884b02f55f361b29294af97170c34457c98b9e1a22be3c3530f494a562b39294921b243412457c581fe041454a57c3805a06f2be0c46d28595efe1af81052589242e2db890aa2d3151c8b443eb87d61352bdec897074d5eee15783a6af73054ca1557b786aa5ed615183a6aea7025c229484988b25d4c3cf417d909205f28cad1950d66128c2a38549091e14143ea57b383ae1d341c88300af630f84ac8539da66e4e72bd7c4f90abd5eb61f0843cae2f16c40519716a49315ac92457ab87165382b38c2af016659c2bd4c49b0b51)) (q (ReplayFast.packedGroup 6 0x1f74a5dc6930d8a4fee2b38c7927e3166c9d0c8d92523240c3d351ef810201ac0cf8a0b0e822ff4c4b85670b36236448186930f4d3066059937f0b360d5c46987dd2342049c51fc69327e1285e3eb835701664fec26e84d9277214f4a604a0ba6420206035819f0102282c5f1806b033e02042968a0b0b26200450b806b033e2eb451f98a70ace056c2bf84bb29a21c641aa859b11aa237c8c288970f4630643be92cc947f159c9d0937e9417164c4008a0b0a5a47bc51f8a1725222e24a10d2b711a6451c5ea529182b615fc25d97b125224b343be83632842628c082873d068a523e299859aa843234c95b8b88a523305ca5d93f6947f14b46458c7b147e234c46f92b7105a2ffc086874506424c143ba85f1070658741808b6703c6418c3264a3fa28e28fcbd88c82a3df14b42c98801142e4a448f794210a1e62acbd154218ace166c46992b7170547bea68871923dd4996c579264a523159c65bc59b11a64adc5bd4b31af7a237a511d2b724c9282e2c988010a5a282c5988a17821a1d1419093050eea17c45118a1696635fb459888d32f6228fc1b198ac947f56646344a0b9416164c4009305064214b43a287750be20434bd78a1694470434aed4a0b8ace282c1b1937e94171dfcc5294d12f621c64c3549e987f655da040c06b0a5a282c040819f13d25ebc08687450642288c9824a0b80d6282c08680810a5a1d1419093052f5e288e3ba863b142f534c9484a0b80d6067c0ad857f1416288c65b8a172842451cab28c1f09ba0d7c51f542191be225cbdb93a186be2e2a50bcc7d0892285a65bc15b0afe12ecc29877d259a2f3a511ca23314e159cbd8989a9447159c6008105313231acbd898a4941701ac0cf815b0afe1dfc5119853141627761b1877f30c2559426d87c313ba24d2505d8a90892282a511c77f30a661ca040c06b033e02044f4948f00d6288c296810d06421d1465b96ad0b1a28d265bd69f184b0e0c0554a2380d6067cbd78a23228e320c51dc3630586166c26e84db29d5288e03583210e8a14b44698a2311be20b4469806b021a067c059986706ae0c04c21829f019e01a40b6814693d3056c2bf89e91476323c65b8c250ac6451c082835f11a64dfc8d08cb12842060251dcb31306a234c8a38a3b147a32ac9d09599193560d68d0922d256e2ffcc1a8363183b05fc0c0853f09c92cc60ba97ed11a6451c60e8b3131095fb695b8bff14470d8cc3349e982b615fcac897b1079e523cbf689e9256e234c9fb959914454fdeacc8c9693d327a49fb8c16afdb5fb41b1986711a662b69bf853101664e14c51d599180d5fb65ff8c69256e5fb2c30c3632727237c4eec8972f6d0206035808113b94dfe2cd986711a502060b683210e8a0434b4f852d02b661140a3937f094e535c03e808127254dfe052937eaf5f0c843a2810d0a5a576eac880f72f620fb40a3937f8706587418081e101152776035819f02b615fcbd7877d0ab2614cc518a1713ba629a51fc15b0afe28fc5208cad2742327428a88f493bb0d8c4ee92b7111a5eda4eec36313ba143c9bf49dd86c6056c2bf89df13ba30449d08c030a2a4dfec4797b6942f282c63e8c85142e12749bf4a0b8ace62a4c309231141628349d095dab0c312744ea8bf926ff451c46f882d30c24dfc14d94ecb14701ac0cf97af0efa614cc5298a730e762b4c52585382b615fca6895912f621c641e7986b30e647bcc29587382b615fcc5198730ace55b428a8b9eb14727549fb8bf6b0d7159cc3591ef31372eecc4d8b8ab0d72eb4c358b7aaf5f01ac0cf98a32f5d62a6c548c74b15f321495b8bf8af5f15fc0ad97af314a629cc5598ad2f46143c5e358ad8efe62acbd1850f30d62e0ac55c36309d6136c47ac8f52f6d306660c835f2f6d62a69188bf6abb72fe4aed8c62b14f2e2c5eb82a3020a0d7c1aa850f11ea0e9ac52cbad16f648c45d258a380d653443ae806b2b220f3ca6887310e321ca4296819f31466292bd7c6b72f5d62960ad857f2c264fdc5d191ef179d628e2b3859b2b220f3c07b815b11be20b4b0986ab313e11d4382829b2eed62863618496b13f15fc23684d09447288c51293f6b13b1a4c15a8708b1370414c4cc0b30a2a165c1fd88d32aee049c47d5897871650fac4ac6470ef1624e8d0922d0f8a1f1c29f9652b1231c4c2ff8734b11f0d8c446889511ea48b4930950909c962361828776b1170c7c3bb58898e861de2c43c36b310b02cc9c298670a624992c41c6810e696206012801301f55c1e06d9706a51b4a3489f4b6f80ea2dba489c5f5122561fe3f9961ab0fb18d43bc587ba5160482c3cd5152e4e1eeac3bc5f70e690faea8983eb0d490c5e325831683cb0b1c0f258758efe1e92c39ca1727ee31f2aa3c78d2a8d1afe26084bf059d1ae635c86bf11c9110e5ef8443170d612e01d9512adc70d54bdd55a1860e0ea2aafc7c709ce557aa47d29b17c551ce35a9624a7834984ab2406b82ea164c0358399034d4d3e323934e91fb20dc94491a111ae23f294dc78d25b5131e1ea84c6a4df45bc13d981ea4d70d242af826d04de13e424b521b88925b8a035c06b0b2605d470881a6939b01ccc3949c9a4c221e447ed13b119714cc98b469b8a2e03fc1b5873d2ada343c299834480d701ac0ba8593034e1e34aa387f30f1a056c2bf984b0f711a5e39e83448837) (q (ReplayFast.packedGroup 6 0x2a24b0483570ace44ec46a918515260c6c1e0831b0e821fac3ed87d70f1e09d40884a938ace5f1c5494a898e821fac544498996a202043a081750b26069c3f580ff00d62a240a993f52c1205ec1ab80b30b2612cc5ad8c97182e01d44c44b5b8b2612cc2b3913b11aa46145ad80752a16000c182949a96b7159cbe38c9495132a241bf8c4f189a1f6c2b38693274244ea5a8c1750b26069c0408a8d8e821facb6b4a8981fe02cc0bd81810a660d5c89d87db11a61a4cbd34a1b854e033a4f4d3e10fb52626a6a894b811a000a35ec36902a602cca1595972aed131e34987c88177145405d431789ce1f2205dc0b313d1020605d8081062e2a1c05d8081062e054c07f913f11a646840bd80b3015245bc5e74317a90230442b188d3227e603453f4081810205d42c981a701760c5c543408182ea164c0d380bb062e55c40ba8593034e020405d84c70a2e286c16144c797c20c5e9af94811822159c2b188d32b320c5c55d8a8d157e0f9628f84c6862f3044469913e817702040358bf1173a14a40ba8593034e01acc0680bb129a252c54f8aa10a1e158c8a3956d11a6237c54491a1024e20b418d93f3153a0ddc831916f303e0ff424c8a6305161af436191f928f20be447281358e261cd205dc69b0a2e03fc0ba8593034e01ac16188d3234248b409a916f303e02a4349817b0a7e1f0439b88d3234203fc8b780a903020d5c0bd853309320ff4c0f85170a525b14a2e8069087611041e783e50c962d444c4831b01760a2cc12413580d61a6c28b82c311a604d409391a1062e4fcc5c943178a2e3134059986f2d8a2d6c034831697e301ac53a806b01022e3c03a8c8111be20b4bac8b9897db01cc5ab4beb8ce22e6250dc8df105a5d62263c7f30e5e4a7209ac12723422fc49f98bea810305d42c981a70102234c8a384c7143604d416184dd09b6145c9698ad69437131c04088d32b32451c0ba8593034e1ff45f68abb193a286c50e851706d255946558c9b3036324a5f6d59922023104a4085671771131e04088d3228e05d42c981a700d6131c09a94db18aa2a7c34d8bec898f56648a98a992202145cab28c3e8103468460a8ca100d60204c1984c7228e44fc54f44c7894e05d42c981a7098e2a940ba8593183e069a263c645024e46843fe80ff098e4adc628989d27dd131e28b88d72512235431784c7060a0c8c18d812500e62d42263c5290c8a1ff4a5287730a0a1d1438c8439098e2fb28a9d1472b3230ea650d1a102ea164c0d38135010230560a98c11182a507c0549812988356645609863194130568d08c11150e054c07f817b01662f3a09ac51f0ffa129c32283e10b6210f421c850500b61de41918134810305d42c981a700d63054224849d18820204acc4c4198824adc8a94081810229d291fc31b28c1020628b8b9d256e454c03a8080a2a71ff4a548be6982b01ac60a8c80a2031ff4341872f0f693206acc82c30a2e2a6260ac06b190205d42c98c15034d320609391a1154a3104bb48c50982b1ff460a8c1fa56e1ff45448a9d0636619c1ab92ce982b4adc5c980ff024e4684c3393bf30de0d5c5f394b316ad30460a9922d23421e14b2b4081b01e5b12035c08100d6163cb24815b0f1a584c2bf87df2502563cbb587b88743440c055d1010d9643fa035c0810f1a01ac0cf80ab18224b6c1d04c118156307c0ad80810f1a584c035857f141630442c692cd2c9212fc36186bd11ca454a055c08100d6067c64080ab0e8a0c842c696491829320660f869302b602043c6961300d6067c2bf92db141602ac2c69649190248fc6428c8d228e236448182a70dae1b0c35e866b11ca1eea91fd23f11a6451c9328bf90a6614c434bc1050d2d48fe91698af0f8a1f1c29f84eb293932062bf815b0f1a4b341ab86bf068d3096c339222983f02043c6806b033e320496d8c1f07431d14190810d0706587460a82b90742592260fca0b0f1a056c2bf8c25182348fc8a38c1f195632b4608873d020a53ac2cd4c1f86be0d8c60f523f91a648fc5c092b7179d48fe469986706be0d8c5c54c258b1a4b346129838995702cc9bf82c30a6614bc26c817f276e5c0a640c0810f1a01ac0cf815b0afe02ac2c692cd3072592427d8c2506423052612c6bf17fb582c1a340ab94161e3496d8bfd0e8a0c8405588d3228e166c6408c8518ea14cc297869d0586282626e88ba815702ac5048c1582b61e34b098c248157049c8d0815b0f1a584cc338357182a4fcc50c80aa982b0d5c0ad878d2c2628440554bfd97fa451c6428c75310e2fe25fec8d317fa305463e92b717ed305609391a127e62eb25fecc8d256e2ff2505c0f709a50206505923f0101282e0358081141632ac349879327e2166c16191470a6614bc26e8c15117702cc45d8480a7e31a4c3a088d3024e2f340599641183132ae3a09896982b4fdcbd88caa941702043c98c1528361b140408793182a506c50587410d26159c60c8bcb0ace4fc260ac081182a48fe3a091ef8d8a625a60ac0810f26282c3a0856723de30641c587dd0d2630541af93930b3530562b393f1182947be2b3808100d6067c50587410f2630648f794bb283547be035819f0102282c3a091ef27f615fc0ad858f0f26159c08295db0d8a60e4054923f0b354fee3c9856718325e449fd55db81021e4c035819f14161d042b38c1906ae) (ReplayFast.packedGroup 6 0x3e347d381f71ed532b60aa818e99571334a284c998f0e15cc3f187b685d71cf41754c938b02593a642c6ab0e0531ae09391a13021318e24c917e98a315942cd490791fe241c09392610b360b0c29784d908f9282625d84bf0e690e1e1c3948a81f305541b9953f26b2429c07c8112925f1d343ee47c98906120427393aa83071f243e1892f126620bc43c853903051f2629f8537233e060a242cd4d11a6523c504417f830205fc27484eb0a7a14fc24292b50f912c4e4698b12989715d40d185aa984f1e4c3ea4bf9882a0f6a15bc323056d2fae1b092c32ce92b561ac92c6959b14943f485aa91f71d043f394288fc30abc973859a8d231a7478e428d8d3a3982060c3631599020609480c10102067c0359599228e1a4447d935f0fc2282c5fc8c63021a1d14190828c91f731acbd88c848d23309cbd88c2c87db1e1c3ef86c5282103060948beb0e8223ec0358ad5021a0c84146852d2c960c8408686c52d160e44bb180c10d221e3c1f681470116003c1684ad591a6468456a88fb033e4fd45bd40c18182486a61cc10d12b71d144ad4beb91a62b5447d819f18222eb256ac06b11f6067c5c6428da2de607c145828d060123ee040859302ea069c094853b8fd61d04a4b41298a7604a447d835b058613748ba91a1111a5ed247dc53b11f604a24adc3212d3d23ee1ad88df112e5ed2094c12912b6067c5d1453b80d604a45c943ed8afe03d40b380db22ba4662094c12907da0d6c62643ed989a0fb44ad806b06ae4b2c29d91470b3656642b38c3f2f62314a29dc3ed06ae4b2c094874100d6234c46f8a3f105a1f9c29d8ad518b914ee035895b07da04a43a088d3147e0d5c6a686930fba14ec46a91850aba15642aa87e70a5a159c47d979b021a0c84b4f964b16ba1ddc38c8beb0f3d23ee1ab852d0afe05b4bcd810d11f645c256ac2af2eed04a662683ed12b6067c1ab92cb02521f868a3859b2b32159c3f08c8282530fb41ab92cb02520d940a980b30e82256c296819f00d615fc46991a11a9a28fc0bd86930fce03f426e87dd1e2615542ac855d22e22b541ff983f06425a7c17e8b5d24e61ddc1f191b30bee051c211847895ab0d5c1b2819f02da2dec47dc7410b1e14b41908301028e016426684088253256c0cf806b0252451c6168a0b2f6230ccacd8c26825301ac4ad819f13de27c405983ed0e8214b42bf88d311aa468409398670a76353451f862f230a0d5c34987e70fbe1f746188c330aaa15642ae856715aa5ec4616850f16ba04a48b883f911f604145f283211bcd04a6098812f02524e225aec63f0c6a49ca56ac7410a5a309c9df80fd020a45c45f283210602078c0f0840887db256c0cf806b07da28ec56a914716ba30746568a0b2f6232c4acd8c98983b054c3c2930705852d7662597b12b3230e256ac3ed11a62b546088bce95ab01ac1f68b92959b48b48d08c1c947728ec1b4835b18f928ee615836318a10fb64ad819f00d62b545058acd228e0fb462a8a3b18592b364ad819f11a64684c338acd2f720d6c5d64acd91a6619c6a68ad512b6067c0358acd0e8a0c845ae8b692fc630d434e8c3096d31fbc9194b5d91a601ac4ad819f30ce2b34190874506ae0434180852d03ae07840b69693028d2b564ad819f00d62b548a38b5d07db32ac1b4835b06ca32141f68c0096bb2b548a3895b033e01ac5ae8cab07da31541b18c2c96bb067c0358acd19552c4e0c0817f09ba605a56ac0b312b6067c03588d311be4684c33882d06ae35343498ad502a64fd4bdc835b02f6300407e874506420fb417e830103ae2da45898c8d055a0332589cb5d192631aa56ac8d330ce0d5c4ad852d033e01ac566810d0e8a0c8417e83ed15aa04d698287750be204d256ac06b12b6067c4699867159a0fb4190874506ae043418082fd1a9a1a4c46f882d0166164c40081d716262d7456a4d4d824e4684c134b1391a6619c0598b1296bb14b425386450eee1c4c8d9814700d2033c14d98830e092c4e46f882d16262d7464dc2a929592c4e46f882d19262d5256ad7dd184d0fb6190874506ae043418082fd0a5a5644a6897b101ee0fb439482d1028e005c0eb808a959b2c4caf68c3492b702042c98175034e5264035811112b62a74040859302ea069c56785670b36159c46a9185151a5f1c566495b81021d042c98175034e1fac4ad878728221a4c50b495b8102164c0ba81a70fd61d0451f88d301660444035857f1956451c3a083570fae1f6c3c786931936054c650817b09ba16642b38ad512b6257448d924e9943211cabc8c9d917213642414a098b360b0c2978a0899372a8c64ac5670b3528fe05991a1024e619c1ab8a3f0fb5324e03b80ca99030d8c626d8671883234c65541118b2605d408d81a70102526408d80810b2605d40d387eb0e82525c088491b8e62147c48d4c1f80fe5052582cb131609058e0b198448e931d24a064c1588ca5c2a5f8c51129e12d6e295968696a315e49cc4a9387065242544c581276528d62b38e3c9467161ca2649899a9a57ea088c1112342234c040874102ea164c0d387eb0a2e26242cc856717992626059951f2af104465a880810e8205d42c981a70fd603fc03589891512054c9fa960902f60d5c05987db0fae1e3c08885290e821fac5198a35182e493c18d863f0ef104460ba8593034e02043f58b5100d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4084918d01524ca41ab87fb239a27144e38bdf09022ee44ad8bcd0d3a0fec24188b912621f143e387850e7a2e6c9078b8892b706542938109231a02fc05c91e52482050c193969289034b7cb3d8bc3179a111c34e968d09021cf445c8b891262483c3e2878517351ef60ca85752322584469b975f1396256c4dc94d10ec21ef2bafc19527a206542938109231a61bc6f880f501e24f84c37819502124634293814900aa01a46f88e432c2202a49948357012a47944e789c31356501c157975f126161be69b8527021216443ac96ad30dd369636686d11b49256e0ca936102124634054932906ae05544e0895b133e623c071923cb11f1cf4a03892d126218bc45c988f136a5a3434e89b109064b7c1fd89acb11f126c24f89b117e226b29d5c1950212030c8c647bdab2206849b0846d0f7912369d5848ca77b1fa43a093bcaa5f05842af49e9aa5e27a2c43c64b2e5962163fc85acb1070aa406752fd853e4bf2a46c37f064a14b4a4653e9a7d2504a665c58102b6332c649577580ea0342330c66108a5047ebba811eaecb4a24bb2587381fe456e186915ab0df15d40849047016e02f48f2966eb0d7054c94a58698b72183c39a8770b0c314a4999585ba6820522b96c529088155762ff972d0686557438981c51bcd5f4e3a097d31599614e0dc81b505f12fe62ef8bf8a08f06548c64e9183a256cc3134e8d86c603fcb5b4dbb9d2236ec20a8e8c9bff411c20a8dfeb08b10547e358439dee3c4412b8ed0b0830e34965583f8bde1a1ac1cc58d0afe60e2c1ac39501861f742ac855d092e141c0c941358e8a0c842968134b04f1afc2af5179810a45e2c12cf13143102fe08580bea61f4c3c2cc409fa356197404f824eb0373d1c3658f48b02f2be41a88ae8b02712fc168418d82aa0632af1c10d2bc5603e151829f054e2d92c06c56d2da15f5e2c787cd012e5f5c2af56318b1e58c2bf6c10b12415f2e2dc97caaf8717acbe157dd836a06dc14957d988e21a32951c10725455f5e32f848708a55ef687090dd0d96437a25cd7bd2a3212e480b57bd9f1e3ed412a8f7ea2ff45fca0757afa16e3eec0f69006a2b701cc289915b2c1157de10281f91ed953567fe81ed1f611aa63549436a9830fec05994c08dcb1b944734223844657da171c31505c6535209ec02b0bba105426283dd305618aa098c13d0262142abd4c69d0efe4dcc47f9339824e48b499c97a789ce1f02bd1c31b0e8a0bf2089c03f02255e4628b92aeaeef15c4bd4576d8632067c955576b86e6065c1e157698b721854bacc7350eed45fe0ad87f30f1a324c9408727226a45fc1a3570ba4da0d2ab81d3c112495b4e1be96d2a91b1faca46490ba88a0e9a390c90b0e41491646991a102a60d6c8ba80fd22dd1aee3c394110ae64e0492287410a4a4fa435d87b32b3a1a2ab78c4a327054c763a087e926394e1e9c385d6adaf126cc2056c58332483ab4fc5250fe25902b43c78523f9595e3fd9640ac971494b20c575033216aa92cc74124b149163c387412e6a49143d94ccd81fe3332473c8e70f1e589256ac5670a2e511456a562d8722522ab0ec5c50e69584e1c892caac231fa469b560b872a4ca29b0c52726c157ee446988f11b648b49d4c4db2751576e1c29328a9370e3ca4d46118f6e1dcc3ba8611262557461be932880fb042c03e9178a3fb0c248fe5597a1e23eecac7c2592075307660e8c1111a5524ea4987dcaaf30d8cc499314aaef1a042eb48818a2a0fec44055718bde1dca1ced7d7073a5f64794526d86e2093a5b7c7410fb51476b7984d524da11d428e93dc922312f425f85530aaa5842392c5e90e491806300807316dd18063008aba87eb17cc1fa4725898a47fc4888724901b131440691fe90231c4406a881080c713dc1798062aacf3b8c79f8f0b84ae3c2aa9fd5251e660cb41998efcaa4b0cb41988efe85831854031c2c103ce018c2854d6f9ade06f2a7ac015001a021aa78d4f1006200d475e54f19d3a00cc7d754ebae02015499480c4a9ab1c4415f54bb8bd600c40de510f8bc206f2881c1ed03793d268818f490b4a443a56ac30915a952ce18494f4a95b148c2d352b18a324ac2a54c37d2a4905760ae818aa9370454061949182aa064aa47c45509860f5ca168dcea88702cc6a6976c828b0514a218140999b054c0be47bda9a256442fe80f70af614840d08141199a1812391c0f7033e559a075c0d5098a1c4407587bd0e450f7e075983b07bd23c638888f0a8f30354074546183de08047f6545da7f651469f684b4a89b38bc20a90daa8570ffc21f541b8042004c0535415803e0044053540d8bfa4f729fdc5290a4a12d29fbc035113a19cc1ed53f3889e125a9f8c6cf0da244ba9f7d587019949d60cd810924e94f864d1899f28454ece1be83c6a743423c367911ea7331c4c166411382da044a9c4c5df0b3a0f6c44e8858a6ff08cc09c8086a60f17b496dc84f03794b3e76a82511df94b1e28e9556a56b07ccae852658cca093a8cfc19f064a5bc28ccccf519ee157a8bfc15b2c5945c62c88155296945be46988df110a225c19a83a50576616a8aec745063e58728a9c127245a1f220a5c3630efe1f140a59316a20305549ea818aa0c71d0c39f85d711ca61a27d3c6b30f0e589278ec5250aea169a730c65d0cb20d2271ec52d0ee9379eb1a87349963) (ReplayFast.packedGroup 6 0x642e3d78686b21315542a7850aa5eb145497a590783ae0ae2c82d3ef0b31640e1ad8c5e8af315e493159018ae2169ac67c0ff319d63fe2b985a6b1fb471479558fb8bba10548ff57d18a4a1fa43b8566d85060f0297fc3fb07ae111cbe892ff08fd4b86b3692e0b1f3559426d9374a5c3147c97058f79bbe07d47b64fed83fe3fb2c7ac57d259963ce34e9338b1e30404bb258ef8e5e1edac76c3a925d34ba4958576580ea1464184976502494b7615783612abe4b72c71c0ff256e0c24c7158eb8186507a832c1ed20c90596c018164b1d3157c23193a4b1cf1d1418f9894b1cb1d14323831f0ef14656a5382c28fdb1fb48ca5439863250e2911d6a72445638e41b92b090ff041443f82eab1c31f9cbb0524d87ae4932c6fc361256e0c2496e58958a4a1fecc4a531598224c52aafd22d024e1a74aaf51b58a3e46d2c6ec36302fd411e337877f30ea1a7499c891c8f930424823417f8d3a1f24059817eb1b71dfc1a8835d25855a060619680b1b309ec13c8cac813b0274a1f52c3a5861f12c6bd2130b394eb608a874527594a5e28c9296b1ab0fec74658d3815211fa45bc0b307f603fc45b92b0b1a355cca8958cf8a3201d49e657dd8032007c06297dcb19b10d425a54dd8afa5372777c371078d2c4e77782071d9902ee05980bb30ce2c4a8a7c7430c621de23bdc509229e02143bd917ca7670ad49d951e78f12479ca9158cb85a20bf2c64c36f07854a0e2bc851f0e5e4a0ac63c5f129292fe60178bf8b18b006c01281192d593fce28f87789fcb3fcc1018fe4b18757dc6f754958e822dbca4a87d6a91b1d04a4658bf898212ec2ab90a6b1730e441bf8328b15b040495856fb87fe62b4a0781392df610fac56c1370ef610fac00c517139b04044e652e1ab4e1cbc2bc8ded25c15ffe15a9528a2030554880803f02e5551eabf928ba3a61ed2655c2f305ea32aa8d3d1d32ffd21de3c6954702b652dc1a34823a51652ca36ec5ef0dba1a220d8c82310bd001e0d7824910ce21dc8d380070361596632b86e30d15371e33598011b8e62daadac5250b513a5e23684289b8f3a5c6e3825b11c23cd2ad9c11d005601e2a75c40b0c554dae1f8936b0a365f9c25a84ad09e61bb424b536f8a160bd4b9e51af8c0e18a4c5688e89e0b18240fe86292b66468a780c04331713bee0d78093009a200a1efc4c50bca0354075867507bd189645086249d9f07f47674ee5806e0254b4a827b29d6607c0534e979b8e095412d98010cd662dc7888e9703d208a411582131b963ce47748ecf8c12105401785e52712167433995b49d2f19acc0081c1316d23be38082b88c4b23bc3124dc7b0023b3c6e38efb1dfa010413091af1ded371e7808ee530023b3c182936f235a4744022803b0bea3a5c6e396591e0a084408e8a60a6df6004767841130023b3c77e82611dee3c041148ee5060a4dba8ffc03323fd3c06c0088e11d9d3b96c008ecf1dca23847804ee5b0023b3cc5f98c3318a07a4113822b1e0a176c1098ee50c123bf46e38415005e013c77d84111e121e743158bb90ee623a447787f3239e20745cf9347061201e2c62d80103823b3ac5fd8bf31873bdc1308efcb18300ec8d658bfb0025604767583ba26e00cc262983ab17b015c0998086a9d709dca7558bb8eb6142a9b0c42b26c20222748c60900a23a42953c21f254d62e604b855f08ce029a451c00501d1207e451881f00f162de7678edd04b63b528ecc5f3236f010c1f991b723b13c1e783980184c66002783cf0704ae3ceac5ac11d14fd06ae37981aaa60f4c1c47558b38c123a42704c03b1c1162c639f82ceaa6f18aca9b8078b15f56cc31558ada39e1672c55c2270ee562a67af84151e9d6296c15862cb147172c3475843b1464b3ec52984304a64b3ac1dd83b01dd629e2058088b14b628c77b8ecf04ba3bf2c51d47f31356276346868b0b021e2c04b589bb136627478382531e75627613082551df9626e77b8f1b04b63c42408c4c500662042478c4c5006623c2ad0c2a92b4132ae0f08caa998f1d146635847821a611aa0bc7df282d5a9e1b19892a6c35a9c1f844e383424d821a2c4e309c20d123e4c84b126a211c45c80b30d3a1f22272c92d10861e142729174a6b722d4421935ab13314a43a2831f28dd623e26d8124b0df00dc04457f3a6ee142a43ec73d10fa20bc17583f90396187a8f9c7450a5a4c148f98774aebf0c643a68300ad270d8c608835126295a360a9835102f9582e33a845c8f8f0654084918d09021f1c07a80f127c226fc4de9422a7c3582c9f087c701e203d40ca8109231a273c4e59422aa7b111cb6853e18f8e03dc07880f5032a04248c6968d0f8e03c407a819502124634994914711a648b41ab93d107124f84a9e9309134d54f62b1850f0f7e54f4a11878513495a364dd89b9284554f69e8942327c253f44e5520f8e821f9c47387708f8f57443e3495b8ac6159c5ea47c789021f1c4ad960b17b9256e3e38195021214b40a1806924820c9c8c680a902aa582c5d68b4f0552033c41588d9228e48745eb47c7832a04248c687c70a5a050c03480a912b6553cab580cb2b0e166a4adc1952a791f1e084819524820c9c2968143199212048c69329174e2d245c28389172e4c24498882b00d202a4c4147bdafe60ea2240c4812c221ef45f18195239912063de81951a6e)) (q (ReplayFast.packedGroup 6 0x54c4db8d3709a2495425444d186a2054c1ad967089531fa43fd8a4a87970f2c4df419d8796052c195819d12ae0d162928591097a15d40aa96412d3e1fa4b2f419d879626fc1a2832b0b9a17440ce91cd0f3215d48b8447f936e0f2c4bc814b12820f644bd801b0042004c012858b2c6625a41ac8399065617342e3961113021b1c1cb841b8d3a3d221ecc7fb1a6d0f2e1e5896506b626dc1ec83f7139e3c4c07e9175234231021fbc35b18390f661e5814b1282054c1ec878306a2159c51a895f0e82166c46983f7234245244a443f7872249121ecc14b079625040a9835b079e2574ad38c1d12aa257ca4e92cb020a0e444a443cb82960f2c1a289468797052c19589b70b9a17441e5879b0f06159c3cc93e112be0d740aa91710af615fc4aa89530a1e111caba94fd1252234c4a484e7071e049c9e243cb8b22052c19585cd0ba20f2c526895d0f3258cc4f59309126649842cd856122e10f2e0a589b7079e0f2cad393e1126e257c4aa878506ba143c2b1914729fa24a446989490e761ce4916990f13321f1429489590d3e25443f7838f21fa0f5c1ec89530b6e1a0c479867722190d160848f1285f712aca6b4167879e569c0b3949d1451059e1e795a7136e008400d80b3017604a406291471cb628742538a3882970fdc4db84a90836273c1ae83510f0647f4510814b02ce054c94a89be82cf059c18683050f060d448fe8a2106ba0f2c49c897912c2145cab292af1c82234c46b88df09d61cec39c8719245a229c944889723f21f144cc83a712e61a7c4bd829b321a075c32397f882cf0d741a887832d7a0e949028979112a136c9e0414b897a12a43cd832b07ee162c4db85752cbe053420d89cf06a21e0c08d85850026006c0a584470ada411c0b3897b0ff6639c4b0808700e638ba0b3c35d09ca0d142a0414b897a12a43cd832b07ee162c4db85752cbe0534292841b139e0d441e785cd0b8e11fc0a5897512ee220426886c712f6059c17d414bad7a052c186869d1386639c44089909443004c0128021003628844b4893d8e6e577223fc56b08fe25d4b5e991b061a28b4c73899088ff11fc440c5250ff64a6223fc47f12f61a7415798da88ff15acc8d89c2883717441fb832b0b9a12a43cd879906a226dc8b885610aea15ec2bf96690836291c5208a3115aa55944f688df321e20b429493ad144e589c91d9379023a220220dc9b707ee174419585cd09521e6c3cc91710af615d42bf83510f060f3c1ae841b146e28ac8fe89e3321e14a450f83d7071e431220dc35d0ba20cac2e6879b0f3245c42bd85752cd215fc2b083510f060e641e5956515aa4abc46988d511ae237c39b84eb09ce1cec39c8127245a46144539289112e1f144cc83a5074e1a7c1828a3d127a590c4ed841b088e276423f80c7321928f608a88d3024e05541c7916f032614f4c6944a9936e0fdc19585cd0ba212a4b1f878506ba5e7c4bf879902aa45c42b085750af615fcb348a45147a28bc8a3844711a653f4494812713d6139c1c793c588fe04549e2579f89525e7c4b2534f863e0acc9a7579f879e569cb1f835d2d3e59a4c8a893511be4c24bcf82c313c6287c294990eaf3f0f3cad3969f2cd20b0c205969f2f3e278ac8ac8972c7e0d74bda590d87f64bd409284190bbe0c349c7579fad3e046c009801b071e022403a8e351c621fbc2595643a61226645c3563f89520fdc4c08a4d2c865a7c523914711be225c41697b5275b05541ab835913da0454c8781930a5202a45138c9b1336456e18f93ac93331e1434e87c48953496c8d088d32c9612a4b3482c3137d264e5238a41268a27b2254c9b707ee273c292858b2c96496c425893502a60d6c07f817502361e14aee935f0f8a58fc273869d318a264c4cc89c32d7261ccc7384a9132126661ad80ff1492639c8ad8998ac970f3cad389c6ac870f3c52095a7149958fe39b874513da0d743e14993ac8628f21fbc3f7132658fc1ad8153252a26fc4db802100361fa4062835129d158fe1fb89649443046c00980250042006c08c9915144225a456a897894430d441ad815310b64a5418489e293270fdc3a0858f0236009400d899302326314c8a851f13460d64510897f148a28f4995c153268928861ac858f07a612f43c385810abe26fc0a68965268a26ea4c9d613138d0fde3a0811b0026006c3b6899307ee58fc4f5990d0a5202240478a2500ea277e259800287ef264c3b6832b137e277c1a889b707ee15ac4c9876d0e82046c009801b011e4cacc868529011212cc00187e100ea28829b3c3cf07a615fc23c532b8fc22e1a047c741011d277e1828741072a174401282d12656268a4c9c76d323e264a047c7e7011d264eb1f89c68edb14943f4964087ef1db4b25876d32420fdcb1f8a3c87ef28dcb34874115aa55944ef88d3022a64341fb8393024e14a42ae96f9143a064c34993668edb64843a087df0fce1fa451e8a39146e59a41a88ad52aca277c46f990d112e1db49d68993061a5e7ac90d9230fd21d0428f990d079e569cc9059238e82147cc86851f079e569cb209921938e268cc8fcad5137d52d62c5857502b652d2c8ec7453229646e1a88c112d26054c48e814b0d9a61d2254c4a929b164660ad8396b22f162cb2459158b161494b5659139e0e62dac88c373032e55ec90f590f8e8a64362c881152d59) (q (ReplayFast.packedGroup 6 0x69c4c0897b0d3a241c2758db3077a0a9c6b244eb928201ac4c0869d2c921e9c275497d8b9a257c4a085c712ea1b1c00d8021018a26dc00985bf0d2202ccaf896490d12397c72b82630d4a393a348c98112f61a744838cff0f4e59244bf44838b9a257c4a085c712ea1b1c2bf815b0a2e164c4db8399034e05cc07186910906048407f8964890720f4944882b11ae032c8a38c950166120a348c3990a520f3c1e8806900e610ec21f864b2bfe266c4cb82a50d2125e634e873d0f8125d625394d6891b1a74246495f8232269a4acc5772c69250e37b8f5c92831e4c2c783d3097a056ca324939898a3b0249bc073310524a607f80b31942602a479c9c30d3a273a3a9d031203a09747c1469f832e5b4a2dbc359265515863c2835d0d3a4b0a1e5c4db0f850e0608a9490832340ec83c825521e1059eb0f95152cc9052e0a980ff2d7104660a589ab023206444a3411987020644009801b023202240b387eb07960cac2e880250ac20c8c546837f2f661a7c25982d300ea276488290c105ae42a22b0c0130036022435e869e870304640b387eb0e82171c2df84f707021de42db85608d7b01d4039898e8b6f059c3f5838106fe518a2b0ca8d0c990e0607e81910026006c08c80890b6e15840b383cb060a0c8c35e838112a2250c03b869e8d7b004c00d80890ace135c34f43818b2a542c4c7411982ce1fac4db85b70e82163c0c883cf00260f4400d85292d5a1d4c33b8087087e188408c86931386241c36c82ad13090466012801b302a1f6c1c081188cef14a449445b782ce1d040c883cb02960cac4db80130ba2009400d8a0f12ae1fac2db83812a4e2dbc2ae867705a61af429488f3010e24a6191946e91e714a44f183cf07a2171c00d843f0c9626540f380731bee38d41738e148ea714a41e7801307a252943228323317a10fa35ec3cb02ce052c507819112ae004c00d8089143e01d434fca8d13bd19de18d94748b6f1fac3a0858f2a3e25e44ab80ff02a602cc0bd8847120622e42db831b26ca287c29494db31321de452189950c424c9a2dbc95712f203fc0a989e3318a0d942db456182ce1d042c781910796052c4db92cb28260d5c3498561141e255c91a94cb13c625e4c62810102a616de29494c1143d15860b3814b136e504c34987df0f0e1d04a4c8a1724b225ba275c08112fd137e287917689af257403a8a24833b3ccca928f2482cf052c1e589cf02ce26fc2b3948100de25944d583791345059e1e589bf139e271c4db819102960f3c00980252b4e03ec0b3894f12aa143c2b186bd2a8625020b3c5170322009400983cf2b4e03ec4db87850296135c506954312ee054c1b497b901fe02ccbbd9867033a234c0b344d78a2e158c35e89ab2a8625920cdc15328cd06460cd89b70796064426b84eb28f6574426f44eb8ac2067c192832b004a174416a82d30a5a1d743a983c306ae16dc9fc84ea8b6f0b54af4812b2d5a35d46b582d91a5515860cf83250a5a37c42b0875d07860d5c2754561a8f6137e26f84eb937e31344b244df86ca0d9c4c044d7803600840cd95d1018a067c2e696610b8e064426b86c7064a0b5419584df077e0ac412781e70531137e0cd95d112ca066c1ab966103220f3cac883cb02a60b549af899289af1ff48cf419b83220f2c0a589b7079e283c0cd896f021260943c2873d06ce5644506850f1be51346296801300361d6c323864501160522037c06f2611066e50783651899064629683cb02960cac4db84bd07a2008400d8191141e275c08696312c66643cc1295f312de03143c295f109ae02045034191879606441bb819a89530214325965a83370d5c4db8013004a008400d84d113c506460c88325079626dc00980250042006c25489e303361ff447d964d0ac227b44ec896906d202ea0cdc9b70796064425489e3064a004c2e680250042171c00d8b870b6e25a493a819b021227b436391790d3a12cc7ac44a9864a04346634191864a0cac2e8802503221ff4254856109d6171c00d898703ce137a2b0c19b2765137e4db8013004a008400d80c512d2137c1b48a8d13d9137e0598e7d1cde619c0fc81f32edd12a60c887fd064a0f2c4db8013004a008400d835706ee278c2548509021248cc4b480bb13b112a60c883770796278c1ab89b700260094010801b1e2627b43c284df0116535c25389db0952135e2b284470b0a054c059935b2ef6135c2a044df864a14b400980250042006c0a4819b12d202ec4ec86452cb5064629683cb065626dc25e83d10322290c4f19631321e1584523897906ae05fa0c8c3250a5a0cac4db8013004a008400d84df0ac22e1c4c382ad0b6e25a493a819b02124fe40c889ed00d202a434e91532edd16de626848506d21a4c4f687eb16dd158619285d1004a13ae08687453195137e1ab89b700260094010801b06ee134662684a986fa25a2241c3cf00260094010801b12ee569c4be447f84f21f5a1e5c14b1c8626aa18bc0ff09bd06764258935108e22e434e8369062e120a0a5c14b128e067425483cb0b1658cc43a89ea833b12a41e5819d08fe052c268961110ea4d7c52644d185aa14942c598c50e824d7c4af44a98796067423f814b136e12a41a8815306b65de44a988812ce22562254c3cb033a11fc4db84a906a2054c1ad858b2c6634dc3fd9671170d12a61e5819d08fe) (ReplayFast.packedGroup 6 0x113e22786a8932717a48ff40a181425dfa48dc5771235264698c8118931f591408c498b8a322d424bfc2a72ee525f628b94f892f71594b1e43eb8aee0faa4bac5172a1925a628b92ec92bf15bcb8d495d86c657b24a9c7430c2a56b24a8c5b90b8a1d0c31b8ff30e6924a625387fd2455241e0cf8319077d23ce157817d074e137491b480d82a6159c1a897f08f970abcbdf83a90a6650cc44a41e383c60c023a4c7950e911ef608e80788db33ae484d461b8c361b647ca81f71f991b660f881eb210d186e8068fe904063dba2cbc5e9101914be2cb852f196207cc0fd8f968b2f165c7f281ff040e3faa2cbcf6b1ed208347b8452f83d607c483244ed9c3e07bc7d544eb89fa157a254c5e71add106e0e7830e868b1b14c1a42fb872a1b1406189e9306a1f2ca49428d920e5e920c7c19f077d046608c818f12c9046608c89ab1c860a3208cc28d023226dc1a282fb0836280425498e113f512a63f4858b2c6625343a280b3055e28fc41280cf00e601d44c5989913e5106e17d84a9139d0bee146858b068a04644db841b09d6269c17d964914910bee2c5963305f62204c8b895d145e635451244eb88360a341a2858b2c6604644db84eb129a27ec44082fb13ea63544f944eb8efe0d8c3df828d068a647407e818f136e008400d80c50166060442589350f8a0e0c74587fb11e5106ec6e89b6868b0a3408c89b700260094010801b068a274c20d89e5095263744f644a9a63a0a3220dc41b295e27b220dc88113b60bec4ec87fb07f63a3469b8948868b0e64146818f023226dc082835f068a12a41cb841b11020bec4fa979513e5106e08c8a01136e17342e389fb0d8e106a254c5250b161d043f48d3731890d16146931d051a162c4db8345095213ac43a89c689d7645c4ae830909a222dc52482fb144912a6b248a4c868b273cb3a893310f20d7c08289b701660602146c28d137d063e14689bf0332063c1a289cf0fd20e54be94345868a1efc8e68525321e26dc2e685c70c3612a436486c709d627ac268895c89d70abc009801b2f5213ac96f80890d3a0abc1e78f511baa13b44a4895106c21054aaf92f889db01d426889d889d7254c4ed84d186124b72254c5752322270a0c7c18f1c861234292990f023226dc4f889d7142206648e68a15296a1df43c98a1912f21a749488930891b1494b2b418f851a283c0cb828d023227e47088a47136e063c34e84a8831f0dcc0b0818f01523844523848d09530b6c521448d87a612f48a988ff0f4e5aac522959514550a36146941a890b159c64a88d5115654f2241c529087d0b6e3fe96d2851b257c241828d00d613ac4b2428d89d626dc4af8013004a008400d828d01660b6c4b484a912e613b428a848d12f653644bf85670b32234c916932113021214b3a84d112dd123628a82c311a6049c916848d12822602246c73d091912a64db828d016613ac0128013003600844af82db12d217342e38975095225ec4b081e7055a25044c086c70d3a241c77986d903f64b74798832512dd13b64db828d016613ac4af859312e612cc2769321130113b628a80250026006c01082db12d21cf424284d112de0d8449492af245225fa268c2b50ffa3bba242c305064a0c9c4b7896106c20aa43de42db8a5a004c2df87452c660c84086915722ba0e0caf18ced19ee10d44b08cf9038e081c672428d8036008427580c5136e257c66a9633051a250416d89ed19aa58cc6268e63090a0d8c34e89d70ffa2e1a16dc28d0036008427580c519aa58cc4db8e5b0b26171c16d84b30952079c7288c4d06d60d7c16e8a19064a395216dce630ffa31341b5835f14310a3600d802109d6031466a9633079e396429680130ba200944b4852f1e265ab414684ed12ea13444b98e5d082a36d404583271caa0b6c1678e528a5f006c01084eb018a3354b198025002625a44af80fd128213b600d8021018a334c4db858513021cf4146897512e60fec28a84ed118e22e446993910a5e165a146c981136e17342e3897b0d8e0a32494c9750fde25cc4bf86918a2a5512275d14b12bd120e4a3895f079e009428b848309d615fc4a091710efa1a4428f926312b2643c90b80e332220b0c4698929245a289c4ec9225140524a646b9289252e04044d146918906257c28b89af0d220de408a92d101520b0c8ae88df105a6074151829f13191a464db83fb12be120c2c29599128215fc28b80250d22268c46b928911a604049588929061212dc506492982020c24463873d14311a460b08197214d13ae4af84830a5225d4c8784eb07a612f4aca8517136e164c2e685c70b7e15fc4a09171032e1b1c3be88010586234c91686890d7a1a4489790f10d3a29341aa8a188d7b2e1c525922514211a4634889790ce22932348c67113d513ae241852912ea0f4c25e895f2b2a0f3c00985cd0b7e15fc4a091710d1213ac93186a50d22644c1b9921f04da552a275c95f310213aa348c5bf0b9a1a242c988011e7e3d946e38261067a0d04abd8f2089d715fc9ac44838036008406289b712be164c00985cd0b8e2504241808909d61af436384b328821a4235ec51712fa02cc49495f11b6a1a4cb2480750d7a289451385672ada5e2c4ec497d92e601d46e88dd70ffa1c044b782a31b9113ae4af806b12c9120e4af8941136e164c2e685c712ea1b1c241897d00d6)))) (q (q (ReplayFast.packedGroup 6 0x6e48f54f6b8b220b3c16586bf0e2a54ba792ce2f1f7608248754f2391ca1ed278fc517261d3c26183899e9dc33c2477082511e3d1d4e3a98f2504ae3c8a792cf251f613da6a7d95130f693d4619183c89e931e341a54f2d9e923cb4af48f5120d207ac7fb4f5183da3fb27a4cfab1f3a082c0f98deb2bd23de2798cf2d1f563e741058dea9e5b3cb470f81ff1c193cb6102945e9e4b1d4c1298f949e4740c4128906e9e275b94789974d20f13c4ea8082531f393be61e883d3091e046225cc4b91df23c4c12982611f0d3c4e7cc825b1ef53be625c951904c64082779c22f23853bbe04c8ee7a38e49943dc4d2f9a5e1c0a75cc09924d928c62b48a309cfb00d4737c5ed1add398e7318fa12052094482f4e639cc6405412e8f7c9cc7095c1298f8c8d571adc08c86aa8b0b1614b484e5d8ab256949894e598a5a453c47290631c79395601d94fa9ca714b494e810d199246ccbd14e51813236620afd42302bd38ee34d8b4e9c2b00ec10b91ac9be763449314df18e8a4b8c1804dd5810a192c1214db5a4ca157a6d9c20b1f5136a631888e4990b1c9c3968647190935d697197a28e0f1adc3834d6b82b648326b2c15b06911d2e360874b312d2c4e6b28b131dcd35966b28f2d03da3b6a6b2c1f103f63b4a572c07515c93526a53913e9a8f4fbc89f4d45aafa34dc07d4451817211426a1c8ff0dad35061a19215069133b602297250b7a071a0cec19d2a7e33b41978ef88faf1d043eb4a6d94d20f5c5364d3d8ab21f4424b4d3b8aee147c9314d398f0e1f7c3dc4d35a27a03fc9be4d338f260d32698c3a7111a2254916926131f134b60a9835b11b60e92695c58122c5347eb32927b0a3534162dc96028e2f1c9c38b4cff8a3e142a67cce211bf60ccc7074cedaa7e3c8a1e3d0cf214a0ccc81d437b8a3e0f1c398877086330dec18c981499cf054cbe64ce59b861e7a663c31b198e4a724e1c4f7198e4b8a1e3c5f30be2498a18cc319138609d41e34cdd8a0a1f6a66bd1fb2f362ba266ac5db0ca24f8c3134cd38e821494a238cc78be21de265fc7310a3532c6ac490a099430d6c1af8bf2988317ecaaa4c1d8982604a5a8d65d02312b8eb29937495a70e24a1249118e0a2002439c42b271920666708da9098a365a3dec1f72b7517ae441885c8bbb195c2fb87af0d110fbe25d84f909de60141f7803d08810afe30385dd041a477a0e9c4fd09de051c0b68148800b074c6968d35000a3414a3f82611a85074e0028d05057e474c2f58cbf000a341415f951519ba00ac0f48213044e08ac68f8d331a82013c30488731a7610543de8819239e074c16a82d9039234c2439c00511c2341215fc0051a0a13ec2778d47057e21cc113822b0eed21ce00297e11a090afe0028d05057e46c469942bf8bd632fc66e802b000a341425d84fd09de0c1408e8147057e07a4109822b1a3e350402786090bba04f469d9181081654da15fc5eb197e04740028d05036615542a984bb09f213ec0e28d3b098a29b40fc82111a3e35042fa82730c2a09d4b5482bf1a8a125c56b8ad30d3a2b2a41ac5ff0eed17ae00295811a0916be37a8686865b102c04642bf8de61b9c48841cb90b2213c8874005800a34cc2d782bf0436347c11a8d41039632fc41a85eb005a0cb4c6b81bc857f352443985af057e0ae20e5c32d1a9221cc41a85eb0b5e00146998233006e0ae477286eb19ae351457181cb1ade347a196c32d1a8207c41048d1f197e00dc571c0051a6601642d7937f19cd292e96d88ea93d310544f448738b5e00144398d329477635c8874873876e339a41acd47000a34cc3b08d48865b3524002876b1a65001600285ae857f1c0469e4005800a292c67340059a6a001468f82711a720e6c2ab8555069213f4139819319ae13e42a98275092e351427d96a9097e130415f82d303ae0cb45718b191646081c34e8d411a921bf458f432d816628ea15fcd3907360c1427d84fd1a620bf419682d717c9001625d80050bda179c69d91dd1a85001600282bf04ee16be2d78d34857f34d415f85af84ba34b215fc1ed057e16bc69d803519ae35bc6a28279000916be42a88cf03da34f402184bb1d2e11b46a083f10c1253aa15fc5af057d001600285af8bd617846a38d410eba3522002c00510b2213c15fd103039700c466e816d19cd001669c82dd03da12ec0028873109a072c9a381d31a8216bc8818035005a34ecacf8cbe839707b425d8001009e440c8878cbf0bda3504acf8d3a800b34e416e81ed106a34e416e81ed0b66072c69882bf000a07320e5c4fb060a13f40e583010d7d292e1de8d489493292468b825b1a09292613182571a85291666f811d1989290e27796f6948307bc51ec60b2b8e5fa43514a398e0212d251bc4bb2dbd28c628892c0945f03044694a2d8a5602148e047d38a0a1f4c2474a2b8b4a12d215ec859237e0af219dc33d067528a6400875d0f75288618f82cc942f15d4a724a0da8aa504a500c0751c7527ee20a8e3e87bb10541ee49f58de61a324f6c6ed2a6927ae1b195fa8e4b00cc39240638a12018a4f4c02f271127962f693f693bf1464c1849db8ada54f24ebc7ef25c120462f48810924f146449349d38fee5ffa4e3c07b306d270e086975e856f1ff415b44df8aca137a4dbc2052f85266e3a097d08dbb195c36e40bf832a02fa354c7e92fa5) (q (ReplayFast.packedGroup 6 0x364c867839718e654342a08a5d165201d48718e2f0b4224aa2a0cd8d1b2215045508ca915ba32f462f885b2c120c1442185250e8a1dd48c287192f092a866c78d9318de2a8461e80751c5e1494495c745125661ba637d07902a61e14272888704aa0cda2a0cc6f156232346188c67191615b428c95dd2c12054c608878500ea139c42188a50832115c2a0550d95b6433c1cb90793132603aa7cc44729f131ce36690f5050a095481d4adb95b62cb634690f095b754645968b0f219e09ac81d8adb04b20ae47dd816d272a089c7628e2f023a42da587cb0f2a4a640c6464b2d853631c4339867116592cde59b866f2a3e2f8a59bd50d18e60d6c6244b0f963e2cdc1ae8b0eaa4b0d8c1b48c30965b2f1462390fd16595466a8c82b8aa3f0da41b18c3290cf57ac4335519b1320e5c8678b0518e154361b183691851542e6518cb983463cfa651c68d194532960a99756994743c46518cb90ce63292a80c1a71e7d53f62ed98b2a72f16f42e5868896cb19943cc499996ca490c5c345858f0a16144968998916b01d428c88a725124e5a23ec5870a8222d449697a708f953e62c48541108622d4c0854eba2c61eec93284b8a9b7371c79d54d9889646ac9369178a7cb00dc9f24ca38ce219d465154d786d20ddc7a554cbaf9e4de28f9c1f51ef10116c6091ad008a05024a9c95323e51d3e2de98a283c71d3c0f14adba9962b6c33a8ac4a99719c43398ac698e3532c338867318e1532e645867518dd531ebc98ba0a98301cc59e5149a9820ebe8a483af2dc1530679490b7076a42aa34bc36b0d2d2d7e03a807316bd45268a490cea96b0ee41db8f3ea72f4e5c94b45358a321cf434e83fb0a6952beb038e2e95a7058456943df80660f7aa53c69d22a5524e1b0952ca91f19ac133547b8bda06f23fac7f50fc62f82a22d445108d442688490ff0b4a3d12a3ac5a5000529c603a807714e151be03a807714c520361ad880c90ff0dac43f4f2d9e5a3cca2cbc0330b2d03e68a880f881d700cc07546698f2e19a204ec58f01391c863a28720998f1d1466343dd8bbe0f72995c545317d018e27e80629d2f0f44995434d8f260d3238bc73f0e2d177636f85dc938714244e14cd38fd2334a356c0431d2d113e250844e8d4f1ab435386b30232175a43ec58710f9519629596faa4d716349355101832e4402a2fc5c52ed11aee3f186baa60f102ca4741838b0e060a951c031260d46be0fe91ae8bd3140c95140f9832e03e2075c5e901d5479e8f387b499971e5c66544e586d21392a2ac35b30e5513e9008440a88b22e49c8544180e6000aa19c8e102cd0d163a683448e0f1c1c13b941ea7f3038cbf35391888e4e42995c5bf0ba24caa9fbc2af21f942961e883d321494fce1ad817ca7df0aa487e4cfd863e33f29d6c3090f970d7c3e54307a75a0c1a9f1c397160a433a9ecd24f312d49163f3924490af0d8442b53d7912e5eea0d8c051016a06c40ea4c09811a38ba5bac07300ea2dd4c738c08a78b01cc1868124a4731accb12491ba47231422bbc4bb123615dc9c3d187270d4e262539388a7830c34a9953b789765f3c8e453b3892204629d6c309061a2d4a9c6c6310e114e2632297aca6ff06d40db828ea6fb09648785379a38a1a2297fc51125fd4d961eb90daa6b71a4cabc531585064322949c321021a4a4a87ec36326291dee282864721fa1dea931d26317094ce61b0835d17dd4cae35583d3298e0462993c55703254c6632285292c414c3e18f9456a5f31c64c4646198c32462a973d3f3095d4b861ae97f49fdb0c247f652dd8e8a611a6a1c69d2abe350a8b4d1692f054b6e1548b4aa5a7579441452c1836a06cc11c41358e8a0434190813505f94abe867839f216d4a662fc843c8107020c11e52958e9a0e4cb17434d871a05841a642d985b22cea948c46308de157a93dc1012a150c1e1838a90a37b46f4ab24307860e29ba3d9d59d0ae61cb43d9524f8d8a04649275275a4e65042931c307169149661af810502f91e463c89404a48b163c9828c392c660e44c638b30a46f5f1c96a97f4874704041848361074548ae1b098f0a42b1c142d28702a40b042c0a451ff888a5cea8fdd44f276e5ee265ac6750ce632d28f5c8471056032a8efc741237f5674b1151b3ab5212c28cfc31b0fe663228bcc5590ab60d1a2a3c5470ab21eda72ec49d29ba37b472e517791fe60828b8d0b304be3e828b7cf2d20f20ec48674f2d876a3cb271ecc1111a60b0c26e84db25a5178e1ae83510bc52cc619087451c79166e598859a9ca71fcc1bb8e52a2930eec7994f2d877a41aa64ec73d06c2557ca96869d11a624c464e82c28a5f3cb4297467b8cf655da87ec4a7010a621a41ac5f51069429624b8118a0d3129cba850658e821f72831c4970a0e4e7a823d07907763c427f6c3610a2e0e947f691fca043145c912893324c20b0a806c37d02253fce39695d69fdb14c4a224feb833e3cfa04ec38d0f260584283850509f202749cf4b31855e2cc27f2c2af25cd1ce60ca8f3e8e43043419096a48bc71dfc2b385171c82559495788d311aa1ce439d922d230a1f14c3a85e30ca21c8242bd2250612215a7c6c573310929b65368a669ef7028419d4813aae64f5a29ad3d90a6a204a424c69d0efe15b43378447267222a448e884893330da44cc40f981f20dccbea4f71836e) (ReplayFast.packedGroup 6 0x1aec5ab473b811a38bc39d8a7100ee51bc53591fb14d11cee5608a9927de299a35dd5dd09ce3a3218bc57523ee34dcc73808d062e38bc34ccaa700ee2992309c57523ee34dcc7383af811a38bc0edc1db14ae01dc527433783aa5d7417f41db80e62b920eac1d527c61ecc30941d585fe15d48fb8d371e7e1b243df87ed0d6a046487a852516de504c1ab833703b60754bee88e7241e506490a8719060a19ac1d2888d111e46848c287a12f8a45d4c2a818083b70cdc35a8b6f06ae51cca09874121ea1fb408c87bf0d920ebc07f831703d2191c15990eb13365f7490a860719aa1c642fb927303b6187c34c83f918525adc6154699ac12210c8c287a117550ebe5538aa915165e5c55543378d6a2dbc1ab85250fda0cdc1d78a5315fa2c2408083090e750ebe08c86b5075e1aec473869928322c04592830502021cee97483a48d77259c4b897dd053663c234cd41311ce483ca0c8719060a0e944478891230a4a24bc28b2b315a2c0a1d7d41314b224fc52f856d11ce483ca0c8719060a5e0219bc6b528261d0429287ed0232295457f8b17160e25b458a8b21062e04042b6920f312a1c641829553102e4ac218bc08d16be38ba17fd50115ea0cdc18b973f0e8a2cc4982810d0642433c32283af05fe1876151907885ff09ac13886f320760bfc87891a90a8309647dd43af8e3231b46178c890a823044643891d0ada187219bcba72a021d043df86c90d6a52c487a81d520f223ec1548b4883ab0d5c14d827704d609c41d38e892076401c44680510126195430591a10d4223e447b880b10ca07549fa8248862f4f8c3d98b1c83c30c5c0578337056a3cfc0cf923f20f2390cb889149075e078432394570e321a645cb8bdd18224d7c41b88bd181a30145488a310a3201d407f8c1b024215ec28f881327f11a669198737172e2f749af95dd152107860f092330c8a1cdc875820d16b229bcaee8b768d2b080c7dd442599660f5c64f43379c862bd218bca8d015d091e0fb81eb03ea43aca578fba83c30234717820b14de06c603a8b7082ff01dc55e40af862e07842129501036205fc3d180af15062e6407f82a30f2102be2b993e305aa0abc83c824701fe1e4419b90cf074e05f413b888f0a6614f40a8827904d609c474488ab2eb643d481d9007015e312434a869910ce092219bc2af01fe1e44bf14247855e091c54d8aa506c663741d38a9d111e224cbc188ab1056240c35d8a98848f0abc0a9835b21fa59c41d38ac915a2223c4499783115620ac48186bb158105fe5d48b8d03623c74123817f0f661d148e685250ae6363c6c98153175a0da4aee93df0f0a433c39d88431096221c49a83370f8a0914349885b20f20ab463990f1167e626418f81d715b61dd414987ad091222ee0b4855e90b71ecc16a827704e23a2480380af057207540f4831f10ba522485b47b3872e574c867417f8ae62ad45548a9706d230440bf8825115223fc5559783154e0a9c35dc6732e525b0422e4247a7461d042928d93318a26a435d41b195d61e8c57b82af15f62ba483c93e305aa0d743c292c3219e1a6434e826b04ee09c481d8e89200e091c0d847a38a4a15cc3c38741282634e43d993e68f23054c9f9461396460e5c57f9517219d15066328c6d0e5e51249b28c7e884b32e42a081e10c26109465d8c57166619de9af8b868c270ddc86796e915e9109679f8af52e2245bc5ee8b9726be2a44aee82ad0e6e438c5a986770969078669b87911fd60c5c6c78d930b0214b43d1973f219e0e5c0868c392c661d1459893050642142c393872d0c26239498987b9238a05648cd984d05fe19340f0842523ca45f23d1cb1d161a2cd41ae90cf072e04343a28d8f21c612d4c2c84b08f2334dc18b85810a5a504c3a087870f721edcace8727137a493a2a0d499062f0c5c69b8ca2862f0c5c2a08f3f0346438c3a0949709610c5e2a08f3f2a020c5c3c88af72a022bbc5508af88f2315d43c887a306b62e623d1cb99219e2a0c42d83090f451e463c88aa111760d5c1ad8ca113fa27fc3a696f92c5a0abc3628305189e0eac51f888c9177433c45d8aa3055e03fcbdd888d30ce313cbc18c3f07225d945f948bb82a60abc0be83912f891e463c88ac5188a216c1ad8309219e1e8e1c88b868f231e8c3c88ac7188e0abc66647a386ae0d6c1af8be9055e5be483c86c504f653a46214791a19e1e4454d82af01fe41e413b8e890166310cbc18391186e5d945f4479182a61e44157925907222a3a3c8c0ff055e5a3218bd5010aea0c5c0b48b1f125643c46c78d93238a4724c1f85f713350c5ea808ba10f222ac46188c8b01fe054c3c1856d1e3a149418b8c79093e319c28c80750f4658241ab86c516dd1e8e4218845230a4a243d181250e320c1497747918f220d5c45d8ab318662dbc07f81530d261b1499a8c7a91770d5c33790f10a4a22ea56dc4af21c522ee3a0959d2a391e462ba88bb1542284c6348ab3186628543a08f1d0a4a01d407f9609095e38bc422808d25124ac4362830528221de43c78790954319bc87887410a4a46fa45dd0cf0a465e0c08c8aa114262acc6198c7b0e8203fc0a9844701664ee445d8e8916ba09dc87586cf20f12a8633791df21e11506a858ca31e7e15045964a5d8ada61d22a0cadb20f215045878b37055e24ae58b866f1641150656d90791b1e))) (q (ReplayFast.packedGroup 6 0x5bb402190db081609bc87a86ff096211ec328826d04d23a248038a412b8e279442c460184d2401a19bd0f10bce164c87196ed096a00fc0218ec521b64a8c19b45b5909e5ff22a0c0432dd912267dd8e2f1b1e364c0f48f2503de081437f9007216e12c425a86150ede018c1fe98ba884b1b2cae443378d921bfc37690eb21ea1054ae443178bf63822183c6e12a69091e3468a8904de5a24b8941c98eb6541a0c3c5f927b904d6345865d1e2502b6176832881070b749a34009810615d400480ad030e47dc09a9079039255fc789815b0aea34dc0468e2f048e59dc01f804302e6257c86d81a314da0a8c5af42478402082c1078fbb216e3bcc87541c9a1e241e41838190826b04d437c8f1c826b34dc2ba91f7011a38bc19590f1192604d40e4900704e609c413a82691d1243d481d804d012619440d7824910d615040e2955d21b6059c87b83cd005e180440784c501a6010407d8ec4839307bc0fe8fbb2c7643aa09ace2f026a40ec12c8fbb23860714875944d16e619d45b5413584d209b413790071d1243d4ae38859109e438c37f90eb1d9e436c0e28134830f32e415c980f20f102b604185750012056c6c78d93015a0acc0c381911e2647140e480410bf659e43474187856641e418390f11b26363c2ba8247049a06dc8fb8d3702b64e54a0d81870d1e1e34940855f068e1c4c05093010c66530a0c3c2b30c7a3104b63827f030d0c1e12f8fbb008259da0e4c57502b6363c6c991c50706091c78985fb0d1e4a040e48f48848f0a0c1428f7b0946537a0bfc25f20f102b60418009015a068c1589528815b02b46c78d9315121a3463890f0815b18740f48575065602b40bf8adb3132364c6c7815b048e2b6c8678a890d1a43c40f4864b21d60c1c87a826f23160d0c2e294b6860f1b2c3038b8706c23352123c793232d05febea8d8f1b262a2434690f128ee056c0bf81d7048e45746f8895105cb270c90c424783ae401c11a8227046643ac7dd8e2f1d9e096486d96cb207505fe6c78d9315121a3487881e90aea149478e817f043608d41138233200e43ac7dd8e2f0bb6013cc5986cb21ea0766137958e82ff5f548678d8f1b262a2434690f128ee056c85b817f1d121224139827b24d6401c87a87950f2e0b74a028b870d9643aa0bfd7d502b602a40bf926b0f2a1e5ca0287790a0a125c13794b7068505fe23d81e90ab2121c1a490f504d219448038a3d2b8e1b2c42c90eb109e08dc1158e2f026b5ff47dd40ad84ee09e4138826b1d1243d4803903b0caa571c049890c810702b409a800902b60764aed8385022a4b441bc97d52b5602f405b8e970106091c0bf861d2faa363c6c9826d20761d1432285290ee25e248e992191f7617dc9be4247856618720f9c8e121b50766056813500121a7c5d38389219e4a145c2836117b9075613f8f12826b002409a80ac83632a041848b84826b056c6c981b12a0204d41c197d5064214b49829633229e18ec90c413583aa06c4a809285026a0764193942728521decb42973721b607cc1238c0d2f1a3012123d48311822efca13832728521dec38c8bd114622ed20f9c425194d076609a907903620754a80852d250a076412390b7229e07cc9318b6283e707cc10590072bce38ba123c305048e2d8c5a981050e7a21a2123c2a9048e21fc5fd41d9ae8a32220eac1b1026a41e41518b1c83634a1409a907906e2528cbff90cf15ea61b40cf832302fe191487581b11d1207641b58a9103aa2d4a0eccad916ee075603982031c5e3eec01d9700836302cc87184a1195e0dac6094187a0f23a240638e2f006e0884b3b828e826b056c6c78d93250a0ad4a808af5030e433cbea80af021a1c843a283210a5a4c14b198134830f1b24195827704f209ac1388e8921ea40ec80380930caa182c124886d111602cc351413586924bcc31d9186815b02b400440b1ad0a04d2057d74719120dac5fd40ad9b1e364c5448ca2801302bc0ea80af030e0cdc004838f219e4ca434f949b022a05540c980b7017a020c5ee835d172d020e87184ad015a41e405881d70c92029c020808281632abc5b180731c5e10d404390eb00761a52056c2b30e75002619b80af030e0c1c39c8317219e184c7448739036241e436482a9018e438c71780370f46002404484ad03b211ec35b900721ea0a4c51e91c70ca243c2004c1b120f23cfc0b68ec502de031c71780370e720c5c87182a90d92363c6c9840b22d610ac21a90db0b6a43ac1e6803315020b94004877d274900268fe89e11836304c31680e5016202b400442e5984632cc08083090a260b923d1cb7716a62d64b438a6e8e733cfc0cb8ba6860f1ce405741b1856a0acc0d88277219e4ca418b873a83630acc15a87c90e760c1c986417f82fe0234717807303611cee5b18aaf00e638bc35dd4f5257d184e0c48f3e866f02bc047818685cb20ec092417f811a29bc0bf8e2e83c351348754187815e061c0eac1991e7d061e0f080af17b2438c17f81d51b1e12d406187c929362e9c9fd8f3f15020c5c867818726660cdc62d8bef055e0c245f591fd216e31643be875505c90cde39b8bdd0f0a1f0c9eb8934862f4ce462d835918450bfe0aa82fa83c312c487141d5832e3cfa057c0af03c20bfc2ba8d3723ee075416a83370c260c5c78e98e709460234717873b00ea01cc5ba8b6b16da) (q (ReplayFast.packedGroup 6 0x3c5420a8f18957b161c39e93bb2ce92ad6a8d92d52f6d17ae2f5830e956359447894aa98e224e3a17ac5b915510bce17982f4955f11c425a4aa98b861a3a1eec02f07b92a9e2c081570abd2a968178eab098a40e206ec0dd059502be0578b1c95434374712841521a11ca604687330a52016c21c415d8a3e1ca43b8410f821e057254bc15532312a461e883d327652a2e2c0964694e3026495f4a6f812a4ec23e9c48f0fa6100ca434a6d89fa051a535c72723cd299e2fb957090d7028c8f2941c87e721ac1f98fe6841b0834838905f0422380a09cc1392971080e1018f8f1c0608248384a65816639e252cc1cb20dd2916284982c94833a1412a8e74942301d46e5420f841e3c42183c415060d27fe20584b49243015c490486b87e621ac7c747cfa686142a23fc74108fe504232fd41304f24b2a30bc65f0c2e1f3c36349ed88ce480a383c70726d21414a5849e58966486c25a49e18bea475a4e1c57f259926665228d6c92cf40a485982591f4125464a898c31fe125464a881ef2bee3e824a8cddf03da385a49fc3b1322524367db8259206d230646090e491f343747d882091c4923de6ef8e2904b237ea445c88b21bd23ae8168fad04b243223e8c7d1200123067d98259206522f673382591ce922ee25d8cfe895b100c256488ba06209647d847d19eda09647f047a38aea2b3402087a30fa2522c77995131335221e65a8bbc90db1054392486b83de380a434c13b025e142a433c5c50c2e61a242dc64b09652156ab080b330c920ee2c897f2902f4ddc8c64815a60a069a409d37703251f560b797530389072e0e58e24841f083c72b47b3aafa05b44af4243a7ca090a3d1c04102d263a23bdc31f27911cee01d96048e731d14194405d818a01748ed46a389f615543ea469f8546284234ac4fb038918f68028ffb098a3a92316c4f3092d017602e80c48c5306240d3461d9b1635ec2628cde841f031c6e5420d841a389c10590b0841b083c1068e168c17097c872448980b200dc31642038406377c1078fb28407080c1008e2687e763dc10081eb1bdd0f1e76a825f1e75091e303860b1ffd076620583f28397031c74041c582de22ea0bfc1b7230e499209fc11d28f1002687181cb02fe04fc00490f1048e43ac0ec8fbb008218740ec8fbb04de40ec3298455091238bc13a90070c1208a40e290db2e7243dc13a900704de40ec77282791d12024c8d1885910ca2274124913706560f1c6768ec4891309d480390e308aa11b44f490da848f05fc09f90f12c7607647dd417f848e05fa141c78d1ad505fe87a813f001243c40bf828320760964b6e4283ab0243c47dd85e704da09a4744900700a20a0c87586cb03e262ca141cfbb04d2401c1368e8909125ebc14190e28913179c0fb862921b507de01a8d6e82ff43d4878813f001211540fb80412c7643ac2ed86290c3a05fa0fbce2f1f7607dc24490068c5311b48714489a1ea07bc8788259207600b42f384891ade3a22244c26d027d07de8788fbb04b207dc81d417f9c5e05fc86d4283846e10d4aff8325011907de134813f827e438a000c6090c5223a447591cf113a074400083da83e760acae5413f8396438c24481f3027e002487890eb0bb641e4368846f050606441408287200e3a240fb8e90850743c487585db20f21b4401d87031c2a0644141822d23590a0e83c900721d607dc01d81b305063a447444283a16e026483c8d8f1b260154141966d219e4abc50882dd22f6009c5c3899931d20b14932448983e6581c09f433780aa022a183d8a517f104fe09f8247a1c6072e2388008827f43c409f90790322438c717800908aa11b486d81cb21ea0a0480389e923d243aa0e5d0db0bca38bc004845523d243ac107817fa89a2fe4c158424827f00240f9847121c504d62db8b86801300240bf8135048e04fc18b8fba827f438c1238135006e029c04a8e8901365bb481d85931b1e364c37c863d027e0c1c34684b121d637b4ad490db04ea00d480386090396468a123d47f026a00dcb768f12826b363c6c98135048e01042fd90e3060f1be4c4e80a6848f438c7178fbb026a0a6c33585931b1e364c37c8489096a12c4346840b07fa091c2c0903b066e43ac2f083070d2627b4b2c8e891bda436c21f850d04ea401c78289e90dae560caba43079c5e1a342c0833721d60c1c2fb8ded21ee1edc86d85592b520254053803f1d8a1806a5d945931f50c1e34685811b1e364c183868a866f363c6c981ab060f47140b48f3e826b51fc8718e2f20f23eec100802d0b2604d487585e1066e102c0de85e10402215446780c72b963a2418390f4866f3eec2f08e2f20f2080425a86e121ea061ca2695cb11d2473c0638f130c023a2209ac5ef0de204d20bfc17f066e560401b96ed2b2d04fe0f480371b1e364c31e90eb040e07c485b9007317a59cc02c813f01165cf421182f585ea142a31ec6ff31990cde19b817e8c5b62f4045842308664dba19bc037066d184e01b95f883e743c483c825f1f7505fe0bf81f30c2518760f491ac83e738bc878963b21d620548038ecf03e5184e0bf8041066f5bb40c8417fa1e200247dd833702fd1806bed827f200d0cde7dd8e2f21e2096481d833703de180219bd0f11f76096481d826f21ea179c7178593066e102c87196ed007e010c76290db0c2643ac95184248c27) (ReplayFast.packedGroup 6 0x4642c696330ba20094167941b1e3616dc08c852d12c215fc796858d00260f4c2e684bd0b7e03ac0ad894115161a9434487cb02e61d9c137827906851d9e08c858d07a612f425c82810ecd1f2ea0d8f1b023203ac2db857f128214b44b090a507a612f408c858d1516056c79681730f9609b413b83428f9717342df868900261a9408c858d07a612f425c827f0ecf0cec3b383bf1e491d9e08c858d2c660c141938325026e1f2c4008ca882670ae425c40eb81d6004c00d80251ca216dc2e685bf0d12004c352991281d70464296941b12c23cb400985d10baa16fc35280eb02661d9c92794128ecf16fca0d80130d4a006c0128e510b6e0464796858d2c660f4c1e887670fe60f0c73a84712a091d9e48f83971e663b5c12b8efe826704642c696330b8e006c1828327064a1d9c3b287cb0572079c09988d081d7506c009801b004a39442db81190a5a258479683cf2b221634b1984bd01d605acc7a878712c903ae2df80130d4a1e6c08d83cf132a0c9c19282b9301e3b847868e9901d63c524cac52d02321634b1992f112cb268c4dd8965137e52f44e745b7823214b4a0d89611e5a0f3cac8858d2c66067c2db498d86aa2faa34fc2a70d3d06467488191204a096c84b4987900239d22dbc9ab12ca26fc03585b692c30684bbb45b7934626ec4b289bf0b6e269a3e5c995132e25844c387cb13193cb600980250baa2fbc3e44f25873a26aa78dc119093a1adc77c4ce588e26402637c44b238a11e23a4c31f0e91058e296810d0642058c1c18147006e0592306c57f02b61e3469584710c192fee3c387df31dd0fae020841107d65b9a45ac33506c60e9241fc8b52b311d263a496bf17f50bae1c181e3243107d6186850f0ac6166446f889711a64af41b0810105d60ea40fa883e957b143c2b18ce490ff4034aa1460d88d246620a8c31b2555048e952944b014a0222073d53b17de32b2072cc6f1951014e3bf8513096e0c2443f8abd024649549c280530c1a039407381512e86570a78cc3511589190e1b7831b17d20ac4a0286429a5b159c1a88d2c9e0b145c8a993489dcb0fa490091f49d2f223444a812724c256da6bac19f1ae9396614d8e5922393a460c8825304c2415a73ad5971cea3f7412d8f8a9ceb095c13190569ccf03dcb374e658d96447a72ed3a1224d31ae8438c6b2111396636791209ca7169451c48f99e4a080c38088f89c330d3c59e4df784b639921e3c3b907760f1c6a3cd4704ba098c78d4d479da2098476e4c8b854e351a624c7f319150f1e1e38c489be745c482f4dd591c237ca6e4c26f04da42926e1c96312ca009a6c9d8f30d3a23fc3694d91a7324a7c16644af8ae63e34a7284ae9b1b2f2cbc18bb698cb1fcc3b98df1253a53346324d8b8a621a5a6bad19f1ca535b68cf917e9297046c0f4807312952d6e5ad921c9ad73fdc6fb82051ef133fe5f18b890d362be2672c66f19ca55d2652c5c50c6e1d0cbac45898b123294b044ced8c6e622266fc07f2ddd337603d9204907320e494b4c698a5231a266ac7430a5261f2666c08d258e5c0265ec1ed1bd532ee82e833120492d6e07b83e916b532be28b807326952d6e5ad917a995332bc654946123e51f3e35f87ce99730ffc20184ae99671afc062805d002e62c2657cca91bd607ac6fb4ca99c1a51847ce4ca780e6032a2cac5650b2925a6b618968994711b43014ca18a2e03fcc3d913a916b22d446b4c9f97c24adc5c34c8d941a2f2a645c31b299d1926324843e99130c9c6094c8594624d544bd4c79a2d62e8a639c3210e8a2da2637c76b11a131b63ab932c82bf0df40af4c6b8d96422a634c7432675319e7778f1298cb14a49534c5f80e60ab46a44c5b8a964a3a62cd2893001315eac39774989352d48234c4386b65ed2620c44d29b112261108488986f00f49b04c1b9836489a606c607181930c61938dd4954f130455344258bb610920aec73f02b91cee10b873a80c7140c031418788ea061a617c5d51d2d1c5e3c4871698471fbc6424c1b931e3972609c7ef1cb130363658cd4980b1d0ca2f4c01863635d25fdd4050eed2fbe061811928452fa63cb946a96ef3ca479682dd1dd127ae1b189ea866b0d8c19a4b73a45e4c22185c30b1c3241841008fa28a5f14bcaf38f3093d70e9c19ac88d13d6468491685330a625952171c7190a1e2dca081c33509ba040c1718b7096eb3adc84184c521292dce2b391bc96e3159cb81955296db0e4c9944b6b8aca64123e9cc511b86314446a88ab2f411c1e151890a87030e4c1c046b38d6a1acc224849d0fa61a0438346b38d663374a4f4b63854e02cc22380cd12fe20942998c6a96b308cc3bc4b37966e2e7a20dc11d083504fe015813e96af02ccc33882530ad22c615492fa88af19cc06688b108b9106622b841896a707c46fb49538e8a043419092dd0706254c1804b3797462cd645b9253319d247e582891e9667016c8c74b2da6122e1a591d5510c551b0e361955a962f015c02d9192962b55040de4b0fa7d623fa2c2c1530b092bfe0598afe961b390c5d44b01b0363d1257ec8350819247e48f95ef1801257625d94ca923f257448f415faa76057a48fd51715fd05f633882a52dc605f4299891e95cb14148f04add86424c7a56dc31f05712b6634e87a695a32a0c57b93df17312b261c58d32958b03fc3c84ac19b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f94191970e83372a0c18d8b990a2e0dbc5f0923517be559446991a1033614ec5e543f78f8e2bdc18d8b9902a60d949fa934523422f4c4698c512b3216fa1f2c0130f8e2bdc1b78be1138252321b7c31b17320dbc1fb8ba886df0c6c5cc867706de0c6c5cc83e52fed0dbe18d8b992bbe2f7a18dc44306364acc5f0836f09ae2e1a1b7c39930fe132c5e9431b8026110c1cc815b13822f7c2b384bd17c2135c5c384cb06362f4c2bd87230a3e2a0c6ea913b11be20b42e88b4b0c860b1c1b7924289af1a6c26b44bd9c22110e25e844317a512f65d485d517be159c4ee84bd17c117565d4857b1416569c5fd872f15062f8469580ff0a2e0d8c34d818711fa2e1c8fc93c51695110e2878ba908862f7cab288df112e17545f083632f6d17562b184bd8f261d0425e444380262ea44e0879b0baa110c3ef835f25023094393872d191917562c0878d0ac62ea40ad81750b262f84a5e8c8106c6451c9118b871796234c46a88df0d26163406088ab105a02a41c198392b520d245e0967d0aa6111415181a71512117c8a080d10e4219ac1ea806920f628a4a2e44cb82b62ea41b7831b1c22132c3c68c49233e16043f9834918ca02047f9964e8997004c4e08ba909962a0c18d836f0e8a056c28784c317be559446f882d17d217445a592430e920b1cc4886428ba30a7ca3844cb80260c6c1b7874502b6130c296810d1aea5db40cf94390602332401c821d2d9e30140719219099618fc99744d79506135c5ef85d117524acc8a88be115ee61fca5e8bd28ba3004c4e087c715ee0d7c2e88be114162f4c6128bcb0fbe504c35c92808ba31f1c57b94bd14162f4a26bca830ace1f1c26b8af68b7f2edcbd88bc089af135c5118be089af1e4c54187c715ee58445ec87410ace12f68f78c1917950f4e1a790fc87a31524aa643cf8026504c3a087df0f0e49749f4871724be567492742398482244c11c415180261ed453385730a4a184208cc35316e103ae73a80218972006e1de99128027004c4df80210b9a0462009c021185e00843e2815107a2280c25e807509ae159c2c980eb0026006c0448119079e069c4b78dcf1ba2328424e80e32c7258a21e8c5bf02a2164c0758013003600843e28089097a1a7c1e88c2f034e5ccc4b943d1897a145c26b85bf2aca1a7c46f882d00421f14617811907a60f44b9d80a912e601d406545bf89ae05442df856700421f1425e811907a60f445138a1900ea566c46988df234220b42e8973b01526074617898128b60e7cc3245d182a216fc01087c5144e12f42c980eb0026006c04488d12e6516fe26b85670b2603ac009801b00421f1404484bd02a204642e885d50b7e1f9c91c86a70f2642945b780a906ae18a489d88d323426194371973312e627cc0c68ad513b1135e26b859300421af4075801300361f1404484bd02320f3c3e595a71f4e1fbcb138a01144d1f2e0758013003600843e28089097a05442e885d50b7e293451287e70d4e5ccc852862916dd1af608c83cf07a25374a4f8a4c89af03ac009801b00421f140448119079e1af4a6e849d09ae3be48e593668d7b592c4d986bd00421f2c61789768f9712f42c980eb0026006c01087c5011205441e787cb00ea0f5c6e788d1985e069a3e5c021135e1f1608c83cf26311b8e617896e8d7b12f428b802102a21a7c50a898f140e55d446991a127be2d444f8469f8a2e0d8c4e48d0f12661f1434990a5015228bc16145cd8aea5bc225ec0eb128d0bee3bf8d0a804b1dfc42b4021823217341e885bf00421a243458471305e2a4413d81510d3e04642c683d3097a3c5c84787ab0389008646881510d3e03ac08c941b0afe26449b3849905f62d4469c8021004a0d3c4a689f913e627dc62b914680430464a0d93670932264434f8021004b253c5078a0318ae44fa010c01300360464a0d9367093202244c88009004a00845a88d990d3e16341e783d3097a536c0d3816d038a1df43d486bd1c065a7450e807512a91af6371869f02320f44a4d94c904f21af41e78955129a25241ac969a8d7b59a416188d311be48b444b882d0d7a5df4bba830913b11b8e009801b01121a7c08c8957148e287c9158a1113c6526c0d342fba836054407580130b7e1a944c8869f02321f2c37181a702d20bec4c348d182a20f3c00985bf2b4e58e4352816d0f9717342df86890d3e506cc8986e38b9a16fc344899100260094010801b1b3237244a088010b8f425c83c85b784c63e720a8c151002616fc2db82b1038d16de0a885b7283615fc2e38dc90b7e17343449913077a39d22e3c119079e0f448b086e3305d05460098021014e1f2c2db81190b1a004c1e985cd0ba212f401280210036171c3f581511b321e640e2989a82a323440a888d102b60464a5488d102b6171c1e7857f01d600944b08d3b214d234672180eb032e23424b0c1190b1a1d7c3a898c491a3004c0128021003626fc6e18111128d171e0758013003604641e783d30f9615fc23c8499011245842e385bf11a248fc1b883c106461a944c2864d2cc523463e58013004a00842df801b1b321a9425c47cb8b6e17342df868f1e361a222dbc013004a008400d87f316a236642db87cb16a21604a3f8c668f971fcc3b3c7b5082212e22dbc2b12836006c012802100262d446cc87f3038239d408c83d108e260bc13d8a9081d7) (ReplayFast.packedGroup 6 0x21545e543cb80ea0fdc5ef811917b203fc4e083cb1086211431788a72512262c9588bd3060a28c438c815087970fdc5ef819b1752046c1e78be106c605d456893172502586c64985330a7a1c645e9866b07ae4dec51842e587ee2f7c0cd8ba902322f6429282e5023605d41e78be10e6e136c273873d097a2e1c5db8b3517964ab45e083cb00ea229441b924d13162f4a1fbc19b175204645ec852505ca0f3c5f083630efe0fdc39b84db09ce138439e8b87097a2edc03a8b3517964ab41c18bc1173215b42728351182216248c28a5d114a106225ec19b175203fc08c8bd90aea0f3c5f083632f0645945e596b717810fde1e78be103362ea4172811917b215d41b193752bba24cc5cc8879070661945c380b331c636321f2c0b323d6519a1e7c11917b21fa429296111c8659045418ba915ee004c172811917b227041c5839117322e1c18496bd17be4fa464c436f879e0dbc5ef43cf82321fc45ec43cba3420e0c5684387870e2f7c08c8bd9161a0dbe172835706dd0e1e08c91cd17b10b9608c8bd905ca0e1c8e68bde870f0b941c3836306aa3cca1c3c11917b21aa45f042e5826a0b945f08363070e5edc5ef438782322f643f8801305ca2f841b1811917b2068454180ff02ea15d44e083cb0f72324c3da877d0f162e645688845109624d4292872f0e5a23945e98387096e144ca2a83cf16950f2e1728be106c604645ec83cb1bda17dcb32928117a62e641a7816d2d350f2e00982e517c20d8c08c8bd903422a0c07f817513820e1c1e587ad0a4a1c9c3978bd30a260f940ad83471cc2175c1fb883730ce2f2c956977087ef04645ec85250b164f145a58ced060a0c7c3e792b107fe2eda1f2c01302322f640d08a8302ea03fc1728be1070e0f2c3978bd30a2612dc29287ad06c6162c4e08b9915a21e14a2a884510962d2c49a83cf11ca196c1a78d7703890f3e6768637060a0c7c5c3873d098e21f21e5c013150604645ec857513824a043db8ad12626211494485250eea1dc4182863525622eda1c3c737070e4a04aee8b98870f004c27d836302322f642c589c10e8a4a1c3aa8b8719960c245cc834f21550b96009811917b227043df82e50fea32649a6935325ee491a172c2e517be0dbe09a97b685cb04645ec835b263a2e6209ac11917b204d41ab819b17520b945f0836f03322bdc1af835b170e2e649d1978702b65c345ef86c511ba09bc1aa82a314ca2f2a1b7c13503362ea41728be106ae04643548bd885cb04645ec836106c62e1c9508af6833704647218bd8826b004c09a8891251222348d0811917b227042ba818b15ee066c5419609262e619407f8b99029a02a40b981a3175202cc5e5836f22d22edc28c92b1278a0c141848b4b170e14948ae8ced05c90dbe08c8bd9026a062c57b888d2342066c54198650aea4c5c0a6817301662f2c0549609173216941b78be123de1b14c2f436f82322f642ba8135111a46840c58af703362a0c98b814d02e61694c3280b3179602a429f8891114e48b4c4987c30d26136c2738f672dae2edc4af8bc1249a2f4a0cdc11917b2062c57b923d2c22056c5f08c111731062e2ba81992a7104d608c8bd9161a038c446811917b204d454187c701ee03c407a961103422bdc5e98be131261a4c009811917b215d4447862f111a2704c338bcb2db659ecb6b8bb717e22f0209ac01301c6223491689c1026a062c57b811302322f641ca838925422f845968b9883172244944888d245a468408c8bd901fe582498b9865173214fc063931d02420f2c5f04135802604645ec80e3112620ac4489289111a48b48d089c1026a0c141848b8703162bdc07f9609262e61945cc853f070e2f84c4987c30d26136c09080a902322f6403a80b3176e45b45e5418b82322f640cc8155022a53b40c5413581c604645ec81351732066c98e8be083372e6408c8bd906de2bdcb62819a86df2244944888d245a468498b93a925d9066e3df888d245a04645ec8b87193e501c57b969f17bd04d6009811917b2224c415888d245a46844e0925b15ee066408980cd0152463408a8395170e4c245f0411983362f841b78af702322ea409a8a83079e2e641ae878520422e1c08a949b071e456ca488bcb169602a4154830d1d2e0ea21e7c1191752066c5f0836f15ee055409a8a830a2e0e241e78b8706c20404810873d061214c43be8599068e49e446943cf83362f841b78af702322ea409a8a830a2e456c9688b4b01520c6e15480732329066e08c8ba9026a2a0c0cd8af7072a4dc45ef8c9511be20b418d8b87022a456ca488b4b015224da18dc19b15ee4dc45ef81191752325446f8897026a2a0c18495a2833704645d481351506270418d80ff173245d41ad91a130d6234c5ef914725962f4c1c884d30a3e0f3a09ac11917521f1c57b831b17320dbc5f0813517be20340cd83f7170d066eb4592da826b04645d487c715ee0dbc5f0831b1732282c9658bd3072204d208cc3e5002627040cd8af7023221fc5ef411983362bdc4f381971506145cab288d311ae48b49449801169604643f58be1280e0d5cb8441199506066c57b89e70a2e559446b928930022d2c1918567032e5dac5cc8b7302322f8438c927725dd110e3d6920d0d15066e541819b06362e645c393f5108a468494488d3300244f45a58bc106de339c5f08bdf0222)) (q (ReplayFast.packedGroup 6 0x23922e9c0132575174600992728b93004c8bd45c18026461a2dfc013231116be00985d6804f004c0134589917e5b52297c353167913b62e097c889cb098c2728e1d03da37d2272c20503de3fd2270c4ef09fa052226ec4dd1faa095c82844dd84c6096c7c244d7a236403c0fd90be8997132c7d9860b20e1132e265825d04c64242265cfd504c23e5a263c25b203512f67dc8fdb04c23e6a257d15525a2485a221c52d0eed106627d850124190fde05180a5079f004c9bb9144874b35ac27681f919790e767858ee28727172cb1c8734870b14049d2434d806203ba0d4d4e7188a19c462341a59a2634542af412b9896068c31684ae82334d5c5f74053802631a4472401f9b8e3d5a008c1a51352004408c89a5003e272c095896302a6520451a8563138a26e40298a0b1289014e0298119134a007c4e5835d002204ac4b1833502a628d44e2834d060a52042b189b92bba1cdc3f7933c825704644d28393003f04644d281a90256258c00f87c7133e25141ac8309069b0d3c1d2412b823226940298011036617241a689c502562034696894505360c143f388fb187214bc4c1434da616014a0d4c119134a0d344b1835b03510d3608c89a500a6004400f87c7133e251456a92e5138906a60098011112a49848a389b9111a468408c89a500a6054c4e4917524d2236c4a280fd133e15942b394d12b221d344d889c507c21caa08cc15b035204644e541a980220dbc4e281a913ba258a0d4c36f138a00440db81b9069a1f1c4e589450efe145cab288d311be48b444b9225133e0e14c2983052b45014e02983550739014e0cd8053134a0e7400883f712c60f3c4e5836303510fde0cd8053134a0e7400881b703720d343e389cb128a145c7f69565133e237c1c19853112e0c14bbe41a98ace06a21e7c15b0ace06dc0dc8d3306ae06a60be82a509ba242a08cc1b703722b22029c053138a046400887c7128a2b540d441198022258c1ad839d0ace0d442cd8118873b014c4e2412b86b60044c3589c480a704ac1ce80530022272c71e8962873b04ac029839393960e4c0d4c1a9133d0e4e3e389450f0a408400841a9822a1d141c797de826b3f94161412b86de2692029c7df0f0e11fc0db81b31e25004600889bc803f1d340da81b907260454181401180a6007c0d281b3036a15d4b08802302561f8c3c39247002219ac4a289a512c603fc92d8845108e4a2448187410a4a3c74a098bfb2e6a1a4c4dc81350a26515415789830daa1884a0b8305024a01a432f823c8257007c3f4801f004658440298945138a00444b189a51e3a04ac14d8f18825727142e781b70366170425c847113621a1cbbc84a31369008e3c998028023008c008818b0332351200fc1a5003e26a2029c1a51351007e00f89bd00a6272c095896305360e740d48c39128a0f3c9c089c51e3226941c19562879f30e44a281a5073a04d407f829b31ba26d424f89ad31da0c14c298383134a0d3c562439d8aea22042e6938307b212ac4d889b5128a63544d641a9933e04ac4b1829b034a04d4c6f894510ea2714b3a8935112e5b8a095c29b0f8e2514950899f10ae1dfcb4f89c480a7272c0db81b9137a0d5c1a181a500a627bc1b3836913aa4a844b64053836e06e41ab834306c60d841ae896b2542274200fc9bd025606940db81b30aea12e400f839d02da06840cc81a900a626a20d4c5d30b9e170439a8de70ec211d40c3891909561a1a029c305034a06a428e893b139627144b189b9128a5af44d295630706267c19481e900a50e762ba85250795007e00f816d2399007e8e6818b036e06e40b48f490fe206cc0db84b90022007ca7f81a5036e06e44e589a912c6269409a93f7055e32ea095c1b7036604ac4de84b9073a0f3c0da81b90aea0fdc1e59351133d0fde0d281a1033225144b1899f13522714c2996bd070626921e7c39d137a06cc0db84b90256069400881b5037200644cf89a90aea4d441e581a1128a0c344c192c10476192c04443cb8b9e17042d485ab08e216ba1cec9bd036606dc25c812b0022007c0da81b9133e4d4405387f119c904ae1ce82d5034a06cc0da89bd139626a454b83cb06123c244a289830f8e149c69b81a1243a48f461887f1258208ec4b18397137226b44e2812b0eae600c25b851132120fe451943cb836e06cc731439d834a26f44e589a9073a558c0cc935f12c50dbe3c69802834b3dc44d283cf12c60dbc1bf83771396267c71e873d137a0f2c0d295dd12890f2e1b783cb0b9e06dc0d985c10d1224fc25c436f879e258c7b889a50796173c0db81b30b8206e41b783f706d20cbc19989cb1f3e4b2c12c8689204d0fde1e789631ee226941e5819b0b9e17041fb89c50d1219c4b6643f7a932272c71e8e4313790dbe1e789631ee226941e5819b036e0dbc4e2949913960da471e89bd0ff241121e7c37d1ee226940db81b9032e06721e5c1b70366004400f82b50972029c1c3c4710ea50dbe2e781b70b821e6cb1542e58e5a110a0cdc013138204645ec819b15ee06640c5803f02be04d6009819b15ee270408c8bd90316044c1ab8ba9026a0e24bda8b98833704645ec819b150606841c3419b85ca066c1b78ba885cb066c5d4811917b215d41e78be106c60b945db978316ae2f2a172c2e502322f64292819b175203fc1e78be106c614641e58bc1255a) (q (ReplayFast.packedGroup 6 0x1734c738a95182e301cc6a8c0e875f0a740c187fb0aea47dc4408525137a263cb9882b3054642145c18b7d07ae2dfa14ec36303021fec2ba91f71a6e2204082829d0a1a13642d384a3075e139c56396b7159d139ec718c911d1a325a1d7c5750ff60a7428685a7094647dc69b8881131e1364082836309ce0ebc2888bbd2d6e2b2a1d7cab72d6e2ae214ec10506c61fec2ba91f71a6e0a742e683af09cf0a8cc6f43af875e2d5c55c43af87f629f214ec29d0a7214dc34b429d8b0e1cf441794828307060c3fd8d3714c20a741b181830ff634dc0c083af0b9a2d5c56743af83061fec2ba91f71a6e0ebc03b8a78875f0aa414e836303061fec69b857523ee02347178e351c1a09dc6df80b309ce2ae450186f9069e324c54e429d83061fec69b857523ee02340c0848d14be293c52b81db075e22c472286f919260d3c5294183891a060c57087fb091a34dc2ba91f7030606040ed808d061a387c5128dd70b9a39142d086ff0df2391c57c8d370aea47dc0468cd10732162c194928b19562d4c6f5418386c6173414e80b330ca46844468183061a5e720c1c3630b9a0a743fd857523ee14940c18b40853b12345788b4501fe0d8c186829d07524b1444688910a7e48b494487c309b64f120c0c77f0302211c1b18ab4908f1fec69b848d0aea47dc42341818aea1fec8fb81810a4a17343bf8d37110224d41b1884b11722b0c0549867270a20945478c9b31ca29a249ac48d11022bba45cc77f06c6212c56180b31d124e147458351151e0e0c54d484b86c601d4c7181831816639450c41838a3203fc59a83fb01661cdc0c1484786aa0a8c83c82b3075d139e25186b713e5060624688810ff634dc2e68aed14f20d8c07f8bb101660604423884b117224d45d7935d09ce4dd2512c2a900e6383250fc005143e094c12d8d5e943f353c12a8d8493ef27dc7024a1d9b72096c6db406780ce009a50cc35518111a665af869892cf259c50c8f7d04c640aa50cc25704b63ea250ac34116c928465078d091a2e09846864a0f941e09741318d5e941f361412f8d4e941b29240028d8504b23432503ce2f1c9a1e747254a0380ee000a4c9d45913252806500908893f3280c50389f91bb9281e12f82611bbd280e7058de904ba38a2500c2631f2927e61318e0293ef09746f1463384ba3f1a0efc4030c66077a4f9c495092613cca5f49f18caa024c12449e7998633042af49e389de29b247dc60f11f5276611698c093ab0d549e046618e8a110a243c4870cc1048e205811b0936048a4e8c0551665273e19384429397105470d47cb81ea175cbf687ca93931c4c6f349c589e2140c0a1429385260a524e0c423107504c609881a685e309b41358cac85270bc414949bf807620d435249bd8fde63924ddc88d111e4684916918524122b8a4dcc741287d26d62dc8ca493672c3c56c49b18546263229dc53b179926be3e3913b14ed26b607080268e0f143c38342a5854a066a4d5c08f175926a68ad8b3e8e0f158c38349a78a1e145c53f49a5969a0c3454249a38f1a35924cfc663049d253e4cf894f20fa094c820494f84c2253a4cfd0c9205a095483549978bf647b24cac161071254c236dc6db2b060b0a4c8cc6b1cb21b4488e49878b86112c32148bb90aa22ea397c61f0b5d15be4708478899f33fc542446b930e062a1b9c19706e60fda030c061004d04260849100808f1fc448c856f09a61cbcad392570f6a011c3c5846b099e514a22fc4450ab24c0c22f498f8e5e569c6f68d1e93170c7c67649878712044a4c2c5811dde324c9408d052a4619742fb85ae90f70ac40e0425184aa0944864947f1f59205e5f7881685d321ec1b082e88f230a8c1a7879093070e0c0b2898187065bf24bbd217059e16f42e2873f0c9a110a435c0a510d525ce07a80f117dd25be3c587890cee25b642a877692d700144b5825304a234324b5cd4f04ae34224b2d4eb013212e24b1c18b123d25867fc8e21218a431c76790c892735a745528255127243524afd58b238e3e424abc90b1e223b448e382571ded255653180771531253e12d9018928b253c4a29090929f094c1309050929b16043dd49498f1a5c2ca984947a20e40fc12d90c6928b096c80f49419d6e3b0412e81c11d4124fe57a8bdd06d62e1249dc1712e31245e53a83531509245686f8fb104be41ba489c11d040a355403c490b9a8e3cec76a825f1e2123f628a8a7891f7198c2d741638e8a1a7c18040138026058a3a4c0130e910bae00982ea91cf004c5ad48e580265b6a0afc01302bd236e0098c888d67004c359486b802621aa3d1c0130f4505fe009817e9077004c41d48178026205a409c013102523460099274917f004c9c34577802615da452c0131e4521fe0098da88cf7004c33d487d8026304a43cc013184521560099286908b004ca12484380262b4a3fcc0132c591fd60098a0c8fcb004c98047e380264a0a3e7c01329291f2e009985a8f8b004c928477580264dda2f4c0130bd11d5600988e68dcb004c37241658026059207cc01301f11cae0098b5c8e47004cb8b46e380264aa235ec01330311ae6009891483cb004c0f241138026044a354c01326811a9e00996b28d3f004c48b467780265012321c013276918e600986388c5b004c549462980264fa2308c0132839182e00993128baf004c8f245d58026) (ReplayFast.packedGroup 6 0x618a079c1b1015a07d428f8691060e130c0df8b8b133a26845c48a730ace618c2f188d516f222ac09080e301e504860ad857b015a0044b1b85b107aa2dfc8b9914117021114250844f0d7903ce0fa8b89015a1a44539986311ae4a244d084c3133a06c45c585e316f2145c18383e901e61f940908069271217523f2c01110850c1e3f2830716fa29cc41fd59911be20b441f484381fa210ca95483f85465dd2183c30717722a1418488378202277a3f2cb8b17c62eec5438567061249ea348c0ad036207d43e387e50d222e2c5f18bbb15f6041428a835f11e91a463e380ad0d220d8c19a88372f6e2e2241bc33506c64adc46995992f6e2ee2348cae715f22bb41b086908fcb1f1c0df80ad036207d400897b111ce1f9441b873115ce32045c0483797162bec5e7835f18991f96322851f0b1a0ff425091c1089e04bc45d4731815a55ac3e3873114462be2398c0ad2cea24cc9308c94837f02b40d881f5037e15ec1f3873129a246d4b3380e307aa1f9441b830716fa20fc5394837977620fc543430786c20c1a3f2cbb9107e2a12183c73d2a8a5e4447e41bf815a06c40fa81bf0a2a143c4d38bb317ae2e0c5ea87c706c21dfc5798c4d270a5b645e341bf83ea02b44ad81b10b32235446f9185112e0c1c0df87190d5f12b42e183552f6e61243c88b8a860f07d4056895b0362166446f882d112e0a8c25685c306aa5edc2ea879107c62e2c5be89eb15ce1f1cbba8a72837f07d4056895b0b3218ec0fa86af0c06237c44b80ad03621b2415184ad0b861f4c1aa97b70baa1e445c58b8313d62b9c3e38a7313aa2cec0df82b320e241b4b4e906f060e4cdc25380891c051e461b0830906be2a1c3e38afa8b872e242e183090e872be43e38a848d5f235445588d3245a02b40d8866b0d0217545c48be3178650d491245d585461f4c1aa8bc517d62dfa2e1cb8928422f8a256c2a32b460ea45c4836117c50f6679f8f6504c63b8a1d7c73129a107d600887ef03ea16e42dd867f114907d63f7858100220ebc6c887170a22170c0fa87ef03620e6400887c711b60e5c58290cf2fd60d3c70c8ae907462de20fac7ef0b0200441d78d910e2e1444318874313ae06c41cc81f521d61d5414d82b32a8e0ca47dd8b69216e081c5a08a61169e48ac59d41f5836202b4bf5834f16f22e5453a875503ea0acc59e43af8fde00442c080ad0b260e640ad929b25021c9ca5b8f492a6223ec4ca87ef192619e442a928110fe1754393929b13ae069c355826b04fa1734384861f28ca12b2056c1b100220f645ee80ad15ea0d8c15183af170a04144c6879117b62e5c2c089d70fde056c3c6929b19264a045e88bbf0cd619fc38c872716ae1444a5b8bc911861abc5fe92d717690ebe1ec82a303622f740568af506c600441d7852d021a0c842e68bdb0efe0d54b4997b7172e26ec0ad82eb0e3218ec8c145cd8a5a16043f7887d229e16ec2e58510875f0f640568af5150203fc3c88b970732069c0d88bdd06c60e0c799835517b64a6cb3e43a386c64adc44695a081930ebc3da40ad87b206c45ee82a3015a456c1598b85131a2f6c3f79079069e2e5c4ca929b25021c4ca5b40ad87b20a8c3e38a8102aa06c45ee8b4900e602b45ed898d13aa2e14449933f105602a406440ad87b21f1c5408b4900e60c3415181b117ba00444eb8bd10a2602b42e68b8502021cf41b083a3139a0d3c41b927f172d17363f7859103620f645ee838f293612ac5cb835d069e433a255d29b151602844d140ad8fde16043e383d90732004427784fb09f212fc2aa8d8f0f721edc1a7867f0cf21f945cb86ab10fe453c4ca80ad0c3d0f6624681b103022bec2ba83d90a4a17349c187fb150e2f3c2558bbb116e2cd4184874517151fb6050955909711ece4eb8af28eab16042068c668dcb5ac448546b580aa61ba0d8c8b100221f9c0d888b917b634dc2ba87ed091a5d543728a85179a2be45dc8305116d06c645880110d6a0c1437281b10c8e2d24931830d248a2a020d8c6b500220c1437287e70e8222c4ad698e103611b963f387410aea14949c186e50ef11ad6c7088b10d6a1f1cb088af5170a21049908b968d6b1e6c3f388b10732004404786b51c6e51cc3aa85490f1e263c44085252eaa266ca0c832905661c0c3d99876931f2a0457a96bd172d261e1aa834f173522c604788b093030c2495c496d904a51b4413493592d651fc50f48fb82e600fcb7647df8b021e1c3ef86290f6d22c698588b131c24c8466b9393192922e62c086b891632be499098e117362e24082879091231fa4a0848798e7a524a29fc0ff06c60ea4962888d112214fc9169289311e1f0a20bc515082d212e2dd8986908f27644df425184a609420b1d85302c50b66008896c83db07b416c41518fe205421c9c5bb0725115e1538456822f045c4c0408383f6020a38ac715142920be0db88fa8f4715ec7334587808229ba09cc22102710b1e1c197d50b820d1c5f482c70b5d14e60dc87130b5d14de2e4855e89b306cc3d1417d86aa05f21d7c2b310f10a76393872d0a21077ea22986483071abc0ef4181853a1fec2ba91f7091a2bb414e87fb1a6e12345288181053a060c1d784d88a231f94273c60b0f7113662468525137a2b9a1d7c361054663c20c0c181053a123457c429d875e0a740c181810ff615d48fb8d371102)))) (q (q (ReplayFast.packedGroup 6 0x2c60568b9f1756159c57580b1037e15ecb42817314ee038c03a8ca0837f2e94a1694c71ea502c62c980b1034d06c60568bab0ace2bac3df85931e9602040d38a23220a2dec25080b081e702b4a408b8d070632da05dc0ad0022160435c8bad01922bac2c989d7174a52f42b180f316f6520405d8b8d034e340c1c18d01095503ce2b1850f015a004460d8ba12aea2354455862f08be5a3c5cf94c71909032605680c9175606c40798567135e23548c288ab0f8e164c0df866b0de21e7c38c8773060a07545d195cd015a129c4ed8ba083ab02b453b949b22d62dec41b8b9e837f02b40648bab0ace26bc46b9289114e234c91681550f8e033c53b8517011e2eb40c187030c42191c3228b3f173e1a644e692f516f6526c5d14183815a060a0d8c0ad0efa1dfc9258bac81e702b40648bab0ace26bc469922d02aa1f1c0678a77015a023c5d680f30e12060e34986b7275e2e8c39e8f0503aa2dea079c0ad0c8e19144a58b3e819303242c087c702aa02b400889d7174a451c06780f30e4e1cb428886ab2719033e46f882d11ae4a240568a770a2e033a079d2810f6a19fc3aa40c9815a1f1c53b851702aa00444eb8ba5228e235c46f9289105a0324067c29b05662cfc4e6807316f6075406740c9815a00444eb8ba50b021f1c53b81550192029402080f30cd603f66498eef097103ce0568ba112f6540c63c94c6819302b400889d7174a451c46f882d11a6158c25b92e5175a145c2c180f3267e2dec39e810122be231c59f83f9019219ac34194ff0dc22e842289503174503ce0568011015202dc65394ff01922cfa060d47f032102f60cb82da81770c842e640ad81e60e6405685930362004405e80bb01fa03044eb87ef17ae451c46f889718862e740ad838324524a045f4967d10fe2052060c0ad01fa060c05480c111a6451cacc833506c602ec07981bf060a0a8c1d44183815a03f419a8c8106c602ec05e80110546310c4f583a9060a060c15981f51c3217341868a7483eb0acc18280f3015a164c1cc878d070635940fa8b45061a1c8453e41f587061e346b2815b0b020044a0f88fb0b9a069a0c1c0fd015a0cd405d8c8118860a8c1b1858101e6060c1c187ef20fd060e0088b930fde060caa38c6681fb02ec05e80f3073202b42c981b115f603f45778c5111be225c0fa878d070659f400581a702da004a0fad6972f6a2ba207ec0bd017603f40568011228e1eca07ec0bd014a03f457680bb054603cc46f882d01a207d41598ae100e631cc52841f5894e1fbc84740fd854602f407980ad2b32237c41680d12eea4bf40348a5115c20c7415981d72fdd02ee05e80bb15f202b407e8a5130c6237c44b85930732069c151835513aa3c441598ae081fb02f405d8af903622bec3bf80f3015a0044086832101fa056c17583550c760ebc33082e315e503f6079832115f206c457d8745015a605cb4b8d311c820aa438c8ae10c8e110a05dc0ad036207d45f180bb0fa62f1205dc1b1015a0a7446f882d11a6049c8d080f306022eec183849d179e02ec9df80b32fca03f464d915d169d0c1e05681b1053a237c44b83552f6e3cdc03597e4860302b4253983302520d5479b429d98a256648a39863178a2eec5eb97b1150d07d60798745015a004464081f5179a163414e8c512b32451c5e18bb90e462f5214ec0ad190207d45e680f311a6237c60880c12d4e20b45cd80a90d265e2cb3f8b4d25fa2ee20fac9dd01590756054933e817b03cc8ad80ad017a07543e389a5192a237c41682a301e60554a76933e83ab02f418280f30fde1d1408a8155071e4cfc8ad83012a8e09cc0ea41c78e2e1c4c3db41838fde4c3c0c1829c837f00443a287e316d22eca05ec0f3293603cc08a81550f8e16440568011267e02f405b874522b606fc28a8517134e29e4530857b13ae1a9c1f383e91dca33343228a85038e602447c835114e906fe0d880ad0f8e03cc0aa933f0152456c0df81f514fa0c6c5a241f581e6456c0aa933f01521f1c0568e9703ea298415483a906ba29d45b595a314f64a6c54241f5815a0b0c46f882d01e6055499f80a91d2e456c49b82a307520d7459e8b6b2b462d0c94d8b4c837f2a1c5a78517063504861b083a9111a225491692612a124892079c0ad036207d40908b890baa04840df8b81024206c405681f501e62e2c6408ae70f8e29cc5c1914711be225c46a9185171226844ce895b0d920a8c25686af06aa275418287190e3a1c6cc3a8b3b0cda191c159945720de41c4374938f0c0e41d20dfc0ad036207d40908b8917160a8c1aa89eb31d62b9a090c1b1015a03cc09083070f8e06fc28a850f17ae2bcc5d98c81074619142538bc7145a2d1a0dfc1b1015a07d4079895b0b32237c44b84ad11be225c0d880ad03ea03cc0df4307836202b40fa80f312b6269c2cc88df112e12b40dfc5c30f225eda090c1b1015a07d4079895b0242269c2cc88df112e06fc2e184ac837f02b40d885d4824306c405681f5024217545f1412183ea1cc2079c1f5015a06c4348830701e6048407185b1037e17545f18a8517361e1481041bf83ea02b40d8851f0d220c1c079812101c616c42c9857b073258dc25d815b02e6069c2c885d517c62a14810877d1e01048605681b102422f8c54290210a2e52cc29894f2824302b40d8812113622a1a090c5171046) (q (ReplayFast.packedGroup 6 0x6e0df83b3077a0ee41cc801b04de09b4159807d028a073c76b8edf1c9e3b3416e88052b8d073e1cc82631e8e07ec7784145837e0ecc1de83b905360e647748b77039e3b5203ec3b9077a0acc0df829d077206fc1de8b13056e0ac421a808d0ffe006c136826f036e06fc15882b5077a0ee412880bb0e4214b40cd857f10d601f40a2801713ca03dc14f897703ea5354620847907ea0b0426b429d92a2139414e42e38bce3ba479e8d6f1cad0b6e7e6826322350b061318fcc856f3b647ab82631e6d019e27e84f90982019a159ced31e5e098c794429fa15e42fc1318fa480fb01f4435429d9d9a07e46e2425181765bb20fdc2dd039f073c18841f583f6081c7b986cb1ee902de05b88ea83ab39ac45e826303a9077e44581df04b6098c7c141dfa09a095c7e741db9bb6096c6f441d59bee39aa0dfc3bd037e09a443d9912837f06fc1de81d508e23cda0eac2b5038d06fe15a81bf038f1fcc34641bf877a0ac4abf826908e23c0c0d8c2571db1063e002825719c5060e3d5937882f7414c87682571fb1057634699128297044c0c541418d1a196c2a385f70d15045626e88c0810315cc52198fe80df01bc721808081cb197493640ada35a47440079210810301bc15a8081015a03060608f12819f094412e8f80816f02dc12d82571f8102de7c0826320810206040806f064a02da05ec47726b102de03782b5016d02ee01b803f028102de03780b70102067c15b8044816f01bc05b8081033e242a05bc06f0cba3ae4040818f00dd020605b806f01020c8c15a80ad2946471c3238d2e816f01bc040832301320104b5887fd2945020603780bb017a02dc093829f056a02640e0808112ae46acb89926502de05a468c855f141e3422040c081015b1ff4037408180de09340e080bb017a02dc093829f056a0044a5180810c6218ec322876f0eb616bc04684bf01ca0b0468c95cf1ab5020605680bb00de5ffc0b7815b06e209340e080bd016e033c09382b50102045400582f514e2598a093c1271691045603782b5002211c4340846910aa04543188d690dc5045638487710d62170452140ad817601bca5197ff02da05bc1b8824d0382033c15a8765022a1e5404085f70d1e11d46f3408180de070405d80b7056a02f405687032b16132c140893f010229c46ec812796762b8471d8a60810324a4040808d03b627e208ac15b068e1afc90b8713001e52dc0798d1931d21c2a079c5f708ea2722067c06f01761fdc06589d306e21e340b781c710ed032e2c08eee817b02f403740c98f1a609ca9840bba95601ba05bca8d00dd02c62978b4c80df01bc0ad80ad016e2e844408ba701762eac2b380b100221f9c5d680c915d601ac07980cb14ee48744358ba5021648c45bd874506425bf2065c06f02b602b405b8ba10afe22045d380c915d601ac0b980e301621f9c5d680bb1756159c34d8ca116f601a4039934f167d0326037815b015a02dc5d08881174e02ec5d58567002226bc1c488df105a032405180a5019602a440940c9815a1f1c53b80b7174222045d380bb1756159c4d788d7251203245bd9801167e01bc0ad80b10fce2eb4469922d03060e245f480cf0b2215fc008806900ea2e7c2539069310e475434083ff08ca1b8a064c0ad016e2e844408ba701762eac2b389af11be20b43e38a7700de056c08a406f815a02dc5d08881174e02ec5d58567171a032457581550f8e26bc53b88df105a023c5d6806f16f604568ad933f167e02a465340c9815a2e3405b8ba111022e9c05d8bab0ace02c4a4087e7175902de05680b1016e1fec5d340b7815a314446988d5245a22ac0a58aeb016e2dec0648b8d261226aa064c0ad01620e2406486b70186418c3f78445301a2eaa064c38902aa2fa422a80ad174603240aa85910b021e344d195312a4202847b540b7815a052c57587c714ee055462888df105a235445588d3024e159422a949b071e4cfc5d180a9016e4e449ae8b9f07f204545f489db08a62eac0659173194e16043c6806907aa2cfc5218648822b02b40a58aeb02aa4cfc05487c729362e8c62888d3024e4d7427483f927222e7c1c7811514ee16444d48595060a14a43a282fd183a142a0a5c565015a06c45bd814b171a5204c708bac829702b40d88b7b02960574054967f173e1adc62888df105a5e2c0bd41b1815a0574054814b0162314446a88ab11a646842b28a2327ea2eb45c692eb23de2eac28291ff301905ee97e8b3e82bb02c43f780ad1756314446a88ab301a02b40a58c5111ae229c46991a108aa14f42228d3502f65a3c53b84e9020a2e7cb428b7b174a137c20b83210e321884330414b98a2235445580ad174602ec064c9db175502ee3f780b1815a00440588ba7110212342ba8d3717422bac8fb8a77173e03fc03a851901762e8c05993cd116e0fec49392ff03be188418296b90296038c5d2835702ba14948a7814d171a32fc5f485ae817715d48fb8d3709461adc00186b513e502c6056801101922bac0588bad250a5d845c68b7b27ea0d948d08c4d11a62e8c62886b3174102c605680bb1756032457587bf01622e8c0598c9511aa237c455882d13b62e840408f3f1eba11c406682611ec902c605680c915d602ec5d5856701e606c41b58b7b29022e340ad87bf192a235445581bf174202c4b478445301906fe040849d1eb9) (ReplayFast.packedGroup 6 0xf0c98e83e9060a0e8c2928bab174a0e445758b8d174612dc2b591650f06054ca7c8ba087d31fa4117801119a60f9e2e8847e874714943f4964119ae0ef469b822f0536037438c8741074654ac1d4888d111e46141f38af915d2492457943e7947e5ad45c943c380de08bc0088adb0ff10ef63f48f1d0a4a08bc06e801100de1d0495683bd0d8a1f6c44882771a7a32e446885ff04d639d21dcc23716b108be2ba87e9077208bc1e184b901320a143eb93bd24c90f0e1dc822f097202643f48741184e499444842a580de0a921c3ccb90c3d08be1dc822f01ba17fc1c388910f1e50cc39a4387870e1fa429285a70b1e13621d8c3b112a90e1e1dc822f01ba0e1c2f88a08870f0ee406e87e90e8214943bc83870fd21a8c1dc84b90aaa0a143eb43b981ba004403787e90a4a33941dc43bd8fd214943a0959d01ba004403792ad23be1c9c3fa43b98c52477a1d9c02d1add0ebe8368e0320e227a47f343a394ea2a145288a77108229ca1c8caeb166e29da165c0dd002218a2117c5731a710376a23899b1932004403787e90e8214942c783a307720e4411786370c820c7c3e788d1076619dc98e84bf0e8e0b2c06e801708120a1495683ae8767198c32b84b8875f477c25c4391ac220ee41d1899b07ce0ee41d1899b00de1fa42a485550aba1e4c1de94470a922b341d683570fd214943c983c3074632640378391075e33948ef43af811a0ebc1d983b1140e317461f8bf3055e63c21d9c08d0d320eca1e1c3b90746266c1f3961107850f9e03787e90fae22448f889e1050a12e21e1c7e900de266c1d183b9065615242aa855d077a62e4a2343bd96de47c44f096f509710ee6a23899b00de1fa411a847f0a922b341db82b88767281c61943b1a8de2fb21d7caa312aa281a1d1c99b00221fa4395847f00de266c31f863500221fa43e788d1050a192c2928c9922ca477c25c91d32386266a1cec37d032e0fda1ccc1550b02044c0b943938786006c1df434b80aa009a18ec557124217220e9d5812362074c18e963b008206cc0b683930696096c0028269013209b4033434b863a05b4b1d947f069646c425d82512302365c6b98da3199e338420a811d15750e4e1a591b1097609448c08d7b198a26646c0841515750c7602091b10976130427080fb06390d2ea3f834b2362155425f84c109f613f460e82cf0082260a1a5c1b30aae155402083932b020d2c1a38269013209dc03343938726545427d84ef236258ec3bb43938732001402084bb04a246041c9951310310e4e12d8392873301040d98269013200a413685bb1c12019a1c9c041097609448c095130c3900ce1e6803307ba3bec44d43878aaa15142ff8a090ec21ee2128c8e104a10e1610c91c2863b155c2a2817284a313e427782512c76560421f425184a2617449a4251836613042778041038210342fa970504a10bbe325843e856b006c00441099a3634742af4087856a021c08483b9001200fcb7683b728fe0e7215ac12b010e04241dc83b7281e071e8e3947f2acd04260e3810902da51fc5584109810e04240db91c70256503c1dd806f1309063e68d825d1acd04ae037868c821351fc0844087a8fe021c15a8d79021300847894087856a0ec4037868d0b02063c1d98c5b02e600fc0088d050f6e182c2fc80a7003a021c084910101f613dcab74087856a01bc3468581031e0ecca9180111a0a1edc30585fb0bde05041d885810766316c0b9803f27aa029c94082b104e209e41bb812b059a0a748d990a91fa6447c04390c0856b063c037868d0b02341400882b500361edc533860a856b0f040e3c06f038d063e2fb82ef0b021ebc3d6818f2e5e0f240cb8169078235e4037800b27ce1a2c0a082b52b7a4f542c6804112d6157a15ac1412366438c15a91c51ab6094c69f42b5800a094c6ac418f85de1eb43d78581031e05a4a0a82b5130a51fc0a0831d0abe0cd66c7800504ae346a0c7c5f7031e0ad4345418f85de16040c781730ab6155c19a87af078635e42fb96590f5a19e49d28277008204ac8d98144831f545401f833505de1ebc1e18d790f5a16049d2818f1b1d0cd617787af0f5a16042fb855102e661e419a806f0d150cd61e18d790cf20c762a8854d2b1a35fc0d282571a7d0bbe2fb868d0d1e197432d865905de05b401f816b02e2290c3fe831d274a0f2428089f50ef10c7627784fb1b1e00143bc825304ae1bcc323957f1a110bbe2fb868f0cb21a343a7873514120e4c2bd851f2aae4f741c294a481bb1dbc28582ef01b90c6ea7d856e8623006c0b498428043006c010806f0fe60e1c346430785fa47149bc868b0f564832180c01b30850bf63d884770d190bd69cb82ce85d70294128429d812a028cad442518146009a0fdc4b103bd07d667d8ce304c633ba0f6c01110d5073e2eb852d19b906fe20a8bf9005e207a0d8c9cb2171020e16e85eb0105006e158801b2afe073c00d81bf056a0ecc1de83b9162606c40f685f90bb209bc13681fb238e11c40fa868c83f73d6472d8ed91dda07dc7a641f58d0a59f20d8c01b056a0ef40fa865d2bae06c434441f5877a006c15a81ec839f006c15882b5077a17bc0e791d103db051423881c6839f006c15a85ef077a1974aeb8f2b03631ebc30691c6828b3c0c0d88f36810f081c0f68b4515c202cc738401b90f6006a03ec921010d))) (q (ReplayFast.packedGroup 6 0x160c40045a79b4e36946ae86cb1ac507b603d81ec8b3345e48d545958b2a08046d94595a0ce08147cc455b999e0984662454b9b4609846c0447f9b2e09846bd4407a03a096c83741e584c2096c75440e583ca03921dfc2531c01017604a805c86733abc1298eb686034374368906e85eb41cc87286cf21d90b2e302846d02cd0396c2780e521290796c27826104a64152072c25b204502f600d80bd01ca07941df84071216021c2388f1683cb039400d80bd19d233ac180809924da1994333893a81cb0c0404c801b03ca0394936855b1215079600d83bf0596079418040bd80360c0417a80bd1216010404c82cb077e5abc93642f58602006c19c808728fe11c417a433981320ce41df890b080f0c8cbf0433f9ebe3d3c6e989e91de10ce6072926d2272242a188ccfb04c233ba17acf3704ba3b620f2c90b017b471c05e808681e7079417a816f02da0c44079808686230bd40b681e50036101c00d8a1105ea05bc0b48d1900420c0c1a08f0103460794538801b0eba1ff4a2e84b685eb006c0f280211216006c6bc921e83cb008419c808703ca0d04051926483cb079419c809f010e15fc00d84c101b64b340b9847f08e236aa0f2c339013e0cfc043857f0622429c1dd81e5013e028c05291c7083201bc16282f483cb0ce4043857f013e0c4419f90a707760ed432e801b0d0a11a423880a3014a471c0f28dab01910cfe19c8087067e34ea25ed1c70682483219fc475010d0b160dc82c50d3e260a188c3390622021c00d80211af2471c1a0833f241a067cb07433f8036241c35f43118622027e2ae85510aae152c19f809e878f12f4b8e4339878e0ce22c1c79324c912f625e826304be41da19cc01b06720dde2c089648673006c25c8a111a320ddc1a08339067e0efc0cb816f02da068c78084d509c215ec3388583006e119425b458382da13840b784d5033e27e41538b751d6e62d4833457b89c22f545ed82a715f201acab48b7486ef006c25c8099142234648d5802924ca172c1668377038a0efa2b7c3572dfd156e2dd840c8a3f147cc454547863e46ea003c711000d15160d398b6897f13e425f872e801f005c00784c1138202222a0d74b0f0a30ca298c517251914be19086608a4f08cc09945159f9e1b2c7e84511944614cc6c544e982b615fc45f44e58dfa08d415c441f8be6107a271c4b331ea12d2270c06f03351376137906480c34d5c4098061107512363bf866f1b25120638289910335101e389919b0afe03cc2088d19142205cc25c830306824a4425b40f38f5e03ca181c099235649940e242ed854e066a172c77510890a3ebd596f483431b1c4c840ad85da0854056415d887e12ca0acc133139e069a0a4c4550919050e02a8059051e267c14b41378d3e0c0a099c06f057104b6649815b12d6341c66582e4821719643cc40f58a3201d4969977481e340f46fe8415207d02ee75d909d219a204486240659a22095c6bb4045836606dc25c4015808a0c842409611002a120402280111a6e1d6409b832109c6149c2ba858b02b6019491e80f501e2057405d824b04fa0cf403398e8817701140ad923d025a15d40d0919110ea138c19381432fb204ca032d6110a4e01141908d370eb212040ad923d01e215d40d080f502ba04b419380112322162c0324015923e0e5c05d801502b2052205dc04506421204b088397123e004469b8759026e0c9c2ba81a1232221d4203810b0d5221ac05d44078342011419084812c220e5c48f85752322066c1938143054e0ae44af415d8022162c04a88e5196601742aa8bfc80cb4f6c12585d700ca155435f880880cb142c2028065080e462c15c8296829348f409680f101ea068419380110aea464443a886b004e02640a1868d016d02ee020868d0572562a022c4dd034202ec293815d029201ec271800b008a11c448544dd81760684293815d029201ec2ba9191057102ee0d080bb09c203c4008857510ea21ac01391910d1a0264293984309ba644a0aec1a1017613840088575232221d4293858b09fa142408587cb10d6026457e815c89c300440d0857502e6490408585c8826f068429385750b1604dc01b831d02e5137657e958127f913661cb8963016d135e7998f4704c63b5a25bc9151402098412e8fce80270e0c4d1824b0f1a1d1419081170bae004a256d4d12b22239ca0644ab87165c32251c04127a905ee0bd83e704b6098c7c444a18a5610f422084ff1e0112763c69264891b3d4c7b08dd713d23bd223fc16f238a48343ea41db91ee076c13182571c01050e29697e13182050a23cd4ef02d60d1a094cb0302523082232c16f31d1117e7418e6d143a3b3c73f44539ede098c807444f84c63f4a221c46d0a81105e7eb8fcb1ef237ac7678fdc88133f14867826322190fee1a7835513f90fde35d84750e510fd67778e7487d33ec43808fba87cf24340bd43c38b020ef66498ee68747034441588d918a10e463b887390ee50e1e2bd91a686f743944f490d48653026413587d922ce4992165c3230381037672180dc845f2bfc5fb40dd8aea08bc00887e90e820b2c1bd83e700de1fa4292822f01ba33b415c40dd81ba0b2c00887c50fd201bc1178d3701ba0ca410d87650aea2b3478e85250e820e1c0b6989e86530ca4360974e85970b2c06e83910b7258721c8c3bd0fd21494b208d370e82) (q (ReplayFast.packedGroup 6 0x43942f08557043642cc08e81bd122621442058415106643541a684c32f81155e7da90e50bc207a4714802d0aae3a122eec1330b9f006c87845579ade4002173c4c500650af62f8853883a3182402882e7057a0742177c1c5259d0ae6177865d308616042e785570aa2196433e93a5008600dc2ee80870cf20ae40238aaf0c9651722e7c58105de05cc01f86590cb6177433e80870cae19e4a3e958d27aa28dc8d98015214d16b66868d7b19b2362473e8d2085df177433e80870cb6195c32e86790cb2173c2c0816928fa563452191c5146e00148ee85ad0bc60bbc8d985a51a36095c6c742ef92d60ae427c834b05dd178e02384b48b5b13e432b858704a24b9a040c5810b5a05a404045dd8cba16ec2c0840d028a05a432d865d0cb20694c289619238917560e281448ba313fc55392008b9b3f4c8718257209d172e5208e7887bf0104a3f8411235a47a435288e103d243a42dd85bd0bb2434c2e582272b02084c8588e271e7217341ef8e8327aa11540b6983b1d7d173608e816d1d7d0f7e87290d31ffe013c01783cd1b02360c86e85cd005205a40b6846506823afc1ef90a08b9b3ffc0d690e52066194c04985cd04f2439c12395c710b2219440388c913e2034c388832b05a242822e6d0330126439432981ad128e0b74ae2885910ca201c12480d306560b4465845cba8fe47a487285cb060213822e5d1e928fe439483882552066026402096b111c2434c20890e91b02360c05384550afe34ac0ad98e90f261c548508f3902da3afc47885c58ce213822e1c5f102fe14e41a34573807e029a1ddc3bb01790c961928327026514567ef8263225d13ae181890a890f028c05284bb285e23144e285210d52142a1a5c037012a0d2a160c2c1225a44ac3669092832716440aa819287cb118c243419389d6064a1dec04101325ac2160d3f1212e1b2c368909882a313d4a1e414182a20b040a0801b1de6113c871414184d209b4137814102650ece87082631fa10b060a8876b22490546134826d04de05040a882c100de449400d82b8858309bc27097bd04c6070428a415184de1384bde826904da05040a881c105810546134826d04de0504895801b0265050627081e9046a08cc11397bd05b6145413185e11c7e114c89083b31d2504b675e8ea51d7e3b3c76040cf8c82180a032c7450e91011e02380650132170a032c04700de00449c087f10ae6162c777806508e213ec54440bb9c860052032d3810fe2026403283bd0e5a1974238868a808f1fc403785251c860044023874500ca1cb420880bb09720f944c581328177004403780470e8a0194208812d270247343f88a6b1c86162c23887ad028251f40e282d109fa25ac67e813280cb4e043f885250f6a495c238959d1a0a182a023c12d00de1fc453591cd008e1e6c06e8e43059a05443b3947f23ba5a7c0b68065123e0e5c05d80cf1f2105468e68e43026604b403787f114d60b3400880470f360374b4f816d123e0e5c03287b505c605448ee8235046602ec2e282571d5a03c48218725207917167de8e9f1f863efc4368de080cb04b472180dd2d3e0e5c48f91cd02da4e043f8806f0b16104426c84710f5a05040e28065000904b69c091cd0fe215cc0378e430b161e343dc925728fe11c4396868b28fa332c0b4812d09fa3d24099915d242d170e3f883bc89df17dc18844e7817a021c23885710b590ef62b983bc88f33a8c75882571d850f962b984e68623197434442e3845662aa165d8451bc90ace2de85c50c99050e2c7855e81b32e341a98baa810727bc1a98a1280b738c487c841521fd012e01b809914e215fc02d817302b602f4025826b238e1b92025c037013229c42bf817302b600a432781b70c22267c8e3814d00aa0164025954f00d2050c0998229046601bc0f4823701b211b404141f5806a443a041c4d7056607d41cd82cb1c9e3b7c76d8edd1d9a1b2c51e808307ca2c7a165c2631e9e3bc472f8e7d1ec507d679d8ed529e20b8a06cc57f02e6056c8e382b680b729c405e816b01b204cc119823704d6016c37b898908e233d48e3847108d215fc05e84bd15165384ada880080b7026405e816b01b204cc1148a7100b601bc0fa8583093a20020fac1f52c2a4a4415b428fa35636d202dc09902d629c42c592df00b646ac9328a372739016e01b8a7125be022402d805701b202f40b5826b026608dc1198229043a09bc2bf81b7049a0a3c16595b50a4a11b4c8488550ea2180a165d2df0b164a44302939c851f09340db84ef09f615542d496a5097e11e465140d981b20a3c678890b2a2a581c06c828f006e05ac538831125be0b2c99b8088862329c405e83110afe026414285790ab246ac23187bb071624422bcc33b1b690a3e5388469238e0cf4a3f960f1276338c674825d19dd036601b809902d629c42bf81b7017a15e4044802725be130406c80db0b320a3c2e191c729f62024a98960f0f2a2004634867a8b874b7c2bf8099017a33c4485893b0636127425388008af3015402d8059013229c40a18297049a170c23484710dbe177424885792f961b1c2c78583265624ea2bcc46908ea05ac2bf87ab148615e499b45c392165c9c5388cf10622170c165933686230c4467445c38132050ca8a8a71006e15fc8b1805500b20a5c0b580bd0b5e3d5c78b82611e6d16be04c98e90dd2) (ReplayFast.packedGroup 6 0x3dc082811102be159c1bc800901621f1c5bc915f14e9057e574832306fa0e4a088c105032e2ba2082c0f7020a057c0e38a75167a5614088807304622e420e3c0f7020a057c0ba856700de138453a8323057e145c89d8111054e23545c886db264a5b220afc4e10ce2071c7b24105833e13843388f65010e471c17a40f79736057c3a1815305e2057c1778011066e245c71e8be30b1e0c645c48365020a52745ea84bb095a03dc3a08521090e248443542f182be60a2177c0bd033e065c52f8aa31c7a0bba0afc15f067202f41788b9a8673057c0ba811b17360bc419c8be329ae133a19cc15f17360bc400480ff06fe0f141c982b1060a32bc05842f189c2044471e8bc317c62d8c29d415f80220bc457c81970082057a19bc0bd1e7d0bc61788af885ef12e45088d1909d50bc617b819712160bc4c8942f7810e00441ce8af885eb51fc238814483cb07940008eab04aa3aca177c7eb15bd0afe0d4819b0ce22c440888aa285130a241df8e0a8513096c1308df883cb079419c4231913244f2112c0bd079107f60fe825b04a6419a110c4fb0bd5086613085b683fb4054130902a83f30ed405e41f5876e559a0f9d0dd2096095c7e641f1889a5d020f7d04904ae3f22084c4710971003e03781090afa003c34287ab08e211a40a28169034a6144b0c8306801f011c03780eb021207bc0088a0d3226077c0b480a5014604cc2be846308da003c272875d0ed207c2007c13303e612cc294800e83e71634c7a884b0f52033c305885508061b0a007c1330afa5c1401381f30a4e02140f881a70ea2003a0f9d42b090613fc2e886430f52033a0f8c7bb019e25ba0f7c109097211a43d5896b1a0e0bba084ce7508e21732040c47108d20202075c0eb021211c43d585cc8213042425c801b25b104262be846903de00842a88d4b021107be238846903de006c2ea8471000a363c12b8d1283df11a44b581c5308507b6c2881a483d700443ef41bf83fa06fa04fc09f0979063e0c78d8e818f163c34a87dc8077175cb514001807641cc153800121da437c87886e9033500ee2e781eb20020004876826f206a3cec0638e29009e07b485981f9026607c4115804121ca07bc30493d51d0a05b48d18ec110be00ac08e881d00f2102c20a803a83e3031c71481ed026607ac80090b303f200048768fb5047e00b413c827b21923a1416e95c521be2164356884f21aa17b488141ed83da08d409941ed818e38a40f68fb5005a07ac80090e503fa28ea0f7c0c71c5207ac800845506f611b486f41ed844e04ca063c00121da031c034829b0002034441689090dae066a0f5c00104ea43b2063c6eb21e100ee38790d48003437c0f5803b03da400410c90e5000238a40f89073018e3a140f784a30af2115486a8bf90bbe10540f941ed800238a40f89073018e3a140f584a30af211548f4837a807707040f5400183e241cc0f5803b0002581c87281ed1d0a07d439d900121e20eec11090b283eb067c05e90f083db1a4c0f58001007606cc04a84a303da607cad8837d032e0f3a0f6d6952786067c0f6400183d607c4349800104620bd4270400183ea4004112805503e207ac01d81ef0d260cdc309840b0856439417a90d50bbe000422a84a283eb07ac0d981f103ea08941a58055007641cc0f78d851b0e085c39d96cf091214ac083842321665cf4285828905ee43241a19027073e2d52112c1f103ea07acc038e15200107d60f5803b03e241ccb0390e50c0e07d41168217216640041108e85044a43bc15f88e9239e4ad498a4225b09607aa110c1eb0f7a218446782bf2a2643ba0fad8c103d507c60f781eb0bba08a411582131c52439480082472baa218446781f121aa177c20a862a83e323840f541ef83d607a40e041eb9f6a07ac86f81f503de38a402a81e91b0a361c30990e503e2081c110900083df08040f7855683eb361c6c281eb21be07d425c80951e7608947148045069600dc0b68a7102d20c0c232834126ae5a8cad884990d6908962f1900103d607d483990df1f6a00b411297da8bd707141a083028bc707ac0fa827f097107d67da81f51c5200b486f81eb04e64004aea822590b2213c112857988da010c9ea41f583d6015486f81f521ca08dc30941f583d615e485985cf21be3ed487888ef04ee0874864900101be025401b80a710b211b442781f521a915e62e785268aaf41cc139900083d73a142ab907303d6031c7144225a8f643520f5c06f03d5088624490b283d7437c01b85570d2607ac2bc822500b2088417a90b3097202640228d851b0e029c2e4857f04fa075c948828f21922e1c1a082d7214515e60f581e90aae12e47428fb52002110c73e90d483d700dc2f18fb50aae41cc80081eb1d0a0144ae08859113a12e404c80450d2636146c380a7301e110c22a857f08c6435414b80350bda15e41ed85c90816390c4f245e3806e155c25c8099008a36146c380592d9e1ccc01384330846041cb9e87450a15155e34985571c52173c7428fb50266178c0f4821d046e5ef480090e500a21784c5945e38aae38a47428fb52c0204cc87281e9043a178480085eb001630dc2f145eb83d23a148008fb508da178e0fb90d48aaf01a47148e850b9e437c7da802d0266155c0f4821f0d5a400473790d48aaf3ed47428e290b9e3cec09981e902da3b0486f802d009a))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea11dc019002a2ed4112d5d9171d0866037801900d6069c10c8c3d16122a641b180ff02fa011c61f421980d60f4c00c806b069e0d740d385250aea162c4b88b2925c215844478bb1230a011c59592372daa19c42b58b2500022c9c052944b0b922572106c19915d902fe3c6815b0b16160454485a502e600fc9d240b9a7be0da417d406b80322e7a009cbb5002601ac8a388d3234248b48a580bf16fa006400987bf00de20044a9406b976a4f840ad8bb517665a1490e806b15d9004e1b78013041a01bc0cd836f0b022ed410c87c90f4602e40548c03193a2ec210cc20d176a282c5938511180508365da858106de01bc0cd914711a608643e480b90419086610c836f002508665be914711a64adc576420d8152529c5d840bfacea450c59540b98f9202fcb3780b90bad07f61b0830902020ba20fcc7e109c107d633a8000838f1f244b9966e837f13f4508826d183d068e04b809904a228320cfc3090241065e37786f121c5057e37a97d8805300a425c414f80320e42094c1551025049e2e489ac81f3056c2df40f780322e9a065c01916f5032608e8f1102da3aca05ec4b9008202a4107816d0163544cb4e4087a3a60a04bf080ad20ee405c82d8eb301aa0b9a010c0ff2561006e02781be8033006c05e83bb0346006200dc087004202c400d4021819200840658d6d0043390c01097ff01620f64bec8f5c819302c404381f51e25021e00c8087016239d40d18128810f00640d184e68037068c010815b032e067c1db83ad1e26063c6b497d502da2fa4079808700de11a423a84bd15160dd49c583231802053c00d80c881e7171c079815f1f7503ce10c971481d7086484b401b81d6138415086d88033006407b801b00420dc405882b1078203cc1a187fd06221904277808708e207f4121852915ca5d9a07bc01b0032008470880b1024e08945088d19097201141b8824d0782562c07987fd0b324b240cd924303fa056c2af877d0f2a19dcb6395e10476090c2e085770502607c07c83e3019e03ac07b893e824f0ac400c41119cd2098c749401b803200843f9837128c50066010801900361fcca5040c980420dcc093401b8042006c0fc80b101e60d0c106801902b60d1c2a7855525925f540e380990482021c238847531fa0fdc21e8111014a016c0648a7916820c2c5be42418162006c0fc80192b16071c112816d0336083408886bb2ad227e44a08461023a165453041118162006c0798019044a00840fc834301324b2407c820d2faa384405280c9024e24fc088806b11ae294462c8ae681931d1434f920680370084a508019838e02c4010801b06e20e4c0ad824104962fa400c878d12920f0c0b7866b010e11a420c80a5058a36c406440198042071c1b880b11c22083400d815b0482092c134826d17d2084400c8347049e097c052816309c21afcb0b8409252224fc26786712249097e9cf84af25c5093e010820d038e0dc41c9815b00320d1c00d80b11c2209040b682692dda5dac021963904be1aec127425f9be246e466394d28033071c00d802106e2056c5f4821101620904137826d0ab2066c00c91b32ad2449200cc0211c2202c40e38371041a006c0ad8241068209a417c855904de09b400c926f20c60234127c3a5024d00660108e110162071c1b8801b02b609040cd8be9042209a4137801900120e9428a8b4f0d3a2d1200cc01b016200840e38371041a0e4c0ad8be904223844120816d068210240cd826905f21e543be854f0aaa02342d8976b003203ac49f863f0ee603de38c80f684832fa41a4878d1cea08465338688841b00841b8819f072507f60cf8224838f1ff4a5180208033056c04686bb0e6633542bf8019117d068610681fd128a08441444105820a0002094c39304d60892058c0b10381041687586cb21e902c60588371004207e415881a31ea102c605882b106460f02058c0bd0162068c01040f780d604442b188d311aa48b48c2987102522ce44bc8b2e81631044a3f88e11c8602f400d819702da0fac058834330ba34ac270857b0ce20414075cbd100d62bca058c06f017a05b41f5841128fe34ac0cf819702b610342de85bb0b7247a44708e430fd601041dd801b0366066c03286bf059e52dc00b80eb15fa140439b80f70efa0d044a780b10d2624fc035811111a648b43e08afa816351fc208894f15fa141469591e911c206846319403015224fc03580b102210686ade8294822344fc0358c9514bd03de0b792cd08ca0682075c5290112090407583d113220a046b240eb8a1a13c435f816d1a56118c2f5894f01d602a414a8693127e0b0c46c89030f4e15ea075c93f0a521434161806b0163237c4168aed14a201d450d4021816203dc06080eb022200847dd8f1320f2471c0afc25f0001044605880f7018203ac47081c128fe103420883230b760894014816d01ca0fac49c8bd081ef03dc075815f238e0bda07bc0410fe63da2075c87b016203ac06082b481d7006c2c083f5010e19f4051824f01d503065cb835317b502c6058858101ee3bbc05880f70182003c0438e74818321ec07b81110181057e25c800f010d044607b80cb016103de3f980b181ee02c400d80bd00422384a3f816d08220fac270867100020d4c5ca8105854e2dd2010c01b00420bdcb8980a3010d02c607b80b106a60022058c10515d2) (ReplayFast.packedGroup 6 0x168c2d2813b003a29640a896bb012a017209dc0bb0e6602342008095076a5d9c23a81b4812b13e425d91dd08710186244809500c204ec294808c80c302540998061048a0e3cb4a9749012a0e3c04680bb02662abc176906e871f0254099957f048a12240b784af08e21bd42d284232b1a25ac09cc0370272082e0e587410561072e3d593a4836b46dc3d791c8827321a403e409580c20914244816f02d204ccabf801d041606d409c81cb080611048e0809508ea0fbc2fc84ff080256f41fd91c503125bac34341398dea563409c41b5836a1222105c489003a04cc6a88529003a04e4103ca590806025423a8043014d04e60b7816d02d211c437a85a527da12f48ee4061891205bc0b681690266082c6a88d4f20e2471409c801d036a01842839549088211d48ee85f90dea642cb9141b58a520072030c489003a05bc0b491c5036a0184200843f0a1617e442a4061899a122400e813302de05a48e281b502da5cf410384c703324cfc1c7949b012a018423886f509610186201815108ea010c8ee85f900c214e4b9144c7834e5aec2d295bd14b1081e0b68321028d04e6abf81331f1e12240b68eb30062353c6a8813900b2417c3998207023604ec097910f2e7a214416a88830629082e10584af848a04ccabf8752884f05bc0b6816908e21bd4ac684af23ba109c25ed3b70f5e5c8a257c4710dea061e2d2945c803b004c0c3801d080611c4515448982663c4479b820b8dea0bb2102c2b10eba0dda100d06f0d9a43820ffc20103fe380c1028f8e83ff082c0ff8dde8403385c7d0820120bd0de675f90d3098a43a21b8c3710cde0de20cbc41520d900760cb801c890f1b34365907088c338ac86b841521cd11366f78ffb082a3ffa215d06d098e420a201c43d1542004a06cc98701b10fee25c87ed0f56157a1fbc41500250fd6208894c87db5aec00943d380de0ac21e8c7810e362af21e7c2b100110f261fe8012878b618400941f58ce207d21e0c52300250efea568012877701bcaeb41b1836242f21dbc4c5057d0ed629184388033006429343b1803216ba1d6c0190a810eae00c854481b3006406c40af803202ba1d2c01909b108be00c822e82b300640ac4131803204c21cfc01912550e7600c951e873300646384397803228a21c9c019320d0e4600c95fe86ff0064ba5437d803226221bdc0192bf90de600c8a128267006409941a78032069a1bac01917fd0dce00c8ba086e30064502436f803231d21b4c01917450d9600c8c7c86c70064555435d80322d821adc01918550d4600c8b18869300645fb4347803231da1a2c01918590ce600c8aac866f006463f4323803231ea18cc019190d0c2e00c8c8285f7006459f42f580322d9a178c01915650bbe00c8b8c85d300645f242e7803230a2162c01913dd0b0e00c8baa857f00645d242b5803229da158c01910010aae00c8c8e8543006458e429580322c6a146c019160d097e00c8b2084a30064575424f80322952121c019072d090600c8bac8477006461a4225803230ca041c01907f6020a10cc26f04d64192106d56909c107d61aa800083c310f4009419f8032247c1cb894e82cb02140094103a86e004a035c5712b6900760f086f515410056346835503e9004e27080130f8e0072009c1030026007400a9841171d0056035801502ca0c2453c4165802603745da806b02ca2afc2b383550fc10596035801301ba2ed40b283551771059603585170269040e009801d02061db45da4153930244fa081c01d00264dc45dc806b002a0d642b383510b3500765768013003a03745da401d80261d04035801506be31345d882af003a040c8f78b8e820701ac4068bb8803b01ac00a835f189a2ec41f68012802b2df400a801380262eea00ac01d01ba005200ec0dd003a1d3416a806b176a040c5c797870d2601ac8f7828d1761040e406835b02a60d443c18d2d055661ac93391a1110a040c8ba401dac262ee200acaed070202a403586c916da2ed41a28bb11d2e12cc0aa88dd055e00549b8823b048500561d5906f060a09cc94a4013833e005400991cd1769004e00e913f00262e3c46f889709c24b84035401d803a29e43e38aec803b29e4009801d044a004c120401d9416067a009c06b041a004c53c821915da01ac0cf820d049e1d145da8015281e038c01f80110f1a0d8c4ba8305061a045c5a0838302ca0074316424f849e2df41068bb500d600540cf940f01c60c240808530849f01ac106801314f108660cf801500220e241cc420d833e00548e6419f89c2067c2ba80150a4a16acada8bb900d607f6338835502be00020cfc019177201bc3df8801002a01ac1aa8f3e802b0054152806a802b067c00a8a79041a01ac0fe836309c203fc035817d0431083600c81fd02ea067c00a81a683fb08340fe819f002a13845da8a7915da4b448ad80a918be2d020fec19f002a07f453c4015803201ac00a801283fb01ac0cf815b16fa637c42b81fd15da1df493e4219808e2ee20cfc06b033e0d7410c8199176a06541278a7909c244fca4d88d32abe2ec2127c219032a29e4035819f0f0a215c5be419f80d608640cc8bb5032a055454c85170486067c5f3424395322ed499f915b01520ec46a4423b80d60d445dc421980d60864576823b14162e3cb498bb8847708645768019002a2ed411d82419c7a)) (q (ReplayFast.packedGroup 6 0x2c69f3800f23d902b6038800d0df21bcc20140799e6a3ce44f48ee880e302c400988e1001a02b4236813303d201e400081df04de09a413683b31c4a3ec47fe8e8100e212a2058c06f001202c405e80c7019302641da40c7817a02c4056800d00de0024470813303d201e4000800f079e192c3df87cd022a30340bd40bd817a02b42368f36817b01e4056846711c20044058846d08e6003403780090086028c0b480bd04de09a4135826d00ce064c06381a7072e128205ec00f141a050c1e740b191c202b4236846708e60034021813300f2162c9e980b1034607142608a0d037e06dc01340b1815a11b49e9800d0012168c1f188e1008604cc03c80dd0c965cb49058cdf0a0e0044051819902da1704a27817f024e0e941648a21287502b64708043014e026c9ea96ed001a04cc0f480790002076ca6d81df02de05b4214936b022a102c2ed806f015a16948d982750fa21824c57859c815b010cb7680791ce9021ebde826f03bd00c62aa854f0aba060a006c031001a01e623a85f900de018a019c43f002500360068403006217bc019800900623cdc6bf8d7d02d20c1a019c0310dde438a006c033039641b4037803100ee41c47c78e03040611c434682b90d1617dc83b800d014e00fc3008eb2801b00c46a7800d02be41e203bc4710bde1bc4031c68b05721a32019d47f00630fd4018804100ee03bc0318385039605ac09c801300f2083c019985d02de0c0c0b48463094e129413e8a8b036901e60e5803100c60e140b5813920da000483885db1c06128c145845520ea05445fc86070c4900ce0e59017035e380c0b5906d005e0f340188063070a04e40099071008201142e5804d012600cc22a8bf91136200c06980a32402120a019c1cb0b96380c107816b20da00c4031838520e20104005816d03ca02c401981e90342474404385b90526079a019c1cb1c06013480b816b20da00bc0188063070a04e483880bd00f200cc06480d5015a416a058ce0320da41c440d889d01620f720b5c8e1006103be0e58d4e80ef072c6a8406380c600c40e5807711c241c47f3800107de3b3c8364077a3d200c2031c03107ea110cc2e845523d2072c1d74031839627e468c8a1107ea00c4077861502e205ac0f481ff00ee018c0e4801282e312e4018827f1d6603bc1fa844320da27e40008431002601d43b1806f06ee0f1cb4e9639196a60ea0b5ca111a3212e4018827f1d6603bc4fc8f8f005a0fd4221963702d62144429883311420bcc111905b28f201d4009842102e1088e30a82bd0cce17ac11142f39d6641b4000806f06ee0f1cb4e8cb5226d09fe0b6822384fe083a0b8c0011f1e179c016906d1a322844759816b10a2214c41988a107b6088c22a800b02e1088e0008f8f0bce00b46f980c91146244a0b8c2f3044505ae00097fb1f1d03be00084b900620a0483a83f508863e3c2f389f9005a04e4265820314961092018c3f50972110c2008013027227e47f383f301323464508804501de05b401f816b02e2083c47d98e9051e0a1c334879520f21bec33b803081df004c03a8eb31f1e00b425c80012ffa213442891cf106603bca3c969d20b617c4389882f2baa41d2200c9f907e600047c785e707ea12e4221906d08161004211c67309c110060168b1487f7153418d43f589c20a9c83743ef9c0609546fd40c98192417a1dac583093a0ac21d8d7072f550e3e2be87ba85fb1ec400442b38b0214da11eccc51af610546c042078afa12743dd41cb854e13820dac009076226e41584197894e004a024c19700de074c020815f040e06d413c826f00920deca6d85a502d211943e682b080930124051846d03a601040af91b10366268c0e5855d0f0e08f20dac06f032e074c020815f000206d41ef423d902625840b1950e839701040af83f48093074c020815f03960fd40e580412dda074c0af85490f52536c2d2816d2d060124a2e41cb8082029c04d96ed03a6057ca6d85a5096246cc36282b082bf057c23882fd2b1a072a0dac8e10369081e0cb827b0b0e15e400083df036b1b2c71590031d9e435a0cbc06f054e065c11e805d000212e43398443075d065e153819700820a9c9ea857908aa0eba0cbc20f0b4a065c470945c832f115423683ae82a3121c83a86d121cd04ee6e58f39082a3cd209cce03032e41c2076d033082a40ba04ac4e1055a0abc17d408d8e820f4a030d0650561015e77e816d1d5500c602e803102660bb48e18a0f1f1d00c6018813305da3c42018c16d00ba000409982ed238601146a88f8f1d6612e42f38031013201842f885f32c720ddc1e38f932d3a221c65a983b014a44dc08d889f114220cc42980ed037a034c03980271c06015c046843718d90186099805d238612e404c816f05da354417b824d1d6601140b48061040a160c2e993d907161d2c780870d0566170c7c9840b0b2e0f1a030c13300ba470c25c82ed1aa2000405d85a30b4a1fc43ab820d09c20294100867100fa0a041f98b4c80bb122402e86ef00c217bc0b48133012a353c183409580ba1bbc1764061ab1a35fa02ec13300ba354417686f51afd0176030848902de05a4099806f00ba025409c813b01460bb46a79017241a1eac2c182b0827729c4818413988e22abc219842314e2001409c4095891200742138133040d0176037848902de05b40b481330316) (q (ReplayFast.packedGroup 6 0x1040d98013096a12cc230844d00da115423d8651016202b451e80db11ca36e203cc007001a01c4b1d8403017a17fc0b3807908aa1294009806d016202b405d970680f301c4003816700de0104a3e8079017603ea036c071001a001cb1d8133042600ac00083df009207a4226806d29f902f62068006809300ac004800d000e01c4b1d84030266084c0248104816300ac0008009001a001c038963b0266084c0f48e231c56389c7168dc10bca091c36591373056189a056c02b00020024006800700e258ec099821303d2388c7158def1c4e38b470783cd0bca091c32886cb035a2aa203cc00d00e2001cb1d8403001201049ea80a7013646cc2ba81b30016172401581730b4a04140cd402b801a01c4003963b080617ec056847100c50026038800d000e58ec20186ed001217ec23893e68013003403880072c7609e413d826f0266084c0f4800108be00247118dfb1bde389c1e685e5035e194c04980510c1256ec42c8865113a2324124870d065633e48d497251c5a370489b867329f9002600380090819007604d83e480130034137800700e258ec099821304f6000422f94db009a09e44b091b10b7a17fc1ef802b00f2002400e4079a15a3b3c7f8402ba05e3b3c7f040098126002200ec007001a01c4b1d813307be084c0f488591036167422695b302da3a92004c0010ca60f7c4188865113a092419583330012427cb9282d1025a034c015811d01d1002676783dd1fde5c9431e4007801a001c13a800d000e09bc038842d003a1b9c03c800103b61f440278009079a00bc0ef839104f602c40f4823503aa09e42de85f112ce02dc16e81cd10b2213c43280bd1efe194c0498249100e0cac19980d305a23e7a05ec259136e40e2058c00d000e09bc37380790266077ca6d80b1001e02f42d28e74817b0f3c362885a816301e4506941502d205bc0588e752fae169415840b18c1e182c3dd875d0f7101e62f780b0803b0034003807108061bb400e97d908e2011ca2e8402803b01c4006800704de00040ed81150fa23b3c004cfaf04b240ba003c00d000e00741368008803b003413480068013003403880bd080604cc0038099047e02fc037826b0012471cbec84712b1a0bf424e972b2cfa1edc2d2801d096246cca28954907fa154c27a9491026100260068071080601bc1358099001201e41da84dd056251743b0838e80f301bc0388403000200242d2819b00e219cc03c40bf9bde36e46ef80711c4600d42f68e2b001a04cc0f48d6e817b001c038800d026607a410f80bd1c46377c7158def006a17b4136813c817b0034099821f046a07a4003807100de09ac13680bd00ee02fc7db90d71d0e44cc85a9003219600b402682dd2c1a073205fc13303d208d410f826b017e3e847b68fad2baa0b7476a885d02da220c74e811d062902fe09981e9043e09b405e8077000202fc77495d50b6a216205fc13303d2087c13680bd00ee00042f3802d01aa16b46b7813303d208d403b80012ffa2144419816d043e348c7528ff1023a04fc1a68fef0c7a1c4c2f8816d036e0c0c0b4816f0bd609341a08de708c618e405f84e281ab00b473f80d51cd902f679b816d00af53c48688fb11ffa43847378e80800f015c0568007017a17bc031847121c102f6038800721ae38ac02b80ad01de100c873846108e20824009806301da17dc23c80bd21e5001e02b80ad01de01c400681391c4637ec2f6865501be100c71397d908e2181c099947d2a46018c2fb8e2d0276086c1c9827104e6385c71089a31b720b4c0498e0f19f20b5c003413b8272015c006807101de037c20180ad08e2018c2fb8e2d026607a4a9197d91c4600d42f68def027604f66b78db8827751f4006879b00e2388c13b93d5134600fc6e0881105a2383a06fc0711c4600d42f6800d026607a411a821f1c2e37bc6b781bd1b72213413b91cf01be388209cc0ef00e2003409c8403005a04cc0f48235043e42bc8688ffd0bda013cae09213220504e602b80ad01de01c4006847100ee51f4a9180630bee04e4869813b1d7a05b479a413ba1b204cc0f494bb109a21448e788330b3a3fec10d8393215a0b3c09f909e827303bc02b800d08e201dc09981e9015a018c2fb85d9005a04e4071813b017a43a43038b23221d04ee056847100c65f6417e96f30bee01dc038840b047a01d420a8aaf06f202ec64c80bf03160ce456b8a5b153e4fdc0cd413980ee01c409c8013082a3afc0b6813a827301c405680ed08e201dc74d81871d8903b6238947d00165c8403b816d007e009c9ea809b2366148c50b843f09f2057a05ec9932975015e0778071001a00040ed83e704b200b4817813303d202f409c903301da109495180568273075409981e90002179c1f3821f1ade1f4205ec13303d200b400085e704e602f43e840ef9f6e03bc09c800d1bbe077c1c8821f0fa207a402795c110b2217c40e889d046a259c09e840b1f7662dc00680711f5e05b474e85a51472115489b875d1f7104f6ad98e9d02da536a09cc0711f5e03bc00085e51efe377c0068115082a181c3658133235e07a47b6842511d2218c46683e90caa0e4c1398271170e1a840ea80b706ce27c2077c0711f5e377c00680ad01de100c7d984710c0e04cc03181e90bee3ee476a816d027a3a72077c0771f610356aea80c78bda583205ed60d2ba9) (ReplayFast.packedGroup 6 0xb442a384e1054e10ac26288f130762e0c15f830920b101fe03f91f9234a049a025c00f009501c6038808080ef003c0058d19001e16042a780768103069cc4d4063928a000483882552065011e005800f0b021ee43c68eef032100a61539086801f006c0078a710d060bb400d800f238e29c4234847100163564a3f8dab1515003e00d80291caa003a002c0051ab2094c6be4029803600dc053800b0b02011c72a801b80521fc400d4029815e002c2c080fd015e002c2c08c67003601bc2c0878d0f6e17dc0408062803702bc037800b0b02006c7898eef01e6063c6b4878d0f6e17dc1418062803702bc037800b01aa006c3428471005236ac18382ed1ab100a60ad80288037018c2f785f928ba006a06ac029015e002c50884b91a3203543338a8a81ab02bc0058d19142200a42c091630f1a01bc06a8a8b02b63c0400d846328b903561cb874b07160af4a704029815e002c06a878b0f5600a206ac0af00de002c17b91c701aa003c2f7806281ab02bc037800b0b02471c683800f12d64e94021945d0ea502d62c08d38815f02bca3f91e911c2104400580e5000e2514144879b016a07940b69842816b1384153886d085502be2c08099093a51fc03b40ab80821604a899162812f11fc6ab40858a963572006c43d00260034703401b800e006c21e8013000e021404b86330019025e4fb8006810b1054001407788221eea025c00b3135011e683896b012e1eac789401b9f9a0974843400b8b02002c0db809904de127400d80a5026601dc221846308e20f0c380826904d609b40c980ab154e011c01384f900ce02144e385a5009502ae221858b0b1e13fc2c684b3072e45340388482808f1604005801b00ee026423883c304da118c24e826b04d21c042218133014a09bc0db82b3008e021204dc33f221237347758ecf1e8102164f2807f2d322914aa487dd072d01de00d800b013212742c0807707863bbc0ad8d9f1b42483203bc00b003609b41358269026607a40528099093a09bc0db858100ee1974342847508d2471c3d7815b1012569c20c947f034a021404f84bf046e019a042ccdb1b2a34946ce8d7103ed020e1cd82dd045d01de005801b0132081c09980a504de06dc14d87ef0cbe011c3ae87612a260a7c134826b04da016c11f8163025201a4038819b010a004c068882b11b256640558087073602ba038c1a70095006e2c0800b0132127400d87bb078629c400380a730ba010c03b875d00e101de005809900360f0c03b91ab008e03ba03bc00b0132006c1e1826d04d609a438080a7008661740998581093a1eec53881b7049a202404187130b4a394c31c80ef096251441fe9549047e154c2a684f5273e04c200dc00b036e197404c91c7077616f42fb849d04d62024099947d00ca0b3a00cc00703e610f406a400b826601dc00d800b03be050c0ae82290272004c387806c8017006c005816d02d204cc03b8581057206ac05a85cd0f5e1eac37b851d23ba03c401b8019014e0df404d81ed274903c60d581f3000e04b406ac003002610546ff82571f8d02d615c81ab037608a409c85fb1bca004c38780630dee024688f84152225006e0998077001e08ac11480fb28fe004c048800e801704cc03b800b001e06ec1158229042603ec6f2801300ea006a048c15d11c201b603680068037115400f8f551dda11d400d8f4c801701dc2c094150016024405385c90136007c7ae87ab2331024603b8041028901de04886f908e2018c2fb85f92b1a01dc0998581008e4feca2e80370032564c53384fb0415024606a88e101aa11b402180a7013602440058c37000e50542e485790d5a05ac037813303d216043cd8a0d022a07540ed804d3226394c2d2840b083a07ec14e847b0b1a628413a8f010c1608fc3d485d9064a03c40ba80b5104223b4405890f0c5656e42d9871f1cee098c7bb40d582d603540a885a53225054606a800f00165054a3e8a0d02d601bc0998581147207ec2c683fd0c964feca2e803700320d2c2e493a511c61ea430182d881e30eac0d38f0681ab04cc2c081d3045608a4109804101aa163c3c393a531d211540b4815081ab04cc1138229045610449b6858108221eec3c4806f02d6569c8b19311026608a4109822b01aa02ec2d290a728fa11540a840d58026010435281330452001c109822b036612cc51c80a302b21424282874501aa05c412182cd2a1e009c07880e104b605b4c548e3282b311540998227042608a411581b3106a13cc0b8815902a105c6a6480c304f204a20b5c7b502cf104473a415fa256392c20a911882bb412c88d825b21b905466e3833e828758ec0ef413f89fa4c9a09ec26f04da124a09dc34f000d03ee47080fa827358ec470843c825b1a2c0d5929881f704cc114822b087903be38084b104da09bcad440ed887a0fda074c4072cd5037e24f801281b7146441c84c8810715cca0740238046020a06ac4052e3d034eafa85c8817f169448540bd882a132c37d84b68163110c0ae40799f26098403c40ad856203ca03ccf9304ba3f22036cdff04b601b2038c43d00260b6c0368263059501b64fd911080b70ecc890404980b60782015c2c109c100368408415210d002672e819a800f003403880072c7646c405e85ff26da01e4003806f017a17fc00680712c76100c024802b00020024099821303d2)))) (q (q (ReplayFast.packedGroup 6 0x60820a2c1db1bd238e46fa826d04de17b401a8dbd1ade3922090c4f70a0e04b200fc17d003e0512076d5b5056101ae03582b0803f05f4090800b003e0c5cb1d80ed08ea250c34640ed9eaa37440768f4c82fb04841368e5b024209a41378f5919ea33dc77681230cba471c037826b065605d40c7817f03463d0c04f8f5527fe3d6c793871103a1048e7ab82b72c763d5436584e08243072c78b411f80de05d2078c575078216a2045c2ad09c101760ce834300290096077808a802b017401280152981009600a8b3d00ba0bbc1548025172e226489f402580ba0bbc18682a90022009406e8ae90a7e2e72012c18b0296038c08f40238152317c270401580de0604005805d03360a9c0118b97227e237c41680f1002a0ac43bd97750095005602e819b00462e5c645800b002a00946238225030220fc3df80a9070205f2078c05d0336008c5cb913f11be20b415397750111009602e819b00462e5c89f88d91206237c44b88d5230a145c1538181063e002c33885672b5e608c34986210242009411d80f101b260f2090c19b0ce2002c1aa97b70f421e941ab87190efa1dcc49782b081e32e5c02e877d125e4f1c1ab8d0f051900963df81a505624c8c3cf40238336060418f800b002a017406e852500460894173837f0ce200941ad81230936012c1e4812d23060f540788719068a144c0f540258016089406e823b0ce20b141538d4313660d5c059814b0519008e00580150046048462380d9001600940cd805d0a4a0a9cbdd888d2abe313c091977709360f240cc936926b62c42012c9fd06ae0e740a58b10804714940cd82a703020c7c3a283550ce200040ac80230ade0e9a011c671063e223c449918512061e8438c91830c42608a00ac023001606a41748bf30fa600540128b968353002c02e915b03522e5c28b85652aea2354455820504620a9c151819b044a0a34323867503e6582c6508719098a06bc1a241a988aa639c0d4817501b200020c0c02316f1048606e800b18c100960c080dd17e9008e037805d03360bbc01180dd02420abc0128b9c8243048457482ef004603740cd805d2d3e06641578c6126c6134491580df189d081e99880328243048401182ee8243066c02e812105dd05f658880b3189e03ec0be420580d204d20fbc047077d02be22481f6807b00f4acf80af1232629c3ab8b1683d715ac459405d94ea017405d8b9680bb29d40f582050266081417782a30382036402e82f6840b01a40b2959911be20b4177806f03360abc06841eb94ea0bbc102816d03d508162c98a7505de008c1028b7883fb18840fe42058a5a2b720fcc415006507ae05d802322ae2de209ac0d9000d008e06c8022811f19bc2704023811e04d43d18a75172e01bc0114135972e2ba41af806f0336166c29988f2811f023c184813503d60d5c9948a7483d72e5c09a808f06124f843838a9e826b2e5416a8b970ac6138466b859a811f2e5c0fc808f026a2e5c28794e315d104d65858c53116a07ac62a408f840e07e45cb8205011e2a7c62980231fda4c2c62a408f972e143c91d813506c2066c047930b1739023e0478c60840f07e400589fc83f32e5c2b381f8840b06543e4932906ae48ec48d8bbd10d60154003405d80ba41e2101c3c90259022e045812c83ff1884096412186be0abc18483a9111a4684c3280a9111e22acc3381012f7e14f429998f131be04820becc4f18c21b140a9c3c909290486005817d2eb6313c6308c4701be4e6a011c517061204040cd82af275a44fc09a812102a6235446b88df06ae0d644559289105a049403481ff0016008c03b8b1102aa0bfc6278203188e029405194ed1025080e2b2978e83ff002c1aa8c6083fb0f540f041fb88d60e24bea41f7879212420f9c56d2795021e043801a836306c40f041f189fe18620e7c327039d07b66dd81e082230444740403b82ae00ea0f3c00b03f9079600582108393145487a41c788a63ff20dfc26f065106f62a183fa80631524018401588aa00520ddc289000d06d62bf81f0835f1d1428f41a9801606a2060c00b0181008e00580228357002c10641a58f7e0eb20d1c00b09dd06860058310833f002cbec41938016265a0c7c00b23c5061e00591ec8307002c1cc417f80163caa06cc00b01b105d6005868c82e3002c276416b80165f2a0acc00b272d054600586dc8273102c259413188160fc2009c441002504b621c801281fb10ec00940fb8932004a078c3e1002503be31a801281ab18fc00940af885e004a055c4350025022e1ff8012811314a400940818016257203fc00b26f1003e00798fc80ef0d540034071a4aa4adc29e88a908b5014e0488e448097192c0094047894a004a00dc3010001002e023801b0016003c01b80450b0201dc3f78d390fe2012c4b28a11097208143d4875f0e4e1d843a8872d14e20264490831d25220a3c4258f01117e5784394808b0bd2014a025c0470fe216040078d390fde002c022801b2c0e01c43dd91630192012c29781c7033d012e005800f00e2011c3f887ef0b021eec06480e5003600dc3cd804b11c2029c9ca95a7081654440f284e10e4a0a9c2154071b096006a025c00f0b0210443dd81c10036003c005804b02da134c02280470fe201c4055803701461dd422a879b0f121ea4072822d03ca1cecb038037008a238403f8089002e) (q (ReplayFast.packedGroup 6 0x22ac1fc8901274e004a00ec38b002900661b293090691005e026816902da00b4099800b0022006400e86f702ea056415880a508ea25643a084ab30ee04d411b8233139e1ddc0d384f701120e54c53801710890076016801d028600740168133009e08a4470805103c1013e00e8019009a00b4270800b0d92021c15884ab01b1007600c804d005a04cc005870106f6066c15884ab026a0364ac082370002045450686cb02f61f3400e81c4803301340b7816902da00b42d285a30ff6162c00c841103be002c0ac808130ed00663fd804f0b1604cc008800b236a26d400c82372c76190409a80f9058e077c35f830680331fec0278133236a03748c187770a0a1cfc00c822900822384a7d801300a301b40ae40198a0a066c05d813303d2002c14d81df23ba05d420c8019025a02940858069043a629c068801700aa2744412882d1a8209e4916890900ae0304049404f826608cc11a91b10ec200648da91dd03bd0136016802f1e3a0134037819f02cd0136037813305c600bc78e802d033e39d2024c0371ac2629a017c02d026600440178091001604ac73a402f826600b401780510c8239d4238847514ce08cc00c402f82de05a4016802f0aaa153c2068e7500de01fa017c0a502de05a40b6802d026600bc0d38591081a0cd49068e74805f14b401795810772106473a402f8bd25002016c133009a08d40278007005e01bc135826d036e002c09a814b017600b42d2804922f204f40a080930d1a11d40f681e1000602cc03a8a50809304cc026806f005e00b418f85a50b16002c35f85eb028211a4346402d809e04d41268133009a08d4017804900de00b40db85251e3a1dc40cf8443019e2152016c02f009e001c099804d046a012403782690536068c78e8443005a098c20b404d84d204cc024804f047e01bc09a824d02fe09bc135802f00a606fc0cd81c904da01344f9919d00f50136099806f04d20124017804f00a608fc09a824d02fe02ec0b786210336002c14d804d088619c40d5931b179a2a1407a81f680a708fc05d800b0b4a012c0018075056a01dc542404f85360914137806f033604cc11b805300d205bc0178a7103ee0344413886f010620b44848825245a02ec01b98a7037e09b4b6b826b036e052c119858b009209a404980d9049a079402784630142030600580c106aa2b6412040c185862f8c43c8b888143077411082f8809f5b5cc8091b9009d020ea47810480a709bc136802f14e25b5c05d826b036e052c0998233046e00dc034804900de066c04c82690536169402981630105024e049835506d1024e0058bcc8107066c122800b01a2209c416886f1212013c33582670dae01ec1aa8a8517c62f342688b8880f7090434e836880a705a404c85832ec61f7420c804f810e0a7c1d081110106071a017c133013205b4135826d00de06dc005802f14e200dc11b81690252069c097816500f6049c01384c1009e0ac40648218809f01bc0cd826f001606fc38a89c3027236848938e65013e4492017c09904d609b4037826f0016013c0ba80a7008600bc0d38591292204fc18184f70a0e26e415880530126125c25881ab2249014e01989ff00a500be024813304d200bc193823e805f013c003813302da05bcb37806f02ea0124136826f046a50244f18093005e125c06484b1089e4492049c133046a01bc0278175000e0124135826d04de002c14d91ab014226e424a82b1009a1024131818307363eaa027c133013205b4135826d04d206dc0278235014a04a40d394092d42009c0839220809f09a40998049047e0264135826d036e02940948327034d0126099809902da09ac136826900de09bc0db81d3045208ac1138041014e04a40b480490a9e15642f5804f034e5024b5196a105d5013e1358133044e026402081d304de01bc136816d045208ac024816f014e013c2d28091881a01462ff82e2809f156418d4049813201040b481b70252029c003800b138600bc23184672356078402481c3036207b403a839b009e02ec1b180b3049d013e4dc82b1012100be0b7816914860714281858b028e069a016c44304de013409981e9000e01bc134826d04d605b4049802d1bd238e46de803500a2035a016c02f1f92445488b8e8f005a17846b7402f848a002c01782651faa21c44f492611fba31442d282b113720302017c02f009e51ec06b884d019a3a5206bc5ed28f635bc4269129019b473cadc40939bea40447b9900b20263a9c30385e1082a4a8c315404d826607a40038621046a087c35686ff033605140498d271fea3dcc694900b04ae00b47f1947b04da09ac42888531ce605b48048883103a0134753839b023a56cc187840f08260b8416f88c722ed024e09981e9043e1ab437f8145000e06740f78133000e1ab437f81e9043e05140ce804f005e024c13c827702f60754ae08859109e2194066947b1f0d03364f880b7865604d2049c02f079a04cc11a819d12ce013c0d6819b043e18840f480b705ba0e6c0e6885d10be06044418889065e00541b6834305760334349827b0daa075447f809302ee05e440780d7023a0c4a066c29901525e64066419d826608d40f4824504de09ac0b6819d034a00bc0c041a5809e57540e690c305ba442a0ced0fb1f9242ec76382dd0736106a0c0c62110b2213c0cd813303d251ec132886f1202) (ReplayFast.packedGroup 6 0x1404c800b010a02fc01384c10012629c6d5809f0075002623a80070056007423a800700560484260800500ee018c32e8477015a002c27f83c9013e02f4070806502da03b40044005805600143a9401d811204b2002c02b054e001c23a800d006e11dc05f80d101ae06f400280d318dd003e84d90790f3a425a003c007026608dc05b801c800f001c27082a70056423a003c4e1009a02fc02e80070146003c4b580a52c0e0e14033400f8016138402d804d0bde00c4043844b0056071400f40078016138402d804d00ba003c003405b8b16163c030400f80560012003c04d09c217bc018805d017e0304335857f003a1884015800f036a055c0aa800726d2101417540078016031402a805f052204ec003835706a6097c191986722ed0136270801d0056028c02d80cf0142013202dc4e1054e00ac074401d89c200ac153801d1ab6356402d875301d206cc2fa809d015a03d202dc05b00bb17bc072405b805600748f484b6803b00ac099822b00b600742e6405b805604cc115806f04de021c02d801702450076099822b001600ac0ef85ef002e0544018806b003a419200ac05d0029041e3649534820b1b244ff40fb8d9212c2076c6c901d901ae364806a80631b2401840f983f6005207ac4e9002903ae364841e81cf4a4c00a40e58d92068206cc6c903e1035e364819281a31b240c740cf8656267a066c6c902e90326b40801481831b240c340bf8d9205c205ed7ab002902ce8f7801481632fa400a40ad8d9205aa04ec6c902b1026e3648182812f027400a40919c6e0052043c6c902fd021636494c4801f1b240074083b12e0052040d15d002901fe3648c1480f71b248c54079a4e2005203bc32b238d01be126801480cb1b24363406382b60052030c6c9056101461c18014808f0e2400a402b805611c4030804705ee05b4052846d001603641f59513077a03940c88939057e13840f38bd4808f00ac05280a300c211c402396b105ed011e238802b01b2536a015c0a500c211c40ad805100c6581c015858b1102011c24d80bb065a629c10b822d00ca045c037838b0f26538435f929080df066c0fd80bb0b1601dc037406580aa11bc03084fb00ca185cafa833d052d01be15398a7022e01bc02b407783360a9c2cf85a11e4101be0058a1f0b4e357c142867129ee354a015c15b00560194231846f14860144423806280cb13ec03b402b80c211c43c9802b00de01fa015c7930a9e155402880632c0e056c05280a300c211c4022846f00161c5419e8065032e03ec0cd82b1054e00ac83f9097050e0a0430b867100ba04dca7b406580c211c405180a500a2018c0e0833d0f26002c38a9607042e08b417c806f0016066c1588139054e00ac245907f212e017433894f680c701440ad80a500c211c4231846f0016042468c8a1125220cec3c9806300ca01bc056406580c2056c440849b0176629c02c8055052e185c292805680a3056c238846d00c2001c02889f91a32284403c92910f26018c032888103360a9c05f80ea80cb002c07980bd0159018e030800b032e011c056405182b60294051806108e2011423180650b2201741c4805105ca039c08c91e9098217ac031406582b602940308471008a118c237846d001601940b691e900c609340e086a50b7201ec04087150106069cb51943105d5020e440849b0b4a1b1c015408188c611c4237846d00c2290c040846308de290c94892cd0b1613fc03780b080f7056c3c9807b1486020627c8097010e07e40424063800e11c423680610376018c25580830856020420a804700fd01968f4809b00c211bc0e08091042a0192048c15b02e6545405281c10d4a08e42de81d7226a5eac048409b88da018444080470136066a048c00b00de0ac43b9406588de028c0308471008a11b4048819b0136011c032409b854e2b02048c00708e211b40308455032e2b04130833e80cb056c0b99515001605241588d3b039e0ec2030c00b00de04cc03081d304265604115846d002e04d40ad806502920dec1588793252101962c5806f002e11c4237846d0266018411595810426074c0d9819b001611540ad81fb252205cc3c987972a2a024419f8dc700ca09bc13594f716010246030846f002e056c0b995150b16074c94887970f261df405d849b008e01bc238846d2b02001c099822b0366066c338815f00ca0304049406188e2018400b991280c3002c048826b04de01bc04d80dd0192018204dc09b08e2002c048837b04d606dc03782b1008e16940a5859f0166002c03782b1017602949958057026902ce3a2950f09ad026e2388091036e04cc126846d013621543a880ce813709340998091001601bc137826b06f611c44dc81b7056202ec2d2859f01661e5433b87150efa155423680a50296126c023824b04d2066c22a8057026e001c04980c129ee026a060c1e70196090429a82b48167056c995929081430cac06c409188e2005c1ec40878ab6279a03fc00b00fd020e23682a704a609840cd90490103065c20a81910df6018a03fc2b1032101ee2c78793038901de280929080db032c07b82410a22094202ec38902c24dfc40940258112009202bc921314d00263848008809f06140c4804e80a70e3400a405180a205b408981b900b901460db8112809f05b48a24033a81200ca026c201000100b62238459120a))) (q (ReplayFast.packedGroup 6 0x111c02140138016005400987bf017600da00ac0030569004e001801301760ad2009c01500161efc1e9801300c6006c3df806c80370434028832101ce2cc498280b103c60af200ac1a70027009c00587bf07a6000c0ca801b05e1003e05783c50159002600583d280071efc0018009001b02bc005808700ce0f4c8924009804e000c3df8009001a002c1e9801b05e90036013800d011601cc1d1400d800603da004c00b0586009c001811b001a069c0aa87bf0f36023c2b6877f001e0f4c044804b00461de438c85090e6e1e7c48e8925245a01fc93087c3192a0d5ca0583468007004c001811b0011004e0438013004e003401585a50a4a000c2c5811b011e366c00a804b0eae1d7401e807d2cca00e476482be802b003401585a5002a1a4c00b8480802b009c016802901fe003401585a5011e366c292800300d215d42c587bf017244840318045012e00941ea8015088e0da2016c027005203fc006802b0b4a149400180690792080c1ea802d0d26005422284910152021200ac0270efe15b40478459002a22b445787c12512248c39b84db024a4be43cf402d804e0f242b6848f02a6111405480548057009c2928003001600342ba81990b161efc78e80df015600ac12f806f06a215b43bf8dad1b5e44ac223803100ca017423e8059029a219c022402b80063c7406f8069001600ac19180311a9a2094a34402b8036009a001c00d000601d4a3a800300ea021c0338e4a8007009c001800d0b4a006c009c00b0585000e005800300260fb4025944105e9004e013800b007600a2001c02700160f04014808f0ada1dfc015802d000601cc1ae804b001e078400983d50a0e14143bb87190f3e01c448e834918220202016c3c107920fb407e804b006a38fc03982fa805300a4006402b804e15b4018802d03fa026a014c19904a10056013892d126222ac481845900520f540ff400d801a005407c8015001a002c08d804d0056030c03a918d09ee030c8c685090a0e13f4087802b031600fc2ba85910082013c40b84510132021cc6c81ba809f06e40db83cb014a384c00083311c0101360058369009e0b0a00ac00d27a2009c00a808f00161efc1e9800d009a03dc013856d0a2e2dcc065404d819202b40439124802b009c005800d0632145caba804d11a6007c1ba922d002a02b2026d3d1001b00340268369009f009c3bf856d088e01fc45496d0809b009c005825f007701ec191400d84a2002c3df800d005600de1e9803a801b003401b403b810e019c7b24037815e007a006c0ff0b1a15d4ada8037001a038c94b883d1056072cbba400d801a587c15f4037804e01d42ba80ff0236130c2b483d7260e036c03b80e319e63d4c0b9859f00c600dc49e80568057037c0784027804e007401540238eee02343b9401b811e021c0e59097002e3d92007c79b003a003c024801b07a61d64182802b01ee15b402782bf0146143c8a388d511ae4a24011825100760ad402f804d28b500ee015914711b2240c1938321012a032c01d94850d26020a011c02b0ada03dc18287c7056a017c02681250202032c18f838100460bea026c02b00ea013202fc02b060a3c7c4be807301960c7c17d404f805653448da82b501c625f44b480cb04a206340278380809b22ac04781f30b2e117200dc01b001d010601b805680370374120804104a2006c95080ca803700440a5801b0055010606e82410efe00ac2b6804101960daca03892d11561a5c29e804c808300ac18f82fb011e022c04381332245003e024800f0b8a021c7b28041002e03ca020c08700be089c0c880990082029a02fc8e1010e27640af9119003a00ac898805f2fc20e1c07b8ecb057e028c2cb405f817614940a7400f8b8a01240438f6500be005c007405f9eca44c40b7816d054a3b2c02f911909aa0eda024c0870ec2012400b841107b101260438761082203ca01ac5f9009200d408140bd8e8202ca05bc0ad003d0016002810709c100b601684e0815f001408284e0814f001405340ad89c2001407d40a5800a0dc427040a387a2138204fc0050355027607584e081371234270409781b21382049c0050959021e002811e810b115c270407fb1e6138203dcb6309c101de002887280df00141cf84e080d71614270406789c2001404d406590921382030c005012d017e00291d880bb5ea4270405b800a5f5a02cd3f109c101564bf84e0809b5d6c270404980fe1382023c0050255011603d84e080873c3c270403ba6e6138201ac4e1000a56fa018c69d09c100ae002837280531b4c2704027800a002c5e1401d800a138406681f480370d5c0238589280d005698480c8801b0014021813103b217f428d400980920016002802b000f005c00f400589c2001c005802b054e00140228481096e03a4844804101320a1c33880cf050a005483d800929ee1a7c04091ac80130a9c004802b000a12dc02080e90132001c24080cf050e05f40b68eb50052188c73d82811fd256ec42c889d00c6356c6ac84550b06544c4f6908d226e4202004c02b000a002447084b6801300ac00282a701d2001401582a7000e003401b84810d26006c0058099050e033c057801501264224a21867115f1001601582a7000e11d4006800900b20154002800b010a00a47ca90811cf6186c7f48035018e56ea004c02b054e001c23a800d006e) (q (ReplayFast.packedGroup 4 0x27c0569089002e3d5a007c96d004d000e1cd8002800b0014542400d804e000c0068007054a037c0438423001e425a006c0270006001c06f804708460034007c00107a60d3c05e400d804e108c0178f648013001457c4007800e007c00b8003004e0a942119088800f51fc0038087096d001600e80038006021c03380a10001000e001800901ba03da001c087000a164c006800f017a000c013400f800a164c05b400380060f4c155808f1ec900160028091001100160138c5111aa22ac00283d500ce1172002c16d02de164c00683d32c6a001400780670396005c5ba400f804e1d04185848501660dba002c02702de05b4b1a859307a61d0462888d500c61c64024875d0ebe001426f96c9061500162c9800f034e014c0308079025a016c002813e801f009c019806903960e8a006c003016a0902004c241000700543df80bb0012000c0ca806c8013005400680bb0f7e04343a2800900160f4c9828b310096004c1e2800f1b420274ac8802300220da2009c0d51411004601380150176000c0ca801300d6006c1504009817603bc0049304801b1efc00a80bb0019000e00182b5003200440494019804602ec07b80131c7a006c8a388d3245a09443df801302aa1f249e780c30031008e05d8013066e38f400d829527560dba00dc0270aca) (ReplayFast.packedGroup 2 0x58007017600140018087013e0004050800701f20022001c087013e00040e5800d2eea209441491a12512008400188cb001d001e00680af000d00360068011010e027c00080a100c615d41e080130266005c0b9803f014e0264c898229044e08ac4709515040d004e043809f03964562008c0870396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37556 : (runProg 6 (evenMask 217) (s37556,get4 s37556 0) p37556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h40 h64 h70 h78 h87 h90 h94 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3314,(R Z7535 u94 94),(R u1 Z3 1)⟩,⟨Z1001,Z4552,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5671,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6814,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z3581,(R Z7667 u40 40),Z182⟩,⟨(R u87 Z1187 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2020 u40 40),Z5775,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2772,(R (R Z7139 u40 40) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z522 43),Z3827,(R Z7804 u40 40),(R u43 Z522 43)⟩,⟨Z1411,Z5250,Z1411,Z1411⟩,⟨(R u107 Z2236 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2886,(R Z7325 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R Z749 u16 16),Z4252,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,(R (R Z5591 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6582 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u45 Z3111 45),Z7415,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7574,(R u65 Z30 65)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1869,Z5700,Z1869,Z1869⟩,⟨Z2628,(R Z6848 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R Z7700 u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1214 22),Z5008,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2081,Z5816,Z2081,Z2081⟩,⟨(R Z2809 u23 23),Z7198,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),Z3875,(R Z7837 u40 40),(R Z587 u16 16)⟩,⟨(R u124 Z1449 124),Z5275,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2272 107),(R Z6366 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7342 u16 16) u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4423 u26 26) u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1636,(R (R Z5609 u26 26) u90 90),Z1636,Z1636⟩,⟨Z2479,(R (R Z6672 u40 40) u64 64),Z2479,Z2479⟩,⟨(R Z3180 u64 64),(R Z7444 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3460,Z7608,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1040,Z4692,Z1040,Z1040⟩,⟨Z1888,Z5724,Z1888,Z1888⟩,⟨(R u124 Z2669 124),(R Z6871 u40 40),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3710,(R (R Z7758 u40 40) u64 64),(R u87 Z345 87)⟩,⟨(R Z1279 u26 26),Z5028,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5982,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2831 87),(R Z7261 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,⟨Z1510,(R (R Z5343 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7370 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4454 u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R Z1673 u94 94),(R (R Z5628 u26 26) u90 90),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2510 113),(R Z6755 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),Z7464,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z7644,(R u65 Z127 65)⟩,⟨(R u22 Z1110 22),(R (R Z4939 u26 26) u90 90),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R (R Z1969 u6 6) u40 40),Z5752,(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R u113 Z2719 113),(R Z7065 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z3765,(R (R Z7784 u40 40) u94 94),Z455⟩,⟨Z1367,(R (R Z5195 u26 26) u90 90),Z1367,Z1367⟩,⟨(R u43 Z2217 43),Z6218,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2869,(R Z7305 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z660 109),Z4192,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1579,Z5375,Z1579,Z1579⟩,⟨Z2329,Z6480,Z2329,Z2329⟩,⟨(R u124 Z3091 124),(R (R Z7391 u16 16) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u87 Z979 87),Z4493,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1768,(R (R Z5649 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z6785,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3292,(R Z7492 u94 94),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7542,(R u1 Z18 1)⟩,⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1833,Z5679,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3610,(R Z7674 u40 40),(R Z189 u72 72)⟩,⟨(R u87 Z1191 87),Z4991,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2026,Z5782,Z2026,Z2026⟩,⟨(R Z2782 u86 86),(R (R Z7144 u64 64) u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u107 Z545 107),Z3832,(R Z7811 u64 64),(R u107 Z545 107)⟩,⟨Z1419,Z5259,Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z6302,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2891,(R Z7330 u16 16),Z2891,Z2891⟩⟩,⟨⟨Z758,Z4270,Z758,Z758⟩,⟨(R u87 Z1612 87),(R (R Z5596 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6590 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),Z7420,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z35,Z3394,(R Z7588 u94 94),Z35⟩,⟨Z1027,Z4628,Z1027,Z1027⟩,⟨Z1875,Z5709,Z1875,Z1875⟩,⟨Z2651,(R Z6852 u94 94),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3671,(R (R Z7722 u40 40) u64 64),Z300⟩,⟨(R u8 Z1218 8),Z5013,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2089,Z5834,Z2089,Z2089⟩,⟨Z2816,Z7215,Z2816,Z2816⟩⟩,⟨⟨Z592,Z3880,Z7843,Z592⟩,⟨(R Z1460 u90 90),Z5281,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6387,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2975 124),(R (R Z7353 u16 16) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z830,(R (R Z4430 u26 26) u90 90),Z830,Z830⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5613 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2483,Z6694,Z2483,Z2483⟩,⟨Z3185,Z7449,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z7614,(R u65 Z71 65)⟩,⟨(R Z1068 u23 23),Z4716,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1918 109),Z5731,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z6878,Z2673,Z2673⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3719,(R Z7772 u94 94),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1296,Z5035,Z1296,Z1296⟩,⟨Z2177,(R Z6006 u40 40),Z2177,Z2177⟩,⟨Z2840,(R Z7279 u40 40),Z2840,Z2840⟩⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,⟨(R Z1516 u94 94),(R (R Z5347 u26 26) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2316 109),(R Z6446 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),(R Z7374 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z4465 u26 26) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1677 u94 94),(R (R Z5633 u26 26) u90 90),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6767 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3237,Z7470,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3522,(R Z7651 u64 64),Z141⟩,⟨(R u87 Z1175 87),Z4944,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1979 70),Z5759,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,(R Z7076 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3793,(R Z7789 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1383,(R (R Z5236 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R Z6246 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2874,(R (R Z7311 u16 16) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4208,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1588,Z5381,Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z6492 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3095 124),Z7399,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨Z1772,Z5655,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6789,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3296 124),(R Z7506 u40 40),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7557,(R u65 Z22 65)⟩,⟨Z1009,Z4576,Z1009,Z1009⟩,⟨Z1851,Z5687,Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R Z6833 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3616,Z7678,Z194⟩,⟨(R u87 Z1196 87),Z4997,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨(R Z2786 u86 86),(R Z7158 u40 40),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u107 Z554 107),Z3847,(R Z7819 u40 40),(R u107 Z554 107)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5266,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u43 Z2244 43),Z6318,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),(R (R Z7334 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z775,Z4284,Z775,Z775⟩,⟨(R u87 Z1616 87),(R (R Z5600 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6599 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),Z7426,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,(R (R Z7599 u40 40) u94 94),(R u1 Z43 1)⟩,⟨Z1031,Z4648,Z1031,Z1031⟩,⟨Z1880,Z5713,Z1880,Z1880⟩,⟨(R u124 Z2659 124),(R Z6857 u40 40),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z307 8),Z3679,(R Z7736 u94 94),(R u8 Z307 8)⟩,⟨(R u87 Z1232 87),Z5017,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2099 u72 72),Z5852,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2820 87),Z7224,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z597,Z3884,(R Z7851 u64 64),Z597⟩,⟨Z1471,Z5301,Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z6406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2986 124),(R Z7359 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4438 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R (R Z5618 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2495 49),(R Z6700 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3198,(R (R Z7455 u40 40) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z7623,(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),(R (R Z4924 u26 26) u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1931 109),Z5737,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z7054 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),Z3756,(R (R Z7776 u40 40) u94 94),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨(R Z1305 u90 90),Z5041,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2203,(R Z6026 u64 64),Z2203,Z2203⟩,⟨Z2853,(R Z7295 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z633 45),Z4088,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1523,Z5352,Z1523,Z1523⟩,⟨(R u109 Z2321 109),(R Z6460 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3079 124),(R Z7380 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z959 u23 23),Z4470,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5638 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3252,(R Z7476 u40 40),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3533,(R Z7655 u94 94),(R u8 Z154 8)⟩,⟨(R u87 Z1179 87),Z4951,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u70 Z1985 70),Z5766,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u22 Z2749 22),(R Z7089 u40 40),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u78 Z486 78),Z3800,(R (R Z7793 u64 64) u94 94),(R u78 Z486 78)⟩,⟨Z1391,(R (R Z5240 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u107 Z2227 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,(R Z7316 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4218,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u87 Z1600 87),Z5385,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2357 109),Z6540,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3099 124),Z7406,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z993,Z4516,Z993,Z993⟩,⟨Z1779,Z5659,Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z6800 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3302 124),(R Z7522 u94 94),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7570,(R u65 Z26 65)⟩,⟨Z1019,Z4588,Z1019,Z1019⟩,⟨(R Z1859 u40 40),Z5692,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3620,(R Z7686 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1200 87),Z5003,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2076,Z5801,Z2076,Z2076⟩,⟨Z2792,(R Z7176 u16 16),Z2792,Z2792⟩⟩,⟨⟨Z559,Z3866,(R Z7829 u64 64),Z559⟩,⟨Z1445,Z5270,Z1445,Z1445⟩,⟨(R u43 Z2251 43),Z6336,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2946,(R Z7338 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z807 78),Z4308,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1625,(R (R Z5604 u26 26) u90 90),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),Z6648,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3153,Z7430,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R Z7603 u94 94),(R u65 Z63 65)⟩,⟨Z1036,Z4680,Z1036,Z1036⟩,⟨Z1884,Z5718,Z1884,Z1884⟩,⟨Z2664,Z6865,Z2664,Z2664⟩⟩,⟨⟨Z341,Z3684,(R Z7748 u40 40),Z341⟩,⟨(R (R Z1253 u72 72) u86 86),Z5022,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5864,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2827,(R Z7237 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z608,Z3906,Z608,Z608⟩,⟨Z1503,Z5312,Z1503,Z1503⟩,⟨(R u45 Z2308 45),Z6418,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3011 43),(R (R Z7365 u16 16) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4446 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1669,(R (R Z5623 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u113 Z2506 113),(R Z6739 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u94 94),(R Z7459 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,Z7633,(R u65 Z117 65)⟩,⟨(R u22 Z1102 22),Z4929,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1964 u40 40),Z5745,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2712 113),(R Z7061 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R Z7780 u94 94),(R u65 Z434 65)⟩,⟨Z1362,Z5050,Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R Z6134 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7301 u16 16) u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4108,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,Z5368,Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R Z6470 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3085 124),(R (R Z7385 u16 16) u40 40),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u87 Z968 87),Z4480,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1745,(R (R Z5643 u26 26) u90 90),Z1745,Z1745⟩,⟨Z2522,Z6779,Z2522,Z2522⟩,⟨Z3261,Z7483,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z165,Z3559,(R (R Z7659 u64 64) u94 94),Z165⟩,⟨(R u87 Z1183 87),(R (R Z4982 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,Z5770,Z1990,Z1990⟩,⟨Z2762,(R Z7109 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z503 78),Z3821,(R Z7797 u40 40),(R u78 Z503 78)⟩,⟨Z1407,(R (R Z5245 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u107 Z2232 107),(R Z6276 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2882,(R Z7321 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z741,Z4236,Z741,Z741⟩,⟨Z1604,(R (R Z5587 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 Z2361 109),(R Z6572 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3103 124),(R Z7410 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z997,Z4536,Z997,Z997⟩,⟨Z1784,Z5666,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6806,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3306,(R Z7531 u94 94),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R Z7536 u94 94),(R u1 Z8 1)⟩,⟨Z1002,Z4556,Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5674,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R Z6820 u94 94),Z2574,Z2574⟩⟩,⟨⟨Z183,Z3585,Z7669,Z183⟩,⟨(R u87 Z1188 87),(R (R Z4987 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2021 u40 40),Z5777,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2774,(R Z7140 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u43 Z525 43),Z3829,(R Z7805 u40 40),(R u43 Z525 43)⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨(R u107 Z2237 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2888,(R (R Z7326 u16 16) u40 40),Z2888,Z2888⟩⟩,⟨⟨Z750,(R (R Z4262 u26 26) u90 90),Z750,Z750⟩,⟨(R u87 Z1609 87),(R (R Z5592 u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6584 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3115 45),(R Z7417 u40 40),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z7576,(R u65 Z31 65)⟩,⟨Z1024,Z4614,Z1024,Z1024⟩,⟨Z1870,Z5701,Z1870,Z1870⟩,⟨Z2647,(R Z6849 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3641,(R Z7701 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5010,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R Z2810 u23 23),Z7199,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z588 u16 16),Z3877,(R Z7838 u40 40),(R Z588 u16 16)⟩,⟨(R u124 Z1457 124),Z5276,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2273 107),(R Z6368 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2971 u26 26),(R (R Z7344 u16 16) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4424 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1646 u16 16),(R (R Z5610 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2480,Z6674,Z2480,Z2480⟩,⟨(R Z3181 u64 64),Z7445,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3462,Z7610,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4696,Z1041,Z1041⟩,⟨Z1889,Z5725,Z1889,Z1889⟩,⟨Z2670,(R Z6872 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z346 87),Z3712,Z7763,(R u87 Z346 87)⟩,⟨Z1280,Z5029,Z1280,Z1280⟩,⟨Z2155,Z5984,Z2155,Z2155⟩,⟨(R u87 Z2832 87),(R Z7262 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z613,Z4060,Z613,Z613⟩,⟨(R Z1513 u94 94),(R (R Z5344 u26 26) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7371 u16 16) u40 40),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4456 u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R Z1674 u94 94),(R (R Z5630 u26 26) u90 90),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2511 113),(R Z6758 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),Z7466,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R Z7646 u40 40),(R u65 Z128 65)⟩,⟨(R u22 Z1113 22),Z4941,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1973 70),Z5755,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z3767,(R (R (R Z7786 u40 40) u64 64) u94 94),Z459⟩,⟨Z1368,Z5198,Z1368,Z1368⟩,⟨(R u43 Z2218 43),(R Z6234 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2870,(R (R Z7306 u16 16) u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4202 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,Z5377,Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z6482,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3092 124),(R Z7392 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u87 Z980 87),Z4496,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1769,(R (R Z5652 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2527 49),Z6786,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3293,Z7497,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z7548,(R u65 Z19 65)⟩,⟨Z1006,Z4566,Z1006,Z1006⟩,⟨Z1837,Z5680,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6825,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3613,(R Z7675 u40 40),(R Z190 u72 72)⟩,⟨(R u87 Z1193 87),Z4992,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2032,Z5784,Z2032,Z2032⟩,⟨(R Z2783 u86 86),(R Z7151 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u107 Z547 107),Z3842,Z7812,(R u107 Z547 107)⟩,⟨Z1421,Z5262,Z1421,Z1421⟩,⟨(R u107 Z2241 107),Z6304,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2892,(R (R Z7331 u16 16) u64 64),Z2892,Z2892⟩⟩,⟨⟨Z772,Z4272,Z772,Z772⟩,⟨(R u87 Z1613 87),(R (R Z5597 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6594 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7422 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z7593,(R u1 Z37 1)⟩,⟨Z1028,Z4632,Z1028,Z1028⟩,⟨Z1876,Z5710,Z1876,Z1876⟩,⟨(R Z2652 u60 60),(R Z6853 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z302 8),Z3672,(R Z7733 u94 94),(R u8 Z302 8)⟩,⟨Z1219,Z5014,Z1219,Z1219⟩,⟨Z2092,Z5841,Z2092,Z2092⟩,⟨(R u87 Z2817 87),(R Z7218 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z593,Z3881,(R Z7845 u64 64),Z593⟩,⟨Z1466,Z5283,Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R Z6400 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,(R Z7354 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4432 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5615 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2484,Z6696,Z2484,Z2484⟩,⟨Z3186,(R Z7452 u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R Z7618 u40 40),Z88⟩,⟨(R u87 Z1082 87),Z4720,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1924 109),Z5732,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),(R Z6880 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3721,(R Z7773 u94 94),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨(R Z1301 u90 90),Z5036,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2178,(R Z6007 u40 40),Z2178,Z2178⟩,⟨Z2841,(R Z7289 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z617,Z4078,Z617,Z617⟩,⟨(R Z1517 u94 94),(R (R Z5348 u26 26) u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2317 109),(R Z6448 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z936,(R (R Z4466 u26 26) u90 90),Z936,Z936⟩,⟨Z1678,(R (R Z5634 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3238,(R Z7473 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3524,(R Z7652 u94 94),(R u8 Z146 8)⟩,⟨(R u87 Z1176 87),Z4945,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1981,Z5760,Z1981,Z1981⟩,⟨Z2734,Z7078,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u26 26),Z3794,(R (R Z7790 u64 64) u94 94),(R Z483 u26 26)⟩,⟨Z1385,(R (R Z5237 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2224 43),(R Z6248 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2875,(R Z7312 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4210,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1591,Z5382,Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R Z6532 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3096 124),Z7401,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z990,Z4508,Z990,Z990⟩,⟨Z1774,Z5656,Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R Z6792 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u124 Z3297 124),Z7507,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,Z7561,(R u65 Z23 65)⟩,⟨Z1016,Z4582,Z1016,Z1016⟩,⟨Z1852,Z5688,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z6835,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R Z7681 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1197 87),Z4998,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2046,Z5796,Z2046,Z2046⟩,⟨Z2787,(R Z7159 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z3848,(R (R Z7822 u40 40) u64 64),(R u107 Z556 107)⟩,⟨(R (R Z1436 u26 26) u60 60),Z5267,(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨(R u43 Z2246 43),(R Z6326 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),(R Z7335 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,Z4292,Z776,Z776⟩,⟨Z1617,(R (R Z5601 u26 26) u90 90),Z1617,Z1617⟩,⟨Z2435,(R (R Z6600 u64 64) u94 94),Z2435,Z2435⟩,⟨(R u109 Z3147 109),Z7427,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R Z7600 u94 94),(R u1 Z44 1)⟩,⟨Z1032,Z4666,Z1032,Z1032⟩,⟨Z1881,Z5715,Z1881,Z1881⟩,⟨Z2661,Z6859,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z309 8),Z3680,(R Z7737 u94 94),(R u8 Z309 8)⟩,⟨(R u87 Z1234 87),Z5019,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2100 u72 72),Z5856,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2821,(R Z7229 u94 94),Z2821,Z2821⟩⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,⟨Z1477,Z5303,Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z6410,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,(R (R Z7362 u16 16) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4440 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1660,(R (R Z5619 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3205,(R Z7456 u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,Z7627,(R u1 Z104 1)⟩,⟨(R u22 Z1097 22),Z4926,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1939,Z5741,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7057 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z3758,(R Z7777 u94 94),Z406⟩,⟨Z1306,Z5043,Z1306,Z1306⟩,⟨Z2204,(R Z6105 u16 16),Z2204,Z2204⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7297 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4092,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u22 Z1528 22),Z5358,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2322 109),Z6462,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),(R (R Z7382 u16 16) u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z960,Z4472,Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5639 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6775 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3255,(R (R Z7478 u40 40) u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3553,(R Z7656 u94 94),(R u8 Z158 8)⟩,⟨(R u87 Z1180 87),(R (R Z4979 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1987 70),Z5767,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u22 Z2750 22),Z7091,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z492 78),Z3810,(R Z7794 u94 94),(R u78 Z492 78)⟩,⟨Z1394,(R (R Z5241 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u107 Z2228 107),(R Z6266 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,(R Z7317 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4220,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1601,Z5388,Z1601,Z1601⟩,⟨(R u109 Z2358 109),Z6554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3100 124),Z7407,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z994,Z4520,Z994,Z994⟩,⟨Z1780,Z5661,Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3303 124),Z7526,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z7571,(R u65 Z27 65)⟩,⟨Z1020,Z4598,Z1020,Z1020⟩,⟨(R Z1862 u40 40),Z5693,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2616 113),(R Z6842 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3632,(R Z7687 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1201,Z5004,Z1201,Z1201⟩,⟨Z2077,Z5805,Z2077,Z2077⟩,⟨Z2793,(R (R Z7179 u16 16) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z565,Z3868,(R Z7833 u40 40),Z565⟩,⟨(R u124 Z1446 124),Z5271,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2269 107),(R Z6346 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2952,(R Z7339 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z809,Z4312,Z809,Z809⟩,⟨Z1626,(R (R Z5606 u26 26) u90 90),Z1626,Z1626⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6658 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R (R Z7604 u64 64) u94 94),(R u65 Z64 65)⟩,⟨Z1037,Z4686,Z1037,Z1037⟩,⟨Z1885,Z5719,Z1885,Z1885⟩,⟨(R u124 Z2665 124),(R Z6868 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3688,Z7750,(R u87 Z342 87)⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5865,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2828 87),(R Z7257 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z609,(R (R Z3923 u26 26) u90 90),Z609,Z609⟩,⟨Z1506,(R (R Z5340 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z6422,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3016 43),(R (R Z7366 u16 16) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z883,(R (R Z4448 u26 26) u90 90),Z883,Z883⟩,⟨Z1670,(R (R Z5624 u26 26) u90 90),Z1670,Z1670⟩,⟨(R u113 Z2507 113),(R Z6742 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3209 u94 94),(R (R Z7460 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7634 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1104 22),Z4931,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R (R Z1965 u6 6) u40 40),Z5746,(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R (R Z7781 u64 64) u94 94),(R u65 Z440 65)⟩,⟨Z1363,Z5052,Z1363,Z1363⟩,⟨(R u43 Z2213 43),(R Z6148 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7302 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4114,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1575,Z5369,Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R Z6472 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3087 124),(R (R Z7386 u16 16) u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u87 Z969 87),Z4484,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1754,(R (R Z5645 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6780,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3262,Z7484,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z175,Z3572,(R Z7661 u40 40),Z175⟩,⟨(R u87 Z1184 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1996,Z5772,Z1996,Z1996⟩,⟨Z2763,(R Z7112 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R Z509 u90 90),Z3823,Z7799,(R Z509 u90 90)⟩,⟨Z1408,(R (R Z5246 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u107 Z2233 107),(R Z6278 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2883,(R Z7322 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,(R (R Z5588 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6574 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3104 124),Z7411,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z998,Z4540,Z998,Z998⟩,⟨(R u43 Z1789 43),Z5667,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z6809 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3307 124),(R Z7532 u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R Z7537 u94 94),(R u1 Z9 1)⟩,⟨Z1003,Z4558,Z1003,Z1003⟩,⟨(R u107 Z1828 107),Z5675,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z6822,Z2575,Z2575⟩⟩,⟨⟨Z187,Z3589,(R Z7672 u64 64),Z187⟩,⟨(R u87 Z1189 87),(R (R Z4989 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2022,Z5778,Z2022,Z2022⟩,⟨Z2777,(R Z7141 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z531 43),Z3830,(R (R Z7807 u40 40) u64 64),(R u43 Z531 43)⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z6298,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,(R Z7327 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z755,(R (R Z4264 u26 26) u90 90),Z755,Z755⟩,⟨Z1610,(R (R Z5593 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3121 45),Z7418,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,(R Z7577 u64 64),(R u65 Z32 65)⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨Z1873,Z5707,Z1873,Z1873⟩,⟨(R Z2649 u60 60),(R (R Z6850 u40 40) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3652,(R (R Z7704 u64 64) u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u22 Z1216 22),Z5011,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2086,Z5830,Z2086,Z2086⟩,⟨(R Z2813 u23 23),(R Z7206 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z590 u16 16),Z3878,(R (R Z7839 u40 40) u64 64),(R Z590 u16 16)⟩,⟨(R u124 Z1458 124),Z5277,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6380 u40 40),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7345 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z822,(R (R Z4426 u26 26) u90 90),Z822,Z822⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5611 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2481,Z6678,Z2481,Z2481⟩,⟨(R Z3182 u64 64),(R Z7447 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R Z7611 u64 64),(R u65 Z69 65)⟩,⟨Z1042,Z4704,Z1042,Z1042⟩,⟨Z1890,Z5728,Z1890,Z1890⟩,⟨(R u124 Z2671 124),(R (R Z6873 u40 40) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z348 u72 72),Z3713,(R Z7769 u94 94),(R Z348 u72 72)⟩,⟨Z1292,Z5032,Z1292,Z1292⟩,⟨Z2175,(R Z5994 u94 94),Z2175,Z2175⟩,⟨(R u87 Z2833 87),(R (R Z7264 u64 64) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z614,(R (R Z4070 u26 26) u90 90),Z614,Z614⟩,⟨(R Z1514 u94 94),(R (R Z5345 u26 26) u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2314 109),Z6438,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7372 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4462 u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1675 u94 94),(R (R Z5631 u26 26) u90 90),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2512 113),(R Z6764 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R Z7467 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z7647,(R u65 Z130 65)⟩,⟨(R u22 (R Z1118 u6 6) 22),Z4942,(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7069,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z463,Z3769,(R Z7787 u94 94),Z463⟩,⟨Z1369,Z5199,Z1369,Z1369⟩,⟨(R u43 Z2221 43),(R Z6236 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2872,(R Z7307 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4204 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1584,Z5378,Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3093 124),(R (R Z7394 u16 16) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z982,Z4498,Z982,Z982⟩,⟨Z1770,Z5653,Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z6787 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3294,Z7502,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R Z7552 u40 40),(R u65 Z20 65)⟩,⟨Z1007,Z4568,Z1007,Z1007⟩,⟨Z1840,Z5682,Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z6828 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3614,(R Z7676 u40 40),(R Z192 u72 72)⟩,⟨(R u87 Z1194 87),Z4993,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2038,Z5785,Z2038,Z2038⟩,⟨(R Z2784 u86 86),(R Z7152 u40 40),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u107 Z548 107),Z3843,(R Z7814 u64 64),(R u107 Z548 107)⟩,⟨Z1430,Z5263,Z1430,Z1430⟩,⟨Z2242,(R Z6314 u94 94),Z2242,Z2242⟩,⟨Z2893,(R Z7332 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z773,Z4276,Z773,Z773⟩,⟨Z1614,(R (R Z5598 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3141 109),Z7424,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R Z7597 u94 94),(R u1 Z38 1)⟩,⟨Z1029,Z4636,Z1029,Z1029⟩,⟨Z1877,Z5711,Z1877,Z1877⟩,⟨(R Z2653 u60 60),(R Z6854 u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z304 8),Z3674,(R Z7734 u94 94),(R u8 Z304 8)⟩,⟨(R u8 Z1220 8),Z5015,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2097 u72 72),Z5842,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2818,Z7219,Z2818,Z2818⟩⟩,⟨⟨Z594,Z3882,(R Z7847 u64 64),Z594⟩,⟨Z1467,Z5290,Z1467,Z1467⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6402,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z2983 124),(R Z7357 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4434 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1657,(R (R Z5616 u26 26) u90 90),Z1657,Z1657⟩,⟨Z2485,(R Z6697 u64 64),Z2485,Z2485⟩,⟨Z3189,(R Z7453 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R Z7619 u40 40),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),Z4732,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1925 109),Z5734,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z6883 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),Z3722,(R Z7774 u94 94),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨(R Z1302 u90 90),Z5038,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2201,(R Z6008 u40 40),Z2201,Z2201⟩,⟨Z2844,(R Z7293 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,⟨Z1518,(R (R Z5350 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u109 Z2319 109),Z6456,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),(R (R Z7377 u16 16) u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4467 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5636 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6771 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3239,(R Z7474 u40 40),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3525,(R Z7653 u94 94),(R u8 Z148 8)⟩,⟨(R u87 Z1177 87),Z4946,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u70 Z1982 70),Z5763,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u22 Z2743 22),(R Z7086 u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3795,(R Z7791 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1388,(R (R Z5238 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u43 Z2225 43),(R Z6256 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2876,(R (R Z7314 u16 16) u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4214,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R Z1593 u23 23),Z5383,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2337 45),(R Z6534 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3097 124),(R Z7402 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z991,Z4512,Z991,Z991⟩,⟨Z1775,Z5657,Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z6794,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3298,(R Z7511 u64 64),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7568,(R u65 Z24 65)⟩,⟨Z1017,Z4584,Z1017,Z1017⟩,⟨Z1853,Z5689,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6838 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3618,Z7683,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1198 87),Z5000,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨Z2789,Z7163,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z557 107),Z3854,Z7823,(R u107 Z557 107)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5268,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u43 Z2247 43),(R Z6328 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2937 113),(R Z7336 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z804 78),Z4296,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1618 87),(R (R Z5602 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6632 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u109 Z3150 109),(R Z7428 u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R Z7601 u94 94),(R u1 Z45 1)⟩,⟨Z1033,Z4668,Z1033,Z1033⟩,⟨Z1882,Z5716,Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R Z6862 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z326 u23 23),Z3682,(R Z7738 u94 94),(R Z326 u23 23)⟩,⟨(R u87 Z1236 87),Z5020,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2101 u72 72),Z5858,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2822 87),(R Z7232 u40 40),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,⟨Z1489,Z5306,Z1489,Z1489⟩,⟨(R u45 Z2306 45),(R Z6414 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u90 90),(R (R Z7363 u16 16) u94 94),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4442 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1661,(R (R Z5620 u26 26) u90 90),Z1661,Z1661⟩,⟨(R u49 Z2499 49),(R Z6732 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u94 94),(R Z7457 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z7628,(R u65 Z115 65)⟩,⟨(R u22 Z1099 22),Z4927,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1943,Z5742,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z7058 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,(R Z7778 u94 94),(R u1 Z414 1)⟩,⟨Z1360,Z5045,Z1360,Z1360⟩,⟨Z2206,(R Z6108 u16 16),Z2206,Z2206⟩,⟨(R Z2863 u40 40),(R (R Z7298 u16 16) u94 94),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4100,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1534 22),Z5363,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2323 109),Z6464,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),(R (R Z7383 u16 16) u40 40),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z962 u23 23),Z4474,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1731,(R (R Z5641 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z6776 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3258,Z7479,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3555,(R Z7657 u94 94),(R u8 Z159 8)⟩,⟨(R u87 Z1181 87),(R (R Z4980 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1988 70),Z5768,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u22 Z2754 22),(R Z7098 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u78 Z496 78),Z3818,(R (R Z7795 u64 64) u94 94),(R u78 Z496 78)⟩,⟨Z1395,(R (R Z5242 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u107 Z2229 107),(R (R Z6270 u16 16) u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2880,(R (R Z7319 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z724,Z4224,Z724,Z724⟩,⟨Z1602,Z5389,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6568 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3101 124),Z7408,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z995,Z4524,Z995,Z995⟩,⟨Z1781,Z5662,Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6802,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3304,Z7527,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7572 u40 40),(R u65 Z28 65)⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨Z1864,Z5696,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6844,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R Z7697 u94 94),(R u65 Z233 65)⟩,⟨(R u22 Z1212 22),Z5005,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2078,Z5806,Z2078,Z2078⟩,⟨Z2795,(R Z7193 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z579,Z3873,(R Z7834 u40 40),Z579⟩,⟨Z1447,Z5272,Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R Z6348 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2963,(R Z7340 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z810,(R (R Z4421 u26 26) u90 90),Z810,Z810⟩,⟨Z1627,(R (R Z5607 u26 26) u90 90),Z1627,Z1627⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6664 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3176,(R Z7433 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,Z7605,(R u65 Z65 65)⟩,⟨Z1038,Z4688,Z1038,Z1038⟩,⟨Z1886,Z5721,Z1886,Z1886⟩,⟨Z2667,(R Z6869 u40 40),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z343 87),Z3707,(R Z7754 u40 40),(R u87 Z343 87)⟩,⟨(R Z1276 u26 26),Z5024,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5871,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2829 87),(R Z7258 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z610,Z3926,Z610,Z610⟩,⟨Z1507,(R (R Z5341 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z6426 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3018 43),(R (R Z7367 u16 16) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4450 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1671,(R (R Z5626 u26 26) u90 90),Z1671,Z1671⟩,⟨(R u113 Z2508 113),Z6744,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u94 94),Z7461,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R Z7642 u64 64),(R u65 Z125 65)⟩,⟨(R u22 Z1106 22),Z4933,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R (R Z1966 u6 6) u40 40),Z5748,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨(R u113 Z2714 113),(R Z7063 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R (R Z7782 u40 40) u94 94),(R u65 Z446 65)⟩,⟨Z1365,Z5053,Z1365,Z1365⟩,⟨(R u43 Z2214 43),Z6182,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z7303 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z657 109),Z4116,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,Z5372,Z1576,Z1576⟩,⟨(R u109 Z2327 109),Z6474,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3089 124),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z970,Z4490,Z970,Z970⟩,⟨Z1755,(R (R Z5646 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6781,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3263,(R Z7485 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z7663,Z176⟩,⟨(R u87 Z1185 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2017 u40 40),Z5773,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2768,Z7129,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3825,(R Z7802 u64 64),Z512⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u107 Z2234 107),(R Z6280 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2884,(R (R Z7323 u16 16) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5589 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2363 109),(R (R Z6578 u40 40) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,Z7413,Z3105,Z3105⟩⟩,⟨⟨Z999,Z4546,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5668,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6810,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3308 124),(R (R Z7533 u40 40) u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R (R Z7538 u64 64) u94 94),(R u1 Z16 1)⟩,⟨Z1004,Z4560,Z1004,Z1004⟩,⟨(R u107 Z1830 107),Z5678,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z6823 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3591,(R Z7673 u40 40),(R Z188 u72 72)⟩,⟨(R u87 Z1190 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2025,Z5781,Z2025,Z2025⟩,⟨Z2781,(R Z7142 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z542 107),Z3831,Z7808,(R u107 Z542 107)⟩,⟨Z1418,Z5258,Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6300,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2890,(R Z7328 u16 16),Z2890,Z2890⟩⟩,⟨⟨Z756,Z4268,Z756,Z756⟩,⟨Z1611,(R (R Z5594 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6588 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),Z7419,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3393,Z7584,(R u65 Z34 65)⟩,⟨Z1026,Z4620,Z1026,Z1026⟩,⟨Z1874,Z5708,Z1874,Z1874⟩,⟨(R Z2650 u60 60),(R Z6851 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3654,Z7708,(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5012,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2087,Z5831,Z2087,Z2087⟩,⟨Z2815,Z7211,Z2815,Z2815⟩⟩,⟨⟨(R Z591 u16 16),Z3879,(R (R Z7841 u40 40) u64 64),(R Z591 u16 16)⟩,⟨(R u124 Z1459 124),Z5279,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2275 107),Z6385,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2973 124),(R (R Z7347 u16 16) u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4428 u26 26) u90 90),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5612 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2482,Z6690,Z2482,Z2482⟩,⟨(R Z3184 u64 64),Z7448,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R Z7612 u40 40),(R u65 Z70 65)⟩,⟨(R u22 Z1050 22),Z4708,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R u45 Z1892 45),Z5730,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),(R Z6877 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3716,(R Z7771 u94 94),(R u8 Z359 8)⟩,⟨Z1293,Z5034,Z1293,Z1293⟩,⟨Z2176,(R Z6005 u40 40),Z2176,Z2176⟩,⟨Z2834,Z7274,Z2834,Z2834⟩⟩,⟨⟨Z615,(R (R Z4072 u26 26) u90 90),Z615,Z615⟩,⟨(R Z1515 u94 94),(R (R Z5346 u26 26) u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2315 109),Z6442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),(R Z7373 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4464 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1676,(R (R Z5632 u26 26) u90 90),Z1676,Z1676⟩,⟨(R u113 Z2513 113),(R Z6766 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),(R Z7468 u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z7648,Z139⟩,⟨(R u22 (R Z1119 u6 6) 22),Z4943,(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R u70 Z1976 70),Z5757,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),(R Z7073 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z474,Z3773,(R Z7788 u94 94),Z474⟩,⟨Z1371,(R (R Z5235 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u43 Z2222 43),(R Z6242 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R Z7310 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z698 78),Z4206,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1585,Z5380,Z1585,Z1585⟩,⟨(R u45 Z2332 45),(R Z6490 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3094 124),Z7398,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z986,Z4500,Z986,Z986⟩,⟨Z1771,Z5654,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6788,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3295 124),(R Z7503 u94 94),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R Z7553 u40 40),(R u65 Z21 65)⟩,⟨Z1008,Z4572,Z1008,Z1008⟩,⟨Z1841,Z5685,Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z6830 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3615,(R (R Z7677 u40 40) u64 64),(R Z193 u72 72)⟩,⟨(R u87 Z1195 87),Z4994,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2043,Z5788,Z2043,Z2043⟩,⟨(R Z2785 u86 86),Z7154,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z551 107),Z3845,(R Z7816 u64 64),(R u107 Z551 107)⟩,⟨(R Z1434 u26 26),Z5264,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2243 43),(R Z6316 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2898 49),(R Z7333 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z774,Z4280,Z774,Z774⟩,⟨(R u87 Z1615 87),(R (R Z5599 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7425 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3401,(R Z7598 u94 94),(R u1 Z39 1)⟩,⟨Z1030,Z4644,Z1030,Z1030⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨(R Z2654 u60 60),(R (R Z6855 u64 64) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z305 8),Z3675,(R (R Z7735 u40 40) u94 94),(R u8 Z305 8)⟩,⟨(R u8 Z1221 8),Z5016,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2098 u72 72),Z5846,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2819,Z7223,Z2819,Z2819⟩⟩,⟨⟨Z596,Z3883,(R Z7850 u64 64),Z596⟩,⟨Z1468,Z5296,Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z6404,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2984 124),(R Z7358 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4436 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,(R (R Z5617 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u49 Z2490 49),(R Z6698 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3195,(R Z7454 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R (R Z7622 u40 40) u64 64),(R u1 Z91 1)⟩,⟨(R Z1093 u86 86),Z4921,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1930 109),Z5736,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7053 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3735,(R (R Z7775 u64 64) u94 94),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1304 u90 90),Z5040,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2202,Z6014,Z2202,Z2202⟩,⟨Z2847,(R Z7294 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z631 45),Z4084,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u22 Z1521 22),(R (R Z5351 u26 26) u90 90),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2320 109),(R Z6458 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),(R Z7379 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4468 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5637 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6772 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3248,(R Z7475 u40 40),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3528,(R (R Z7654 u40 40) u94 94),(R u8 Z152 8)⟩,⟨(R u87 Z1178 87),Z4947,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u70 Z1984 70),Z5764,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2748,Z7087,Z2748,Z2748⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3799,(R Z7792 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1389,(R (R Z5239 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,(R Z7315 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4216,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1599,Z5384,Z1599,Z1599⟩,⟨(R u109 Z2356 109),(R Z6536 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3098 124),(R Z7405 u40 40),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z992,Z4514,Z992,Z992⟩,⟨Z1778,Z5658,Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z6797 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3301 124),(R Z7513 u94 94),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R Z7569 u94 94),(R u65 Z25 65)⟩,⟨Z1018,Z4586,Z1018,Z1018⟩,⟨(R Z1858 u40 40),Z5691,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2612 113),(R Z6839 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3619,(R Z7684 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1199 87),Z5002,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2048,Z5800,Z2048,Z2048⟩,⟨Z2790,(R Z7175 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z558 107),Z3861,Z7827,(R u107 Z558 107)⟩,⟨Z1444,Z5269,Z1444,Z1444⟩,⟨(R u43 Z2249 43),Z6334,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,(R (R Z7337 u16 16) u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z806 78),Z4300,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1621,(R (R Z5603 u26 26) u90 90),Z1621,Z1621⟩,⟨(R (R Z2457 u16 16) u40 40),Z6638,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u109 Z3151 109),Z7429,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3432,(R Z7602 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z4676,Z1034,Z1034⟩,⟨Z1883,Z5717,Z1883,Z1883⟩,⟨(R u124 Z2663 124),(R Z6863 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3683,(R (R Z7740 u64 64) u94 94),(R u87 Z340 87)⟩,⟨Z1245,Z5021,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5862,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2823 87),Z7234,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z605,Z3898,Z605,Z605⟩,⟨Z1490,Z5309,Z1490,Z1490⟩,⟨(R u45 Z2307 45),(R Z6416 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4444 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1668,(R (R Z5621 u26 26) u90 90),Z1668,Z1668⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u94 94),(R Z7458 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7629 u64 64),(R u65 Z116 65)⟩,⟨(R u22 Z1100 22),Z4928,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1949,Z5743,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z3760,(R Z7779 u94 94),Z429⟩,⟨Z1361,Z5046,Z1361,Z1361⟩,⟨(R u43 Z2210 43),Z6118,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7299 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4104,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,Z5364,Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6466,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3083 124),(R (R Z7384 u16 16) u40 40),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u87 Z967 87),Z4476,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1742,(R (R Z5642 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3260,(R Z7482 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3557,(R Z7658 u94 94),(R u8 Z160 8)⟩,⟨(R u87 Z1182 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u70 Z1989 70),Z5769,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2755,Z7103,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z498 78),Z3820,(R (R Z7796 u64 64) u94 94),(R u78 Z498 78)⟩,⟨Z1401,(R (R Z5243 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u107 Z2230 107),(R (R Z6272 u16 16) u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2881,(R Z7320 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z738,Z4232,Z738,Z738⟩,⟨(R u87 Z1603 87),Z5411,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2360 109),(R Z6570 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3102 124),Z7409,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z996,Z4532,Z996,Z996⟩,⟨Z1782,Z5665,Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6805 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3305,(R Z7530 u64 64),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,Z7573,(R u65 Z29 65)⟩,⟨Z1022,Z4604,Z1022,Z1022⟩,⟨Z1866,Z5697,Z1866,Z1866⟩,⟨Z2626,(R Z6847 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R Z7698 u94 94),(R u65 Z237 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5006,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2080,Z5810,Z2080,Z2080⟩,⟨Z2801,Z7194,Z2801,Z2801⟩⟩,⟨⟨(R Z586 u16 16),Z3874,(R (R Z7836 u40 40) u64 64),(R Z586 u16 16)⟩,⟨(R u124 Z1448 124),Z5273,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6350,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7341 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4422 u26 26) u90 90),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1630,(R (R Z5608 u26 26) u90 90),Z1630,Z1630⟩,⟨Z2478,(R (R Z6670 u40 40) u64 64),Z2478,Z2478⟩,⟨(R Z3179 u64 64),(R Z7435 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,Z7607,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1039,Z4690,Z1039,Z1039⟩,⟨Z1887,Z5723,Z1887,Z1887⟩,⟨(R u124 Z2668 124),(R Z6870 u40 40),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z344,Z3708,(R Z7755 u40 40),Z344⟩,⟨(R Z1278 u26 26),Z5027,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5978,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2830,(R Z7260 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z611,Z4054,Z611,Z611⟩,⟨Z1509,(R (R Z5342 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u45 Z2311 45),(R Z6428 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z925,(R (R Z4452 u26 26) u90 90),Z925,Z925⟩,⟨(R Z1672 u94 94),(R (R Z5627 u26 26) u90 90),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2509 113),(R Z6747 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,Z7463,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R Z7643 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1108 22),Z4935,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R (R Z1967 u6 6) u40 40),Z5749,(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R u113 Z2718 113),(R Z7064 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R (R Z7783 u40 40) u94 94),(R u65 Z449 65)⟩,⟨Z1366,Z5056,Z1366,Z1366⟩,⟨(R u43 Z2216 43),(R Z6198 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2868,(R Z7304 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z659 109),Z4120,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1578,Z5373,Z1578,Z1578⟩,⟨(R u109 Z2328 109),Z6478,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3090 124),(R Z7388 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z971,Z4492,Z971,Z971⟩,⟨Z1756,(R (R Z5648 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z6784 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3291 124),(R Z7487 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z177,Z3578,(R Z7666 u64 64),Z177⟩,⟨(R u87 Z1186 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2018 u40 40),Z5774,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2771,(R Z7138 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z519 43),Z3826,(R Z7803 u40 40),(R u43 Z519 43)⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨(R u107 Z2235 107),(R Z6284 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2885,(R Z7324 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),Z4248,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z5590 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6580 u40 40) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3108 45),(R Z7414 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1000,Z4548,Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5670,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z6812 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3309 124),(R Z7534 u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37556 ok37556)
