import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 10847144912192706764806) (lf 8560081958509419560968) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1581121) (lf 8560118002699601379364) (lf 1581121) (lf 1581121)) (lf 16040911015)) (node (node (lf 110511187370117) (lf 109961766567966) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944578930204810) (lf 9002776796880513089548) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769480) (lf 8707718980185845383210) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13577312605488510795824)) (node (node (lf 44531361882121) (lf 113263120072776) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477613) (lf 8781587005880947834894) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898621072) (lf 1153049060304551992) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 17248944320)) (node (node (lf 101715094462613) (lf 1004403883784994864) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 104465953177656) (lf 4362543129) (lf 4362543129)) (lf 2056413) (lf 3547567))) (node (node (node (lf 2483134469) (lf 109960827043856) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 1153049057083326472) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197695665) (lf 8707800041680603316260) (lf 141300197695665) (lf 141300197695665)) (lf 8855486620552901755048)) (node (node (lf 10403029131) (lf 100066832859176) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 8707745985290935238668) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315431437) (lf 6936804530807277813808) (lf 7315431437) (lf 7315431437)) (lf 132507057660081)) (node (node (lf 114910844559497) (lf 116560447045686) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030833321) (lf 93469494558756) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 1153049060707205182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244301)) (node (node (lf 1532059) (lf 140753058463839) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 17181425726) (lf 33539064487979) (lf 33539064487979)) (lf 1843423) (lf 3457359))) (node (node (node (lf 1105927) (lf 6198817661073102192664) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 90169349013516) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736546106405347334) (lf 1153018272770555942) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 893035)) (node (node (lf 95117487743115) (lf 109962437656616) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 96766553096206) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7674728336952530599984) (lf 1712209) (lf 1712209)) (lf 958579)) (node (node (lf 10268876947) (lf 131955623329876) (lf 10268876947) (lf 10268876947)) (node (lf 133602945163411) (lf 127554489745446) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023635) (lf 8781713142954398154832) (lf 2023635) (lf 2023635)) (lf 3490073)) (node (node (lf 120958896783500) (lf 90169080578056) (lf 120958896783500) (lf 120958896783500)) (node (lf 9224227824150620029082) (lf 17181818990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1990885) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160329) (lf 6936714439023520940044) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 7674638261661448142890) (lf 114912455614661) (lf 114912455614661)) (lf 131957436268774)) (node (node (lf 113810124972175) (lf 113261912113206) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485355) (lf 6494001589552452780046) (lf 7449485355) (lf 7449485355)) (node (lf 62127843385361) (lf 1153052358302613552) (lf 62127843385361) (lf 62127843385361)) (lf 1693418338862694456)) (node (node (lf 12282175639) (lf 14161526846) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 101166881374256) (lf 135802505339063) (lf 135802505339063)) (lf 5973286937) (lf 3391789)) (node (node (lf 1351717) (lf 6789140484234552836104) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 8707628904894762926116) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 7084261372214724771856) (lf 1106053) (lf 1106053)) (node (lf 126456052383911) (lf 8560117987306438590472) (lf 126456052383911) (lf 126456052383911)) (node (lf 1441187619047702576) (lf 1153022670682914852) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7047274569)) (node (node (lf 110512261243017) (lf 131951999451166) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350187) (lf 7674638245168773726220) (lf 33538393350187) (lf 33538393350187)) (node (lf 876619) (lf 8560226092389193351210) (lf 876619) (lf 876619)) (lf 132507192107217)) (node (node (lf 10035389090457605750796) (lf 116562057658446) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7583703081) (lf 8781713106670514438158) (lf 7583703081) (lf 7583703081)) (node (lf 1990867) (lf 1153052358839484472) (lf 1990867) (lf 1990867)) (lf 3162371)) (node (node (lf 119309428007049) (lf 1004406082808283184) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 130854232637496) (lf 106115288719513) (lf 106115288719513)) (lf 2056403) (lf 3342661))) (node (node (node (lf 4630814725) (lf 1179664) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1153052355618258952) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231119024) (lf 1153049058962374692) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1925227)) (node (node (lf 11476787339) (lf 113260972589096) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 8781587004781436207116) (lf 59927477723173) (lf 59927477723173)) (node (lf 1495254455284170764) (lf 9002839867066505691184) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 9445818464107210014896)) (node (node (lf 936845489248256140) (lf 109963645616186) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751733905) (lf 104464611000356) (lf 106114751733905) (lf 106114751733905)) (node (lf 974937) (lf 1153055657777070142) (lf 974937) (lf 974937)) (lf 3457297)) (node (node (lf 12550627475) (lf 76974940848136) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 127557308317776) (lf 105016045559987) (lf 105016045559987)) (lf 1585320401457315920) (lf 3424597))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 103363488743436) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503843527) (lf 7010609516003201613862) (lf 15503843527) (lf 15503843527)) (lf 892973)) (node (node (lf 11611021453) (lf 100067101294636) (lf 11611021453) (lf 11611021453)) (node (lf 103915460010125) (lf 114358739402766) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 8560226095687728234544) (lf 5436465169) (lf 5436465169)) (lf 16443654356)) (node (node (lf 117108257235077) (lf 1004403881100640264) (lf 117108257235077) (lf 117108257235077)) (node (lf 133053390676114) (lf 17181229094) (lf 133053390676114) (lf 133053390676114)) (node (lf 1630359) (lf 8781713156148537688168) (lf 1630359) (lf 1630359)) (lf 3440927)) (node (node (lf 10551960965571011592206) (lf 97865662087176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575931) (lf 6789149506826970382372) (lf 4362575931) (lf 4362575931)) (lf 133056612319460) (lf 3539297))) (node (node (node (lf 79791760605869320014209030) (lf 7822347312344609701912) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118005452542083208) (lf 9002749775282748817420) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013061) (lf 1153018273038991402) (lf 119311039013061) (lf 119311039013061)) (lf 131407344877774)) (node (node (lf 927820697673220230) (lf 105565599039546) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449485327) (lf 7674611224670521081870) (lf 7449485327) (lf 7449485327)) (node (lf 132505178595529) (lf 1153025970157371442) (lf 132505178595529) (lf 132505178595529)) (lf 1007675)) (node (node (lf 12282224791) (lf 2097235) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 114361021104176) (lf 135801968418983) (lf 135801968418983)) (lf 14564368537) (lf 3277113)) (node (node (lf 1315106069458231300) (lf 8781388844198808289288) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 34638576148511) (lf 6789194542823244169252) (lf 34638576148511) (lf 34638576148511)) (lf 16443547845) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 7379454313390888255504) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 7231970428395444469768) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 1153024869706203172) (lf 106115691421873) (lf 106115691421873)) (lf 7047028777)) (node (node (lf 7379454317793297612932) (lf 7600923336363444011038) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 9002803818478277361676) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656686538890) (lf 1153049059365027882) (lf 128656686538890) (lf 128656686538890)) (lf 141303419363537)) (node (node (lf 97316511015053) (lf 1736788) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941055115281) (lf 93468420816916) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308436063486623812) (lf 1153035866433257532) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 1062972119417978928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897448) (lf 114361826410556) (lf 105565532897448) (lf 105565532897448)) (lf 2056347) (lf 3457353))) (node (node (node (lf 13221568645) (lf 7600923328666862616592) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 6272532573176966791180) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704818693) (lf 1153055656032239652) (lf 5704818693) (lf 5704818693)) (lf 15906726091)) (node (node (lf 7453250302387237781643) (lf 1376296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 1153049057351761932) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 7674692308155511570480) (lf 114912858300615) (lf 114912858300615)) (lf 7852679219)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 129753378816036) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974871) (lf 9003056050843736145988) (lf 974871) (lf 974871)) (lf 3195157)) (node (node (lf 12684845197) (lf 7231754255613330292744) (lf 12684845197) (lf 12684845197)) (node (lf 138001394393267) (lf 17181573200) (lf 138001394393267) (lf 138001394393267)) (lf 141302345441489) (lf 3424599))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 127552744914956) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 8560226090190170095654) (lf 57729259986953) (lf 57729259986953)) (lf 1080994218402152620)) (node (node (lf 2080514063) (lf 116559775957036) (lf 2080514063) (lf 2080514063)) (node (lf 8707709976289488486564) (lf 6125057700878335901710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 1153035865627951152) (lf 6510223433) (lf 6510223433)) (lf 974903)) (node (node (lf 2080579607) (lf 14161362986) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 103365502009386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 1153055660595642472) (lf 6510288981) (lf 6510288981)) (lf 3178789)) (node (node (lf 86441664369572064459407374) (lf 114358336749576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187757) (lf 8707610890496253411364) (lf 106115557187757) (lf 106115557187757)) (lf 7047258149) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 131951596797976) (lf 110510650499207) (lf 110510650499207)) (node (lf 3959791659) (lf 8707610877302113878028) (lf 3959791659) (lf 3959791659)) (node (lf 128107668971721) (lf 8560118005998136262698) (lf 128107668971721) (lf 128107668971721)) (lf 62129856946225)) (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (node (lf 4228210703) (lf 7674638246268285353998) (lf 4228210703) (lf 4228210703)) (node (lf 132505178595473) (lf 8560145035292481929272) (lf 132505178595473) (lf 132505178595473)) (lf 8255348797)) (node (node (lf 31337759285257) (lf 1004399484933111844) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 134152230699056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 680011) (lf 3277117)) (node (node (lf 125905424130181) (lf 8560036922513145774088) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691405471) (lf 8560081973902582349860) (lf 106115691405471) (lf 106115691405471)) (lf 7449944167) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 94567664025616) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 8560226073697495678984) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 8560172045895129923620) (lf 141300197744817) (lf 141300197744817)) (lf 128108474212521)) (node (node (lf 1006739467) (lf 116558836432926) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 8707691942095406694412) (lf 59926403964941) (lf 59926403964941)) (node (lf 5033730061) (lf 1153052357899960362) (lf 5033730061) (lf 5033730061)) (lf 132507057856721)) (node (node (lf 114910844559503) (lf 102266795671606) (lf 114910844559503) (lf 114910844559503)) (node (lf 62125695639569) (lf 7674638249566820237332) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771093) (lf 1153051259596275772) (lf 134704738771093) (lf 134704738771093)) (lf 3227913)) (node (node (lf 3959676955) (lf 1062972120223285308) (lf 3959676955) (lf 3959676955)) (node (lf 105565532782744) (lf 17181409340) (lf 105565532782744) (lf 105565532782744)) (lf 1810645) (lf 3490125))) (node (node (node (lf 11074183301) (lf 8265069165716397735952) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 8707502790911056789516) (lf 57728185999369) (lf 57728185999369)) (node (lf 116561655931012) (lf 6936768496512700645414) (lf 116561655931012) (lf 116561655931012)) (lf 16040943787)) (node (node (lf 1140957189) (lf 7379562412976084877352) (lf 1140957189) (lf 1140957189)) (node (lf 95119232770189) (lf 1153052355886694412) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 1153024870511509552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846348531)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 96768163708966) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 1153052359644790852) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 14832607373) (lf 78074452492296) (lf 14832607373) (lf 14832607373)) (node (lf 105015911211163) (lf 17181769832) (lf 105015911211163) (lf 105015911211163)) (lf 1153045214564909264) (lf 3440987))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 17181016076) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1153055656166457382) (lf 57729796874249) (lf 57729796874249)) (lf 131957302001836)) (node (node (lf 87420906365067) (lf 8855337969871575646252) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 7674584203072756809742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223377) (lf 1153049059767681072) (lf 6510223377) (lf 6510223377)) (lf 7986815033)) (node (node (lf 3691241495) (lf 14161428530) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 129753781469226) (lf 101717107957911) (lf 101717107957911)) (lf 6510288969) (lf 3326245)) (node (node (lf 999903581552459926) (lf 134149546344456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565801365676) (lf 6789167521225479897124) (lf 105565801365676) (lf 105565801365676)) (lf 6778560549) (lf 3457393))) (node (node (node (lf 84122371432581) (lf 92369580261406) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 7674611223571009454092) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 7674692304856976687146) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129722695761)) (node (node (lf 26939175854089) (lf 116561118134336) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449403407) (lf 8560172033800502018062) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353681) (lf 1153035866164822072) (lf 132506252353681) (lf 132506252353681)) (lf 208915397443644)) (node (node (lf 84628054252196339615170568) (lf 1062972118612672548) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 129754318340146) (lf 31339772715033) (lf 31339772715033)) (lf 12765696389844098957338) (lf 3440961)) (node (node (lf 125355601207428) (lf 8560054936911655288840) (lf 125355601207428) (lf 125355601207428)) (node (lf 105565935583414) (lf 1153018272636338212) (lf 105565935583414) (lf 105565935583414)) (lf 16040927463) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 83572547584016) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 1153018270757289992) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222010417) (lf 8707691955289546227748) (lf 35738222010417) (lf 35738222010417)) (lf 16577781927)) (node (node (lf 92919001391241) (lf 113260301500446) (lf 92919001391241) (lf 92919001391241)) (node (lf 128655344099466) (lf 1153014972490792972) (lf 128655344099466) (lf 128655344099466)) (node (lf 8560262142083443753096) (lf 1153025969620500522) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13577312604388730732592)) (node (node (lf 44533509398541) (lf 116561655005256) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288702993) (lf 8707908115977032499214) (lf 3288702993) (lf 3288702993)) (node (lf 696403) (lf 8781713129760258621496) (lf 696403) (lf 696403)) (lf 17248813248)) (node (node (lf 101715094462601) (lf 846773492539424816) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825541145) (lf 114361557975096) (lf 3825541145) (lf 3825541145)) (lf 1810587) (lf 3227973))) (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 8781713103371979554824) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118384) (lf 8781587017975575740452) (lf 869299194305118384) (lf 869299194305118384)) (lf 1049465172316979368)) (node (node (lf 11476770955) (lf 102265856147496) (lf 11476770955) (lf 11476770955)) (node (lf 59927477755949) (lf 1153029266142167052) (lf 59927477755949) (lf 59927477755949)) (node (lf 1495254455284219972) (lf 7010591507102250238000) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 141303419314385)) (node (node (lf 792713258540826760) (lf 123157516910646) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766673) (lf 96768029491236) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 9003074061943710777406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453)) (node (node (lf 10671579283) (lf 140753327874156) (lf 10671579283) (lf 10671579283)) (node (lf 33539064422427) (lf 129755526299716) (lf 33539064422427) (lf 33539064422427)) (lf 1827023) (lf 3490127))) (node (node (node (lf 1006706695) (lf 7379409281792660979736) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222823) (lf 91268860657676) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 8560118003799113007142) (lf 13893181639) (lf 13893181639)) (lf 925805)) (node (node (lf 11610988683) (lf 113260972589096) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 97866064740366) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465225) (lf 8560172052492199690288) (lf 5436465225) (lf 5436465225)) (lf 958549)) (node (node (lf 14295408787) (lf 1004392885984198664) (lf 14295408787) (lf 14295408787)) (node (lf 102266796662930) (lf 129753513033766) (lf 102266796662930) (lf 102266796662930)) (node (lf 1728663) (lf 1153051260938453072) (lf 1728663) (lf 1728663)) (lf 3522841)) (node (node (lf 990895282450497676) (lf 91268592222216) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150619963546) (lf 17181868148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925351) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 7600959361861928157208) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 8560027917512914272268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 8560081977201117233194) (lf 128107132035271) (lf 128107132035271)) (lf 1080995317913796814)) (node (node (lf 113810124955787) (lf 116560447045686) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288653839) (lf 6936723447322287325198) (lf 3288653839) (lf 3288653839)) (node (lf 62128917192721) (lf 1153055656837546032) (lf 62128917192721) (lf 62128917192721)) (lf 1693418338057388088)) (node (node (lf 10671546515) (lf 14966833214) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 103365904662576) (lf 101717107859607) (lf 101717107859607)) (lf 729113) (lf 3162419)) (node (node (lf 1315075283132653572) (lf 6936714436824497684488) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 35738356211743) (lf 9002776810074652622884) (lf 35738356211743) (lf 35738356211743)) (lf 16443613413) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 86871082516496) (lf 1138821) (lf 1138821)) (node (lf 126455112851590) (lf 8707691939896383438856) (lf 126455112851590) (lf 126455112851590)) (node (lf 1441187619047669808) (lf 7674692301558441803812) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7584161865)) (node (node (lf 6198790635083801870468) (lf 1294366) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 8560081960708442816524) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 8781587021274110623786) (lf 15772278987) (lf 15772278987)) (lf 132507192107185)) (node (node (lf 10035389090457605750792) (lf 1687630) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 1153051256509267982) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 1153055657374416952) (lf 1728659) (lf 1728659)) (lf 3260675)) (node (node (lf 828746454143238280) (lf 950373882396278832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 134152767569976) (lf 101717107875993) (lf 101717107875993)) (lf 1728667) (lf 3211591))) (node (node (node (lf 9463472261) (lf 100065222246416) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1153055654153191432) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620096901296) (lf 8781713118765142343716) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7449960491)) (node (node (lf 13624270987) (lf 116559507521576) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 1153035863212032012) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 1153022671488221232) (lf 61028331806735) (lf 61028331806735)) (lf 8892402629997261095088)) (node (node (lf 936845489248256136) (lf 116560715481146) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132504104607913) (lf 107763145932836) (lf 132504104607913) (lf 132504104607913)) (node (lf 729111) (lf 8707800059272789360708) (lf 729111) (lf 729111)) (lf 3490065)) (node (node (lf 12550627467) (lf 6124949611188743929864) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 129756331606096) (lf 105016045559979) (lf 105016045559979)) (lf 1585320401457315920) (lf 3473749))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 104463000387596) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 8560145025396877279270) (lf 13893165191) (lf 13893165191)) (lf 132507057873069)) (node (node (lf 11610988677) (lf 102266124582956) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884133) (lf 129751902421006) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 8707800048277673082928) (lf 62127843434569) (lf 62127843434569)) (lf 134706416615636)) (node (node (lf 14295408773) (lf 950349690858405902) (lf 14295408773) (lf 14295408773)) (node (lf 1089973376620322962) (lf 96768432144426) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2023575) (lf 9003074085033454960744) (lf 2023575) (lf 2023575)) (lf 3473695)) (node (node (lf 10551960982613777399830) (lf 101164197019656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094124077) (lf 6936723459416915230756) (lf 4094124077) (lf 4094124077)) (lf 1876069) (lf 3162467))) (node (node (node (lf 79791760605869320014209028) (lf 113259898847256) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034123400) (lf 1153011673955860492) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 8707664936990316838954) (lf 128107132035269) (lf 128107132035269)) (lf 1974385)) (node (node (lf 927828394321764490) (lf 109963645616186) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228210727) (lf 8560054940210190172174) (lf 4228210727) (lf 4228210727)) (node (lf 114912858284177) (lf 1153035865762168882) (lf 114912858284177) (lf 114912858284177)) (lf 16846315707)) (node (node (lf 12282159239) (lf 2097375) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 127555160834096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101272265) (lf 3359035)) (node (node (lf 1315106069726666756) (lf 1153011673687425032) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4228341791) (lf 6936768495413189017636) (lf 4228341791) (lf 4228341791)) (lf 16443547813) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 7600815242275805528080) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 8560136001704948105224) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744829) (lf 7674701308757696561188) (lf 141300197744829) (lf 141300197744829)) (lf 108807456308923179341512744)) (node (node (lf 7379454317793767399558) (lf 105563719991326) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 1153018271025725452) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436432453) (lf 8781713122063677227050) (lf 5436432453) (lf 5436432453)) (lf 141303419363505)) (node (node (lf 114908697059469) (lf 131956428636256) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605713) (lf 96766955749396) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544182333624451366932) (lf 8707908141265799938108) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3547567)) (node (node (lf 972878684850667656) (lf 140751649783858) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532897432) (lf 127555966140476) (lf 105565532897432) (lf 105565532897432)) (lf 9224371956932425629850) (lf 3490121))) (node (node (node (lf 10000375941) (lf 8265042144118633463824) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 6493893502061884063756) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910847266820) (lf 6494019617145101828134) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906726059)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 8781713105571002810380) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 8560136023695180660784) (lf 114912858300559) (lf 114912858300559)) (lf 16577896691)) (node (node (lf 10403094675) (lf 113262583201856) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863656) (lf 130852890460196) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 103367511432038938879508502) (lf 1153049061109858372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3277077)) (node (node (lf 12684796045) (lf 8559919828922833928200) (lf 12684796045) (lf 12684796045)) (node (lf 103916399583387) (lf 129757942218856) (lf 103916399583387) (lf 103916399583387)) (lf 1013431976714764496) (lf 3490135))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 129751768203276) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 8707908129171172032550) (lf 57729796874309) (lf 57729796874309)) (lf 1080994218402152620)) (node (node (lf 43432789811215) (lf 131952938975276) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 6493992582353198022670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965257) (lf 8707908134668730171440) (lf 7583965257) (lf 7583965257)) (lf 16577880247)) (node (node (lf 3691192343) (lf 14966669354) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 104465013653546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1153052362329145452) (lf 5973385289) (lf 5973385289)) (lf 3227941)) (node (node (lf 105014032031887) (lf 127552476479496) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559227) (lf 8781397866791225835556) (lf 12953559227) (lf 12953559227)) (lf 7315693605) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 92369580261406) (lf 92919001325703) (lf 92919001325703)) (node (lf 58827831877675) (lf 6494019602851450667020) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 8707691958588081111082) (lf 119311039013001) (lf 119311039013001)) (lf 62129856913489)) (node (node (lf 9346855575561) (lf 1523770) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449600043) (lf 8560081961807954444302) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353737) (lf 8707718987882426777656) (lf 132506252353737) (lf 132506252353737)) (lf 7852630077)) (node (node (lf 10330428896601853558792) (lf 1004403882979688484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 17181311024) (lf 1515577) (lf 1515577)) (lf 1007691) (lf 3350935)) (node (node (lf 94569275629700) (lf 8707610875103090622472) (lf 94569275629700) (lf 94569275629700)) (node (lf 106115691372703) (lf 8707655926492527198244) (lf 106115691372703) (lf 106115691372703)) (lf 7047274535) (lf 3375485)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 1153035862943596552) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557171377) (lf 8707745998485074772004) (lf 106115557171377) (lf 106115557171377)) (lf 132506789159081)) (node (node (lf 2885787659) (lf 123155906297886) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350181) (lf 8560136003903971360780) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315529797) (lf 1153055656434892842) (lf 7315529797) (lf 7315529797)) (lf 132507057856689)) (node (node (lf 97316510998665) (lf 105565330604086) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446929) (lf 1153018271562596372) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 1153052359107919932) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 1302683) (lf 1062977062656868435) (lf 1302683) (lf 1302683)) (node (lf 1531963) (lf 127556100358206) (lf 1531963) (lf 1531963)) (lf 794719) (lf 3359055))) (node (node (node (lf 13221666949) (lf 8855364976076177129488) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 8781289767206029213708) (lf 97318121824421) (lf 97318121824421)) (node (lf 125357748953220) (lf 7674638259462424887334) (lf 125357748953220) (lf 125357748953220)) (lf 16846250155)) (node (node (lf 3020038157) (lf 105564391079976) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125925) (lf 1153055654421626892) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 8707718983484380266544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880243)) (node (node (lf 1243006692703223812) (lf 8855446071655795523656) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1378164162030886930) (lf 101166210285606) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 2023641) (lf 8707908152260916215888) (lf 2023641) (lf 2023641)) (lf 3408153)) (node (node (lf 103364428988556) (lf 6493893499862860808200) (lf 103364428988556) (lf 103364428988556)) (node (lf 138001528610987) (lf 130857722298476) (lf 138001528610987) (lf 138001528610987)) (lf 1594336947366314084) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 6272631652368769122316) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 6789194546121779052586) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1957999)) (node (node (lf 113809185431691) (lf 116559775957036) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686631) (lf 8560027918612425900046) (lf 3288686631) (lf 3288686631)) (node (lf 7583965201) (lf 8781713125362212110384) (lf 7583965201) (lf 7583965201)) (lf 7852597305)) (node (node (lf 10268893331) (lf 14966734898) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 134151828045866) (lf 135802102669491) (lf 135802102669491)) (lf 794713) (lf 3162407)) (node (node (lf 999903581552459918) (lf 17180983304) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 6936741473815424745508) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3482023))) (node (node (node (lf 92918464454789) (lf 100066161770526) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266125508746) (lf 8560054939110678544396) (lf 102266125508746) (lf 102266125508746)) (node (lf 7969930299079227113608) (lf 8560136020396645777450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722695729)) (node (node (lf 44531361898505) (lf 123158187999296) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449600015) (lf 8707745986390446866446) (lf 7449600015) (lf 7449600015)) (node (lf 1080987069898670280) (lf 8707908139066776682552) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 208914994790460)) (node (node (lf 10330573028832560988168) (lf 1071972720797663268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655849) (lf 134152364916786) (lf 3825655849) (lf 3825655849)) (lf 1827037) (lf 3473729)) (node (node (lf 125355869642884) (lf 6789194527430081380360) (lf 125355869642884) (lf 125355869642884)) (node (lf 105565935583390) (lf 6936804524210208047140) (lf 105565935583390) (lf 105565935583390)) (lf 16577798375) (lf 3473789))))) (node (node (node (node (node (lf 155659) (lf 83572547584016) (lf 155659) (lf 155659)) (node (lf 127004935774343) (lf 6936804508817045258248) (lf 127004935774343) (lf 127004935774343)) (node (lf 11806208975238779568176) (lf 8781478931584518651940) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15503777959)) (node (node (lf 110511187435657) (lf 116558836432926) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 6789194529629104635916) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7674728333653995716650) (lf 1663051) (lf 1663051)) (lf 132507192107241)) (node (node (lf 44533509398537) (lf 131954818023496) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703085) (lf 8781695092272004923406) (lf 7583703085) (lf 7583703085)) (node (lf 679955) (lf 9003074058645175894072) (lf 679955) (lf 679955)) (lf 141303352131776)) (node (node (lf 101715094446217) (lf 950362887279837232) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617518104) (lf 127555697705016) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 2056415) (lf 3260741))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 9003074032256896827400) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 8707908128071660404772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1080992019110232232)) (node (node (lf 13624254603) (lf 105564391079976) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416781) (lf 8560226075896518934540) (lf 59926672416781) (lf 59926672416781)) (node (lf 1495239061718728716) (lf 8560118009296671146032) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 141303419314353)) (node (node (lf 936828446616682632) (lf 131953610063926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 132504104607917) (lf 101166076067876) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1153051259730493502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 10671579275) (lf 140753864745076) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 134153572876356) (lf 34638576115755) (lf 34638576115755)) (lf 1826975) (lf 3342673))) (node (node (node (lf 2617319431) (lf 7600770210677578252312) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 93467883945996) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 9002839861568947552294) (lf 15503794375) (lf 15503794375)) (lf 7584194605)) (node (node (lf 9731940485) (lf 116559507521576) (lf 9731940485) (lf 9731940485)) (node (lf 103915728511117) (lf 103363622961166) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223439) (lf 8707746005082144538672) (lf 6510223439) (lf 6510223439)) (lf 134706416615636)) (node (node (lf 10268876933) (lf 1004393985495842824) (lf 10268876933) (lf 10268876933)) (node (lf 133053390700723) (lf 130853024677926) (lf 133053390700723) (lf 133053390700723)) (node (lf 1826967) (lf 1153052360450097232) (lf 1826967) (lf 1826967)) (lf 3359007)) (node (node (lf 120958896734348) (lf 93467615510536) (lf 120958896734348) (lf 120958896734348)) (node (lf 9224218816401005428890) (lf 6272640672762163413028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1990887) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 8707601870102859120652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 8707655929791062081578) (lf 114912455614601) (lf 114912455614601)) (lf 131957436268750)) (node (node (lf 113810124955783) (lf 131953610063926) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485351) (lf 6494019603950962294798) (lf 7449485351) (lf 7449485351)) (node (lf 101553901350691461298454544) (lf 8707709977384637136946) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1693417238545760312)) (node (node (lf 12282159251) (lf 15839420524) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 104465416306736) (lf 135802102669479) (lf 135802102669479)) (lf 15101272277) (lf 3359031)) (node (node (lf 1315106069726691365) (lf 8560027915313891016712) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 4362592287) (lf 1153014974101405732) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 9002839845076273135624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1441187618913452080) (lf 8560136017098110894116) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7584161833)) (node (node (lf 7379382255801213173892) (lf 100066161770526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 8707655913298387664908) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893197963) (lf 1153035865225297962) (lf 13893197963) (lf 13893197963)) (lf 141303419363561)) (node (node (lf 10035389090457605734408) (lf 123159530176596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7583834161) (lf 1153055654555844622) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 8707718990081450033212) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 972861642219094152) (lf 1044957720908464176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 17181376568) (lf 106115288604825) (lf 106115288604825)) (lf 2056395) (lf 3408201))) (node (node (node (lf 10000343173) (lf 102264245534736) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 78074720927756) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 9003074047650059616292) (lf 1613893) (lf 1613893)) (lf 16040960235)) (node (node (lf 11476885643) (lf 123156577386536) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 8707908114877520871436) (lf 59927477723149) (lf 59927477723149)) (node (lf 100948774286038799349235726) (lf 7010609521500759752752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9445818464107209818288)) (node (node (lf 936845489248239752) (lf 131953878499386) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030800529) (lf 114360215797796) (lf 132503030800529) (lf 132503030800529)) (node (lf 974919) (lf 1153035866970128452) (lf 974919) (lf 974919)) (lf 3522833)) (node (node (lf 10403094669) (lf 6493884492663606050824) (lf 10403094669) (lf 10403094669)) (node (lf 138001528627387) (lf 130855843250256) (lf 138001528627387) (lf 138001528627387)) (lf 193520556818520) (lf 3490133))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 107761535320076) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035941177416278150) (lf 8707745999584586399782) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507057823917)) (node (node (lf 774698310208405636) (lf 105564659515436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 130851414065166) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 8781587024572645507120) (lf 62128917192783) (lf 62128917192783)) (lf 16443539668)) (node (node (lf 954846693886673028) (lf 14161313828) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 97867943788586) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 1153051262549065832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 103363220307976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7674593222366639472676) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 8265096191712208519192) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 6494001588452941152268) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 1153019372550635562) (lf 114912455598217) (lf 114912455598217)) (lf 62129856946281)) (node (node (lf 927828394321764486) (lf 116560715481146) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 2886000655) (lf 8707628892800135020558) (lf 2886000655) (lf 2886000655)) (node (lf 132506252353743) (lf 8560136028093227171896) (lf 132506252353743) (lf 132506252353743)) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 1004393987374891044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 129754184122416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101272217) (lf 3522875)) (node (node (lf 95119098552453) (lf 6494001586253917896712) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 7231916400593078714404) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 3506553)))) (node (node (node (node (lf 80273610948740) (lf 92368640737296) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833174565) (lf 1153024867827154952) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 8781505953182282924068) (lf 106115691389105) (lf 106115691389105)) (lf 128108608430249)) (node (node (lf 7379454317793767399556) (lf 109961766567966) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538124898317) (lf 7010591487311040937996) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315529803) (lf 9003074050948594499626) (lf 7315529803) (lf 7315529803)) (lf 132507191877809)) (node (node (lf 97316511015049) (lf 1835104) (lf 97316511015049) (lf 97316511015049)) (node (lf 62125695672337) (lf 129752305074196) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 1153049060572987452) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178761)) (node (node (lf 972878684850651272) (lf 1044957721445335096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040758936) (lf 129754989428796) (lf 101717040758936) (lf 101717040758936)) (lf 15101305045) (lf 3391821))) (node (node (node (lf 11074117765) (lf 8855337954478412857360) (lf 11074117765) (lf 11074117765)) (node (lf 57728186064937) (lf 7674485122781442850828) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377215173) (lf 6936741474914936373286) (lf 125908377215173) (lf 125908377215173)) (lf 16846282987)) (node (node (lf 1140957195) (lf 7822257249148155150376) (lf 1140957195) (lf 1140957195)) (node (lf 97318390292621) (lf 9003074034455920082956) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 8707709976285125509168) (lf 131405666967695) (lf 131405666967695)) (lf 16846332147)) (node (node (lf 12013707411) (lf 8265069196502723313736) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 134151425392676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777875) (lf 8781713136357328388164) (lf 1777875) (lf 1777875)) (lf 3293461)) (node (node (lf 14832279693) (lf 8707493781512778776584) (lf 14832279693) (lf 14832279693)) (node (lf 138001394393259) (lf 130857453863016) (lf 138001394393259) (lf 138001394393259)) (lf 1153045214564942040) (lf 3359067))) (node (node (node (lf 13355835527) (lf 116558433779736) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 130851279847436) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8781695105466144456742) (lf 44535120437257) (lf 44535120437257)) (lf 131957302050988)) (node (node (lf 5301739535) (lf 1409068) (lf 5301739535) (lf 5301739535)) (node (lf 8707709976289488486540) (lf 6789140487533087719438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416017) (lf 8781695110963702595632) (lf 5436416017) (lf 5436416017)) (lf 16577781943)) (node (node (lf 2080563219) (lf 14161412144) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091763) (lf 107763548586026) (lf 105015777091763) (lf 105015777091763)) (node (lf 729173) (lf 1153055660864077932) (lf 729173) (lf 729173)) (lf 3260709)) (node (node (lf 105014031999119) (lf 129751499767816) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 1153012775078117412) (lf 12685107373) (lf 12685107373)) (lf 7852564549) (lf 3408241))) (node (node (node (lf 110511187370119) (lf 7379454321087469649950) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736881380184383498) (lf 6789167508031340363788) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107132035209) (lf 1153022671085568042) (lf 128107132035209) (lf 128107132035209)) (lf 62129856913457)) (node (node (lf 26939175854093) (lf 109964048269376) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449436175) (lf 1153018271159943182) (lf 7449436175) (lf 7449436175)) (node (lf 123709085524113) (lf 8560172056890246201400) (lf 123709085524113) (lf 123709085524113)) (lf 208915397509228)) (node (node (lf 10330573011789929414664) (lf 1004406082002976804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 103366038880306) (lf 35737953558553) (lf 35737953558553)) (lf 614427) (lf 3375425)) (node (node (lf 125355869667493) (lf 8781397851398063046664) (lf 125355869667493) (lf 125355869667493)) (node (lf 105015911309471) (lf 8781442902787499622436) (lf 105015911309471) (lf 105015911309471)) (lf 7449927719) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 102264245534736) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 8707908112678497615880) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728441) (lf 8781532974780047196196) (lf 141300197728441) (lf 141300197728441)) (lf 1080992019110461640)) (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 8707709956493916209164) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436383245) (lf 7674647272159237783600) (lf 5436383245) (lf 5436383245)) (lf 141303419347153)) (node (node (lf 114908697043081) (lf 109963377180726) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766697) (lf 8707908119275567382548) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406084) (lf 8560226103384309628990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178765)) (node (node (lf 1269907) (lf 1062977069569114216) (lf 1269907) (lf 1269907)) (node (lf 34638710399027) (lf 129755123646526) (lf 34638710399027) (lf 34638710399027)) (lf 778319) (lf 3408207))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 1152999579327774732) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358554259588) (lf 8560081975002093977638) (lf 125358554259588) (lf 125358554259588)) (lf 15772246187)) (node (node (lf 9887652990688889487364) (lf 7600959370658021179432) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125901) (lf 90169483231246) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 9002866888664269963312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846315699)) (node (node (lf 1243039678052057092) (lf 131954818023496) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 102816619585683) (lf 103365233573926) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 8781695128555888640080) (lf 1777815) (lf 1777815)) (lf 3424537)) (node (node (lf 120956615032972) (lf 8559928836122088685576) (lf 120956615032972) (lf 120956615032972)) (node (lf 7010609527555859234970) (lf 134156257230956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892581) (lf 3375457))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 6493992581253686394892) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877768) (lf 6936768498711723900970) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584211023)) (node (node (lf 87420906365063) (lf 102266795671606) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259883) (lf 8707601871202370748430) (lf 4228259883) (lf 4228259883)) (node (lf 62128917192777) (lf 9003074054247129382960) (lf 62128917192777) (lf 62128917192777)) (lf 1693418338862825560)) (node (node (lf 10671562903) (lf 14161510460) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 17181261866) (lf 105015777091751) (lf 105015777091751)) (lf 6510288921) (lf 3260711)) (node (node (lf 999903581552427150) (lf 6125057697579801018376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592315) (lf 7674611236765148987428) (lf 4362592315) (lf 4362592315)) (lf 16443580645) (lf 3506545))) (node (node (node (lf 110510650499205) (lf 102265185058846) (lf 110510650499205) (lf 110510650499205)) (node (lf 128655344107691) (lf 8707628891700623392780) (lf 128655344107691) (lf 128655344107691)) (node (lf 8560226109437932765320) (lf 8707709972986590625834) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722499121)) (node (node (lf 44533509398543) (lf 131954281152576) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450033) (lf 8560226076996030562318) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 8781695115361749106744) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141303419248833)) (node (node (lf 10330573028832560971784) (lf 1004399485067329574) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655833) (lf 17181327410) (lf 3825655833) (lf 3825655833)) (lf 1810643) (lf 3506497)) (node (node (lf 1368103) (lf 7231916385199915925512) (lf 1368103) (lf 1368103)) (node (lf 105565935550622) (lf 7010591500505180471332) (lf 105565935550622) (lf 105565935550622)) (lf 15638257863) (lf 3506557))))) (node (node (node (node (node (lf 1161938600137375748) (lf 86871082516496) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100066833784966) (lf 7010591485112017682440) (lf 100066833784966) (lf 100066833784966)) (node (lf 1441187619047702584) (lf 9002839860469435924516) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1908841)) (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 6936768482219049484300) (lf 26941055131685) (lf 26941055131685)) (node (lf 647243) (lf 8560172049193664806954) (lf 647243) (lf 647243)) (lf 141303419363565)) (node (node (lf 10035389073414974177288) (lf 1638472) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 1153049057485979662) (lf 3288670225) (lf 3288670225)) (node (lf 1745107) (lf 1153051259327840312) (lf 1745107) (lf 1745107)) (lf 141303352131776)) (node (node (lf 119309428007061) (lf 846773493344731184) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719529) (lf 129754720993336) (lf 106115288719529) (lf 106115288719529)) (lf 1826971) (lf 3293509))) (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 1153051256106614792) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231151792) (lf 8781695104366632828964) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1080992018976014504)) (node (node (lf 10403045515) (lf 109962437656616) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 8707800028486463782924) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495254455284219916) (lf 8707691961886615994416) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 141303419117745)) (node (node (lf 7674638247921714299016) (lf 105565599039546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030833297) (lf 103365099356196) (lf 132503030833297) (lf 132503030833297)) (node (lf 729171) (lf 1153052359242137662) (lf 729171) (lf 729171)) (lf 3440913)) (node (node (lf 12550660251) (lf 5239505895649074839560) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 17181474884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1843297) (lf 3391829))) (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289447) (lf 96766418878476) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 1153022670817132582) (lf 13490512007) (lf 13490512007)) (lf 7584194605)) (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 104463134605326) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965263) (lf 1153029268558086192) (lf 7583965263) (lf 7583965263)) (lf 16443654372)) (node (node (lf 14295441557) (lf 1004399483054063624) (lf 14295441557) (lf 14295441557)) (node (lf 133053122240658) (lf 134151559610406) (lf 133053122240658) (lf 133053122240658)) (node (lf 2023623) (lf 1153055658985029712) (lf 2023623) (lf 2023623)) (lf 3408159)) (node (node (lf 1302559) (lf 96766150443016) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 6494001601647080685604) (lf 1548349) (lf 1548349)) (lf 1990891) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 8781388846397831544844) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 9002803834970951778346) (lf 128106595147913) (lf 128106595147913)) (lf 131957436235982)) (node (node (lf 711647915559436422) (lf 1490998) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600049) (lf 6936741461720796839950) (lf 7449600049) (lf 7449600049)) (node (lf 123709085573321) (lf 8707718984583891894322) (lf 123709085573321) (lf 123709085573321)) (lf 2056315)) (node (node (lf 10671546503) (lf 15839518828) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 107763951239216) (lf 105015642841255) (lf 105015642841255)) (lf 14564368585) (lf 3506487)) (node (node (lf 10773348923201055662084) (lf 8707601867903835865096) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4228341815) (lf 6567833613938326896676) (lf 4228341815) (lf 4228341815)) (lf 15906676901) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 7084306408210998558736) (lf 1138823) (lf 1138823)) (node (lf 126456052375686) (lf 1153022668803866632) (lf 126456052375686) (lf 126456052375686)) (node (lf 106115691421881) (lf 8707709969688055742500) (lf 106115691421881) (lf 106115691421881)) (lf 62129453998121)) (node (node (lf 7379454313395251101828) (lf 8264979101420431556638) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 8781442889593360089100) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772246155) (lf 8707908131370195288106) (lf 15772246155) (lf 15772246155)) (lf 132507192074449)) (node (node (lf 79724190736521) (lf 131955623329876) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703057) (lf 90169885884436) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 8560226102284798001212) (lf 64327135043605) (lf 64327135043605)) (lf 3482023)) (node (node (lf 972878684850667668) (lf 1062965522348212272) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 104466221613116) (lf 864792845495894168) (lf 864792845495894168)) (lf 1663131) (lf 3424585))) (node (node (node (lf 11074084997) (lf 7379562399781945344016) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 6051171644292049518604) (lf 57728185999397) (lf 57728185999397)) (node (lf 5704851525) (lf 1153051257985663012) (lf 5704851525) (lf 5704851525)) (lf 16846266603)) (node (node (lf 13624500363) (lf 131952670539816) (lf 13624500363) (lf 13624500363)) (node (lf 90671650296583557193433100) (lf 8781695091172493295628) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465358) (lf 7231970450385677025328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445818463007429755056)) (node (node (lf 3422724115) (lf 7600959383852160712768) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607889) (lf 127554355527716) (lf 132504104607889) (lf 132504104607889)) (node (lf 581655) (lf 8707908145663846449220) (lf 581655) (lf 581655)) (lf 3178773)) (node (node (lf 12684845205) (lf 6789032397843495747592) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648939) (lf 134154378182736) (lf 103916399648939) (lf 103916399648939)) (lf 193520556818512) (lf 3359063))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 114358605185036) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 1153029267886997542) (lf 1646665) (lf 1646665)) (lf 131957302051044)) (node (node (lf 1171471) (lf 109962706092076) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 17181032462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412305) (lf 9002947953457562779696) (lf 53331750412305) (lf 53331750412305)) (lf 2023543)) (node (node (lf 1237015) (lf 14966620196) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 101166478721066) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1153052362060709992) (lf 1777753) (lf 1777753)) (lf 3522847)) (node (node (lf 10551960982613777367054) (lf 104462731952136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423172670715281452) (lf 8560036937906308562980) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 7852597349) (lf 3342697))) (node (node (node (lf 92918464454791) (lf 116558433779736) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 8560036924712169029644) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 6936804527508742930474) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946257)) (node (node (lf 927828394254614662) (lf 123157785346106) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449436199) (lf 7231916388498450808846) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573265) (lf 9002857885863061717048) (lf 123709085573265) (lf 123709085573265)) (lf 138004951548090)) (node (node (lf 1253401) (lf 950356289404665892) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 130853695766576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564270233) (lf 3244349)) (node (node (lf 125905692598437) (lf 6789149491433807593480) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405495) (lf 7674638258362913259556) (lf 106115691405495) (lf 106115691405495)) (lf 9003074085041038983332) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 7600833256674315042832) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8707745983091911983112) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 7674728330355460833316) (lf 141300197744825) (lf 141300197744825)) (lf 132506789388489)) (node (node (lf 1138699) (lf 8265096195010743402526) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 8560117989505461846028) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315480645) (lf 1153051258388316202) (lf 7315480645) (lf 7315480645)) (lf 141303419347177)) (node (node (lf 114908697059465) (lf 1966192) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416572945) (lf 17181081620) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 8781713131959281877052) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 1269787) (lf 1062965523153518652) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 134153036005436) (lf 864792845495894168) (lf 864792845495894168)) (lf 1843421) (lf 3457357))) (node (node (node (lf 13221601413) (lf 109960827043856) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 8559928838321111941132) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 6789194543922755797030) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819)) (node (node (lf 3020005387) (lf 102265856147496) (lf 3020005387) (lf 3020005387)) (node (lf 130304007577771) (lf 1153051256375050252) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 9002857881465015205936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 8855365006862502707272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564830864) (lf 17181212708) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1827033) (lf 1153051260133146692) (lf 1827033) (lf 1827033)) (lf 3326229)) (node (node (lf 14832607381) (lf 1152998479547695112) (lf 14832607381) (lf 14832607381)) (node (lf 105015911276715) (lf 134155988795496) (lf 105015911276715) (lf 105015911276715)) (lf 1153045214564942032) (lf 3391835))) (node (node (node (lf 11208417415) (lf 123155503644696) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 134149814779916) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1153049059096592422) (lf 57729259970569) (lf 57729259970569)) (lf 130307833233580)) (node (node (lf 5301854223) (lf 100067101294636) (lf 5301854223) (lf 5301854223)) (node (lf 8707709974640019669132) (lf 7010501416418004992014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096337) (lf 9003056039848619868208) (lf 7584096337) (lf 7584096337)) (lf 135805928259766)) (node (node (lf 2080563207) (lf 14966718512) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957927) (lf 127554758180906) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 1153055660998295662) (lf 5973385241) (lf 5973385241)) (lf 3309861)) (node (node (lf 999886538786652302) (lf 130851011411976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 6494019616045590200356) (lf 12953559213) (lf 12953559213)) (lf 7852564517) (lf 3441009))) (node (node (node (lf 110512261111943) (lf 8264898036627138740254) (lf 110512261111943) (lf 110512261111943)) (node (lf 102815948431499) (lf 6936741460621285212172) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 7010609518202224869418) (lf 128107668906121) (lf 128107668906121)) (lf 62129856716849)) (node (node (lf 44531361898509) (lf 113262583201856) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228177935) (lf 7010609502809062080526) (lf 4228177935) (lf 4228177935)) (node (lf 132505178546321) (lf 1153029269094957112) (lf 132505178546321) (lf 132505178546321)) (lf 208915397509180)) (node (node (lf 10330573028832560988180) (lf 1044957720103157796) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543159) (lf 104465550524466) (lf 4362543159) (lf 4362543159)) (lf 1007643) (lf 3408193)) (node (node (lf 1026915284316102788) (lf 1153012773199069192) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 864796144299327646) (lf 9002803831672416895012) (lf 864796144299327646) (lf 864796144299327646)) (lf 6912794663) (lf 3416479)))) (node (node (node (node (lf 1409392645) (lf 105562780467216) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 8781695088973470040072) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728433) (lf 8560226089090658467876) (lf 141300197728433) (lf 141300197728433)) (lf 1080992019110461608)) (node (node (lf 9597722763) (lf 94569274638376) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 1153024868095590412) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315529741) (lf 9002812845468741419056) (lf 7315529741) (lf 7315529741)) (lf 141303419347121)) (node (node (lf 114910844559501) (lf 113261912113206) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 91270471270436) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117540287063797563540) (lf 8707908142365311565886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195149)) (node (node (lf 1269899) (lf 140753058463827) (lf 1269899) (lf 1269899)) (node (lf 34638710399019) (lf 134153170223166) (lf 34638710399019) (lf 34638710399019)) (lf 778271) (lf 3440975))) (node (node (node (lf 7231862348606289805445) (lf 8855446040869469945872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 81373255860236) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 8781442903887011250214) (lf 5302198343) (lf 5302198343)) (lf 1941613)) (node (node (lf 9731940491) (lf 7822320299542938452008) (lf 9731940491) (lf 9731940491)) (node (lf 103915728511141) (lf 91268994875406) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 1153025970023153712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157)) (node (node (lf 1243039678253408260) (lf 8855446074954330406990) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 133603213631667) (lf 114360350015526) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728711) (lf 1153049061915164752) (lf 1728711) (lf 1728711)) (lf 3473689)) (node (node (lf 120958896783508) (lf 1152999579059339272) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029098) (lf 17181802604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925349) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289417) (lf 6789140486433576091660) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 7010555475006696325162) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080995317913796814)) (node (node (lf 113809185431687) (lf 105565330604086) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288686607) (lf 8781388847497343172622) (lf 3288686607) (lf 3288686607)) (node (lf 53331750363153) (lf 1153051258790969392) (lf 53331750363153) (lf 53331750363153)) (lf 1693418338862825528)) (node (node (lf 10268893319) (lf 14966816828) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091735) (lf 97868346441776) (lf 105015777091735) (lf 105015777091735)) (lf 729161) (lf 3162411)) (node (node (lf 8191210140077751713934) (lf 6493992579054663139336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244511) (lf 8560054952304818077732) (lf 35738356244511) (lf 35738356244511)) (lf 15638241477) (lf 3539313))) (node (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (node (lf 128654404575370) (lf 8781415867995595816972) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560262138234951729288) (lf 1153024870108856362) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129454063665)) (node (node (lf 26939175837705) (lf 1572928) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288703017) (lf 8707800029585975410702) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898670224) (lf 9003056044246666379320) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17248944352)) (node (node (lf 84122774184073) (lf 1004403883113906214) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 103366441533496) (lf 4362543145) (lf 4362543145)) (lf 1810635) (lf 3522881)) (node (node (lf 3691323431) (lf 7674638242969750470664) (lf 3691323431) (lf 3691323431)) (node (lf 105015844192414) (lf 7674674287159932289060) (lf 105015844192414) (lf 105015844192414)) (lf 15638257831) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p24660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184474645ad8b3616b274fc4f7010a06342a484808f1b156c3c64e9d86f61b443704e118dd238423c6c78d0ded3a6e2cf815103951c4638884049d3304e42904e978fd21e3a74ace4b02e53a36746817a9d270574042818c9d23383c3714e3f8b4a110c2758e3e9d1f1b4437145138a06144a746c5310dc52366306861111b1117621f845c8faf1fa43eb474f8b3e1d3a745c15102ed3a2604284f702553a1e02f817a9d0b08e44f54e83831a05841c84e818a9206323d6c7c70f591cb63c0872c8e4f05cc724872693eb287c4f4821913e91e6e400879a82fb17e432f417382fa14ac0b94c3f9c921de23ecc7db0fb12b866198ae105ea30fa6b6cc3d047235b20ffc1ff06a538362748d708feb167c706478d8dc20db61b687f48eeb0f7c0a884070eea1e3273fce170eed39e62b18e789cfb39ac37041df8b4a05a40d381de9cf712142c94e7982ee3804370436d8fee1f921b5c36b0a960db2727ce4f0db939de0a381610ad2063a73ac5810b060f02739c5030d861452710c5a51c4139c63ba840a9c7b033c71e4e6f810a35fa72ec5a10dfa3972736cd81037939ae6bd87e49cd301e403680149ccf0cbc2154e118b36156c7084da78a0e369a732c02b01991d9640087649cc71f943704e318b2e066c2d2815d0ada358c6c585b50826105c0e08e31037d388e2cc8e229cc3027c00a47af90021ebc2994da58a0e369272fc6bf0dc11dfe3c0877e8f431f6c3d04e5d89f216da72dc55f0c161b8a72cc3ef07a6108a1f9c19b07e516a62ac84dd0b51395e28485929cab028400a4e53805a01b46c08e1d017e0702728c4f10979393e296845c9ad316941f88d688e9f387c0a887c903961e043a74e4d82ee392e3e08e498fd21cf2723c5970a41383670681ca9c8b1fdc3fa86f89c5f1df43e387c50b5938b62cd81990b561ef4400815107d638b23a2ce2f0e89390e25a86629c83166c26885aa9c7f038425c45218a0e148271ec0b3024538ee02e817a8a3b141c28e4e398f8e1f1271bc62d0d0a37f239cc1350685025639c81768127024c00480949c6b0c342054e338dd20f2437b4e318326027c0248e1c9c5f20043de4e2d8e8a072a1f9c5a507e605a40ec4d9182ce3642715c1a501b2075a714c597037d38562ab85031c29389e6b284071c4b1f143e3877c9c47051c0df4e2187ea05a46b44e1f8aba16b270ec1450282005270dc5a10b2e16d270cc4430901385e3fb87f48f1b167c1ef81990395117e22f87a70fee1e323d4c7e90f51385628a81770f4e1fdc39d4e1382ba063a708c6f70b5a35e66bc87f48e9b1f1c3a64e0f8f8a1f1c3f64e0d880e1dd63a288010ee919662d086589c1700a40f34e098ace166428f475b8146367238ac0670eb61fbc38a46058c0a180c2a64e078c72198228dc6050a3538161c883651c0715343028dec9c031fb43a0c7c70e8137fe2ed861e9bfb176c3294dfb8c66028c15e82809bf317fc6e84df7815a164a6fac63304f937ce1cd83ce9be317fc1238dc69bdf01442a647718fa21dc26f6c059041537ae0a68599038137a6054827e9bcf1adc1a34de58d7a0d1a3c3c7bb0f0d378e2e083469bc3028c13d4ddf8bf617226eec4470029376e28784329bb300441a341e58bae07926ebc66b0c9d3756335861e9ba7159c2a6451b80b208320d5c03b0a3506a60d581a900293746029820e8e3f1fc438f47098e12001a346c5f90d1a19826e7c5e70ca11d8e31d85928e871fbc3b1471382f61c4c3a14dcd8bc207e26e5c5e703f1372602c854c859300d416481f29b8f014c1054dc58bd607d26e1c1351b4537063f7875a9b7f00f42f681f89b7b193c6ddc62f0c62164a6dcc6b70d8d36de11d8db703ee36ae2de85bf1b5536de004800b041636d62e1827e9b6718cc13f4db1801607ea6d7c1a107811cd601e85ed08751c3638687349b5b17840fa475f8fde1d7a6d5c20b001e09fa6d4c53d06e11c8e3dd87229b4f159c6d2c5990a411e0e39087e10f05368e35b83489b4300f42f681f68ea71f843a94d9f8c7a02bc1404d9d8c7209fa32cc5950aca16ca32ac6550b7e19626cdc8010e8903b62fc861c81d703ac00780ec9b3306740d083489b2f09ac13185e10c391fae0578592814f14dc29a80a70156164a3c8c0a90c660a0a388c7e70fd21de2387c327019204a2297c7eb0fda1c3c38887910e82117429781789b2b1f6c3c84d938b4215ac27a85b29b2303746c546278d46189631385bd0c49363e2d085070aca15326c6c21f042627926c5c19b03ad35c62d18d709b1318e43314d878c7609fa31ac6350cbd36161e286eb8dda1bac2e44483834a005223ec4830a7211f228dc51b0bd210f2422c5ed03f518de06888448c6b18dc31a85928917122c2c98635097d360e2b78190908b03544224d81833a067c00a4d7f8ade064a6bec7bf1af71fdc3d34d798fee1efa6bbc487094935d624684be8f471c443d14d738b42139c6b8c443097935be22185a109ce12e26b6c9ed13f6088c50046678c720a0a332c6670b86199239cc74510021ce20cac27b04fe068431d863d0b25062e0ca853d03150efe1d980ad05010ef61df8591077935ae2ee861c9ad3069c0ec4d678ac60df43704d658b3615442d64d63833607626b0c59b09b2357e2ae85a881430284052c0a50b2535762df8d5b807207ea6acc135068d) (q (ReplayFast.packedGroup 6 0xa1c14f829b18f93e76147829319693e6e145828914c12a06143829d15013e66098816c9d5b00247564f9780723e562f581fa9f27002c009814c9f233574140486d8ab621b27c7c03b087921b62aa856310d9118e23884630a993e362fe85fb0a993e2e269845e9f131e542534ecb9d96241a7c3c28f053631a27c2c5e7059a07ea7c1c6d110553de66fd8415082e2d745b982db169139367268d609ecf04e41c6838706e624442aa85571ef23d9a4d2cb8f082e2e624d1c9a30de626927c0c42f0a253dfe71c85aa9efb1b847bdce0f0b553de6368885c92471b444914f778d7635627bac3c11b0e0ef27b9c00b04fd39ae2178e6a9ee313b42db4f6f857a36ca7b6c41d0b693dae019814c9ed315547b3c6c31df139e60a98e789ecb1b444734f638ad616d20ecc5b5081e14f40ec4f6188ae2e9a7afca2d137203fc5604f5d888613a4240456187c615842034f5b81120e2c0b08d7e9e6b3cd42d64f59886e052c7044f578d861b827aac5ff041d3d4e005808c9ea312643d84f4f815200527a6c60705fa1a0a6e7c6331b9d3a1e1c18e869e97028c13f4d659c1e35927a4c7c90e5a042a7a3c3c70ded3806030860b1c013d161f68f4381a2073a7a0c3e903321ef46cd8ebe9e7f18f4057827e9e7b0fac0e64f3b8bce3ce601a81fa9e6f16fc13f4f359c1e359a799c05f1e620e0c3f6874102f53cc61c1860d0dc915d60698575095d070e08381c90166065c0e14f2f845232aa796c7890eb106960d280e303ad3cae226854c9e531fcc37a4ecd81a63b5a735cd771d9a144236ece6b0db93c9e37487b08e171c2c3f64f258bba35ac3ffc5c50d8d1db63b687fe9e471ad43634f2182c2064a78fc443096d3c76039815f03193c6e2b984a69d2f1ed474b845a9e3302140c54f178a76152c0c64f15806e10e2789c54b031d3b2e2a884d1085e3b2a768ced10a293c4636d8b869e1f020c0c54f0d82ba1f5c6c88e1c9e17020c0c94ed59d2e1ed476a48458aee2112784c61b09ee0cb423e826d00763c1e2f6843c9e0b152c0c94f038f421f0a780c3e903323afa77fc15f1d6915d62ba81c89dfb01341324efb8a0e147c0de80371dc9117e217845f0a253be673e85149def00dc21d4ef58d7a356270fce1f0de93bce3e7826c9de303946c54eef813e0332776c59703813bae27985970ad616ca774c4a70ae61bd272fce5f0a411d2e3d0874a9dcf14c43704ee581420332700ced91c023a3a771c02d01193b860548d9c9dbf00ac066800f01193a6635f8e989d1f0df47474edd885e3b4a76dc20f04c93b660a9837d02f53b5e21f84ac9dab1b0c3058e4e82cb05ac0b24ed38d8635946becd7d0a213b466bd87bf0b593b3e217851309463b363cb87aa9d3f364408980bf018a3a7a765c5131af63b263df85aa8f471e8c3ee4e3d895a38f42534ec7818a0712762c5971cd93a7e6c58e6382c60052728c58f097d38be0eb81a707f138b632186809c2b14f46c54e0b8bd210ea366ce6b0a211b2636685c10d91155e2ab86c30a2a38546bd85311cc536362cb85b2908b033c0e448018d8616ac6be85148fef058c09b47f18c02083a3f4c5df0875116e22d86dc8fb71ed43ed87e9085a1afc29247098e121cba3f7c6c31acd14b601e884488b714b422d47e98c161b923f3c7c10b551f866cd87bd0b551f6e74b87b50c16116c29686e28fa300ec21d47cf805a00c428f47cd82d61f2e027854c8a4700e4291416582ca00522b0c59b1c5d14be2b0852e8f8f15bc74f47bb8aba38b2245c5a309151ee62d18e508f6f17647054781843a36320e6c59f039912b62ce84ac8a2b140c28a45118a0614422d7c59b0b5d07462cf81d08393167c0e441cf8b3e073a257c59d095d1db63c0876c8e171f1c385472b8f8e1caa3c9c7c70f251c663f087188e631fc439847978fb61e5a394c7db0e5114ce3f485328f6b1fa43f3478b8fee1e2a3cac7f70f291d863fb87608f6320043d8476b90021daa3b9c7730f9d1e963b987a48f131dcc3c4471b8f761c6a3b4c7d10ed11cce3e887328b771fbc2dd47098fde1c222ddc7cb0b751ece3e685ba8af31ee42bc47b18f6a15e23c5c7b70af114ce3d885328e171ecc29944418f161102003c70b000d3b0e2f982008b53166c2d44ec18bba1b1a75fc1590397167c0e545ab8b3616aa75ec3b704fa171c13d801306913aee0cd815d03b1359e3688d669d2715bc7494e098a0e38226c8c5a51b21362e2d28d8a9d7318046c44d758b4635d209bc50b026d16de2d085b68b6b16842da45b38b4216ca292c5070a49147e283851e8a47141c29144b98b4612e22dcc5a10b7112ee2d184ba896f168c25b44bd8b4612f225fc5a3097d07762d281dc83af16940eb41d98b4a07620edc5a503b5077e1fa81de9b6f0ac46db4eb7818a02fc75ac0151c3a056c0c64d638b4a358a759c5a51b2202fc087801502c6362a758c643177d3abe321848709453ab6008814c9abf15742cd817b1c96357a389c7130f913aae2ee86c51d53171430f4ea782a60d4a752c599018a052c0de4ea38b3206fc0e0814b02863a8605f80149c57168c221854c8faf1694715478f8fae1e3a746c7fd0f331f1c3cc4e1f8f5a1ff23e2c5e10c411cf62cd8e1f0f8a1f043e387e90fda1cf474647a78f4e14c43fb873b02f1037606c80dd00293a362b1838300ca) (ReplayFast.packedGroup 6 0x401a721c62d0c021a2472150078042079a802c46d0e69400e06481baa00315b40c74d6b8b8a35aa49bc4c509a224da7ffc62d0c9d185e04287c7031a185c2a4843d08f53ff62ac85aa9d2f157c3058e969ff715a403c814903193fe60a385990ad2147c29085e91d4a06f405f843b010a3bfc0c64ff7950e2fac1558cb49feb09f414180a305b13fce01885df08de10ea5dacbbb16de19ec5da4ff1864a19827f7c1470a3d3b267648215045a27c2764ca09042e310a659c44f0c3927b62688ec893bb22bc30588a68fdb1fb4115821f046e27723f6c7ed046208644f649df99663fbc65c47ed8fda277a7f7cbf9054e2a4a659ccb318220a7454f4cb385360a845354c7b9fde31ec606828719653fbe7f7828905362f7a7f7cbf1051e318a7f6cfed181a2a6c14e8cb29fdb3fb4545829b14c53fb615382a117e1236646c889e9fd700b40484fe994b20a9c59b4f659fd23d9453b829314c13d9614c8f649fd32a74607829118f93f967f28295054e2f827f2ca7d051e29927f1cc91051e30a2342c6851bfd3f762f381f699070e846414fb18e5a1f227d1c8a10c1a23927bdc37b0fcd3de6522828f14813d961558bda9d5f00d40f94ea38a0a0e52748c06f072939e65f18c2d051a2fda720cbf914d60a946174e01874a2d726b0cf7b0dc5269631c827c8fdb08945e347e78ab6183474885ac8e8309440f945178bce356a0bcc5e703e905de2ca85650b69025601d801480df0e3442d838711ce01bc700888a80df1414037817702a6166404a89150aba0dcc74c87c10b5905de0cd85990a7a145c6b1840f037d01be04a89151c0214141c3837300de05dc6b0887a82ef14142cc8095122a0dcc0cd8fb102f205dc29e8d631ad2362c1ed840f082e014c4d281c11ef23abc5df4177833614142cc8095122a01bc078855d071a0dcc0a981790a7a159c6b1840f082e10540df8b7302723b8c0bb89db1c9204143f341798a3e147409c86bf1cf101be41485050b323a8c28e86bf0a3e052c09c8095122a1574700838d070e0dcc1948e4102f221ec7cc8d6700de01443f6812b1c723e8a0bcc14f0d7e15747b286e10fda38e43a0817900ba03740ea812b1f4713042d54e418a0a1664751851d0d7e380404a8915070e0dcc72083c7081e0f4c6b1887d1fba1ba43c64e41870e14147008fe30b323a8c28e86bf012a24542ae8d670fda38e47f28e4111023e8c4448fe789ae16aa7f2c5990a3e052c6c8870c9d4720a4282853d1c023a8c4454fe390f6206c751cd63033636442078ea29fc3039407180149fbf03e45674d619db222042cc8d609db3157426f80610b56392c76c4d6182a6159c74c87c11ac13f76368887a9f1300e401e851e9eaf16fc3314f358b321472384c70902793a663da8e491d313abe2ad86f31e6938f67c487be9c03025448a8505071a0e1c473885b06e605642ad85ad0f7a1f046cd8e491e0207647ab88f28e771ccc09e41d98ac605da04ac5050aca16542da86fd122e0dcc1c3838d0a0a15942ca85b511ce10847b6885b03b2222c39d8faf11e60fa404a473b8da2165432c84c10272052c39d88291b2613bc38689071216396c3218487087e1f8c3f2879b0f2a01bc71e473b8ac6054c2b285950cb213040bb8e011cf21cec48386bf0f2a139c28e890b085a3aba0ecc5650b2a16d420b8f6d03b239867e48d630336052c0b381c11cc2076a7edc1a103813a662b18d671d3205da73cc6d11cf13f662f186c69cbf1b1c2f4851e8e9316042c183c2812b1b442b18f0103321d2404a87b50272397a7ebc605041d3f3e2a481670972123400a4f858c6212427abc1391deb16647d746ad84fe18e431986ac9d8f17642198f2d03d13ace1718b449acb00cc01b851e9abf16640a58ec690db066c0e040dd9f9203723d9c3c31dea0ef23b9c5db04cd1c366c08ea281bb0374241cfc903ba076c0b384828c83067c0ce807b80f601bc00a41c5806a3e120ddc1bb0b060712282cf570a0a24522cdc09f01d115c618a8b6c8a0b244443683870d863f3c47344518aba16b200cc4d10aba166c6af81770032114422b87af0ae2141425186410f661c3409e4759818a3aca309c6130ee61d62436cf57071a0e1c1b9885710aa213443686d10d8635943704ec9885e35dc3ca8ec89fab2d7c5b183a116953f4e29e854908fd3f4622580df09713f3e6b28d669f47021c7d14ea1818a3a827e6c4f702591fde0d187f69f97058c6b4436d8dc20db437d4fc982c6358a7e3c19b037d3f1625a84fe9f871314257c487095d3f061a383c09e8b05647a24e6382ce398a7dfc6551aa921962aa855f10c91c2e38586e29f7b15ac27a84809cfb1b0c73e4fbb922e182c4834fb58c861ba437c4f678ad613cc2dc4f579ece0dcc0ec8fb10da224442aa8fb51f761f8c7ab4fbb9b363c044454fb9885e2e9a7dbc42f1cfb39f42884fb58b2e3ebc4794767833a12442c9474d8e9a1d9a7d9c19d037d07662cb819b037e10740ec4fb1870e239a7d7c1a107a606fa75fc0c905b102560ac80951d7d3eb607784ef01cd3eae3688f6895232a441488c669f5309ec7cd4fa78c921be27d2c2cf0f220b627d1c61b09ee11f27d0c6c312193e6e7cd8fa31f4231741538a729f470a1c14e829b14ed3e861478291150d3e6e7cd8beb14ba0a545eb4f9b9f36296c1508bda9f3f))) (q (ReplayFast.packedGroup 6 0x108c09583731c75437e32585c89b5314ec6d44efd9dfa023286ec76d074d436e1e58fa6a1b321bc3dd892aa1af192483c50d58c9202ec2534f4382a23d0a869c1531c9904c60cd81311ac543460708d8a8263076c04f8130a19f13645d750cd8bca3e3a865c14703763d942b48e23006e432484b44978056108c1b8811b048a013404740699c2e35ec2aa86c30a22125c0344d7d89a210bc6be85aaa19341fc6c050c78bd61b1a862c4bb097e110c28050c38c92355285fc3c707a60f5c85f88f0a183192437d50bf8dd21be485ec64911a542ee1c188aea1731b0c4874ed38ab616b42818ed30d861efc70b87bd0b3e066437487b1092f125c37a50b782a23a1a85ac04d041d0cfe79186c7067e0f02859c7350a4942c6042856f037641fc75b508d8ade41fc846483589a220d2857c6bf20f715a483d50ad888e33aa371c56302f61b8c02e860704d5216642c837d11c942ae74590a99c961142853c147212e42963e7818ca147068406483d503811b3636186cca1430f8c1ef8918a13f0f243ba47a389b6197425787a31c5912be32e84aea13739fc2044e718012002c0734e198ad6139c70c4d7381a20f9473881ce8e97121c06981c90e9612b26b7c14302960052323c6471ade35cc242865b094e426c3cc87dc969f2e045bf839f169d3d361318f4d04d13dae0df8f6b038142765f98f9d18c9246e368891a99cf1b0c47c4ce5833e030c0e04c6b98d6320467383a11a1931ae6728c7d073a31aa672c3a5073e33923b3c0130a161d9a84dc6470d01031e06080c7002942666ff85db0ca5425e7b285691c1641ea77fc53d1dfd39e622584fa98cf39e4633829f050e3252633ccdd0526319a84ac5bf0b86188a849c15b026d424629a8543031d3c4e29d8f12a11f057c02d4e838ade02147418f18a11b15bc0428eb6a1171a5c0e2826ca113067c24680b08a831504284834906dd3a0629c8e80a10f111c02d4ceb890211ec2ef843c991b012441cc02b011d1e2e2b7818d031e02241c846e5991a33ac1d08d108dbf136c26b84c7107101ae2da85b309e61c02034c5030f150006034800100d514a636f85290dc94216269860b08bd1b362aa860b085e1b343724f2783323c9a841cf6520f63fec705508182c2020c1c581929c3f155470f507f82be01d40c6507d9eca051c83d85e9037a359421d507b828e369283cc55b0b561efc83bce170f2a1b0c40081391fc941d62b584e70b6539f62178e7ca0e707740ed853d0b0616ca838c4ef0b6614e429e84b902cf163c0eb413182ce04c400a4f7b8da23dea743c5631d0d3e2e2a98f8a9dbb156476e4f318ac63cc222fc55308bd24de26b8936a01718cc8054f9d850e3e72769c5511da53a3e2b18e8e8d0b17e43424f9980963e623a0c02f0e8121962b18864a0df02a413d506d856e37d26b4c15d1ad141ae2cb8d92932315944c850018712058480045a98b5213743e187d90d05374e2838dd2a0d305740c987d71cd141961919064a0cf0f247da506587ae032416a4ebf86463afa831c3d720c5416604186209eff3dfc3fe4fef85060b527f2c6f50df615cc1e384a7016606ea7b2c5991fdd2f4e2b285950a3927d67f28f648fdb1fb44fa822504622f4a70fc6c31c3d34ee69d8cc90ce234f262ac25103ed1fb650f8c55042e309a3c0c7ed20b21e045e7822913e1418e191842aa0c30ee42c9505fa0ba31cc14f8c5aa0bb0a1c1498ca69feb3fd41684fef8ad23fba30bc56f0c2d416e5428a99051a29d282cc7ed14022fc410b8c3ca0af094c827478f8b32147a265c1fb063a07e222ec4cb08ba1e3c34140db81b6123425c4e1f9c3e1452716c4db1c593b263f68ec920ae300411989e4a0af3b245f849918b2a147a4bcc5971319205e06b80d1102d20062ad880092eb002400780cc92e325d44b8829b055226424b8c971054625e282ac03720a7179421e4f6f84f609f400590509333028c7b7494f92ae257c14d894e9313161c2c285a520920f024bac99913120a7c4ba4fdd806a3f72828c5bf03ed254e4a78957050e254a827c5e1209b00d40fb504b929e259c14f8956a0930d741fe50478bfe0822822c22b053a227a4b9c02112e5410e2ff835d041141060cc8e9a93db157c4f6503f8bc2096481ec02f03ed2606033871b8e361d5a329c5c30ca525fe34b8dfe92fb008404c89738e4607aa4b6c96d130225c410a897c92db25cc4b6822712fd25ce10d821312e540ee026820c928f1804104494580a6081a4a1c94312fa251c10b897092872514109821d128525164a2822912d925de016808e929325dc81e894913020854116903aa07b25dc108897112e6086c119896d206a250a4a4c2110426089c114897f206a252281dc21112ee25f481a8946a07301341055037809a081a81ac04d206717fc105503181e602f2391c7570e4602f2817c5bf050540b6122804d205718041055029808a0802813c5a30b4a408a812c1131f89408e07880eaa043168c332501f864a1bfa80ec66b1ffd406e3488664a03302a433350178cd6199280ac6011b8d404e01081e2932b02a402980ee92ef25dc4ca8981045625ca808c60d06120dec652498d8ada16d24bbc977131a08bc4b84977844e08d44bb500f87520d9c1a24f9982fe3e62806c01b03cd402e2f382bb0cad402631982b71bd1401e2f885d10c26) (q (ReplayFast.packedGroup 6 0x3bec16e91071f2e43b40e0819f05023e6c46a4e4f8caa39ec8798bd28f270ca417386430cd60f1c1e983d7035e06cc37d86550ffa1fe43c987b5177a1964277906b0b4216642838efb05ba164c24880ab024601747278906a20b0b9c32191050cd62f0c73d8bbea20f41946728282a20b0b9c881c66b0dfd44061eb86551779393e2af860b09a6393a763c0291d8d43fe319864ea1fb176c30e90fb8b86193a173c2e7122d42f601c814c9fbf276c4eecfdf16e50b9e0e382e70dfa277485e90f9a1c62f0a87bc6fd064a10aa87ac6f31a9943ce1eb906b08761cd42f28ebea17b27743644941924a3da44a0492da17a24b470f8940838714f429d81c306dd27d632489f4a1db165c2d081ad0142164c06684ef09213bee2df85c70d8d39ee6b58fd893bb071c17381770e631bf448b46c18b2e168405981ad1cf6129a16ec6b50dde16fc79141cb85ba1cc477d90ed0396141436081c921c6216c0a8856311623ccc41446c18d8243ca3a3c60d13b9072e87a86430b2e06fc0cb8faf03761b048718bbd1eba108c1ed885b02a2167c47989110dd201a43a381caa1eb1b041eb90f38caa43c68718643177943be437842f10cd43b6360891682e305c45c350eb8c1a2eca874c6d1116524963688924a1cb1ba445b50d58ffa1e642538487118542fe612822d143942d667d8c030462282a0b8cb1502e22752859cc25044e334a7dfc26b04060ffa79bc2c30ca9340e6538cfb0cea340a5cbc265216a09b2398c1c70032190c16e86c11e6e1b247d08bc31f421b245de841d0376105c2108fa10d92141432a82bd059a1cc45bdc7491f5d1cc61ca8b97173e1cc485f835716f53cde0e380190c860b743608f3721aa42cc1eb8fa11f7d43563218859177d3bee16e86c890c70ad42bc48599ad61b1216ec59910c624542d085650cb2391c4c885e905ba3db40dd81bf1aca3bdc23085070d8e1acc6c0854d02d63a4216ec5651c8e26442f48659098205dc77a85a10b32141c16e81bb037e359477b846d08c211ac42c4e8d89523a3437a492d8dd224b242cc1bb033e033405985e9085a1afc36086c70d6636042a6816b00ae216432184a9169f1e5c3fd88c78dea1ba4479485990b2231c20c82b5169e23c2463c26b1b7e1e0446342dd8d820f5c16e864321790b761eb85a10aca166472389910bd23c8c77d86c70b8e0efc0bb8413083e1b0486a8b6d16b20b745ce50d58bd235ac36350bf873a23ba794c6e91e4e3ca285dccab1a1219d468050b3885606ec5df8f5d858e19527a3c5e30bca14926b5c5c10b8e193a431c6c11e8e15940bb86591c8e264483584c109de1afc21685e90e6a1b1c21d8d6b1abe00c41e3841f083a09b47ae86430df61ff43fc87990f6a3a5c251848710c63cc445e4f5da17e1fe43da8871217614a449ec93d0c22231a7a3c6c1039219540e380190c862efc79bc6ff0d83071c33582e71dd61bf40bb85970b6e13047d78f711cba1b245e186c3121221544768823120605440cc86c09e4f167c79342e78032222a0eccd810381006600c82e703b22452784c4c50b55392e0438f0883b304e442d815908a20df472581d89e03179c0fd44958ab61252173c91700322454173885a8af3028c06644958a0620047398e1f092a1ea42bc4ae5819204b22bac84f1c76212a173d0e511ce156c09c84510f82392474583730f7e35ec739815102ea0e0c3ca87bd0f36366c1e983ef0e9601740a888b1122220a419584d900c2241c2b3861b04d63d74101890b01d603446b784870aea073c86a82e705e6235413b8ae49dfb16f40fc4e8f8bd607e272fc5991b4b369c85946c58bc61b126b3cc7f18d20a6c5f247ef887614923d7c5990b251d2e19784228033006448a4731968e2cd45b8821311591b0621f874a8bef397c6d242ff85fe2d820e1c2030029006644581c310b6056422887bd0f7e1f046cd87950f6a39247808e8f1ace17dc2e7837d0da21fbc36087310c120062398c9031dea23aa2fbc4510f821ed46b386bf1b4e11443e087b50fde2442220c27118d110c61ff8422808f140c28a85110f5e04bc21880470bee04ec39884408387222c0e1885a9da73bf413647bb809a02320e4c3d72005070e48b81c911ce070c1978ed31dea11443df8e170f7a366c483873d11e622c48208e3b070e0f6c46a83d70845070e48b81c91da63cdc0e187bb11e53cde26884d91041070e1e984510f921cb43de8d9b120e16640a8882900c203440e14ed392223b74483433f87ae3afa0e4c88b067e239c0e4885a9c57059471541c989ee0cbc7698da71dea1afc2ad88f308a21efc70b81990dd23d1c0e44ed388a21f0472487b502a2156c79b8ed2a19f1b0c4764ed391e63b4c4884f3789ee0cbc1e98faf07de39640dd874906e6031405f80c902f6017479b843d08fa181c8718528867f239c8678da71c1210d419f885b21cb11443de8d9b21ca23ca19fc3d303420fbc19f50cfa19e216a249c4930f5a144286cc30719c5433e86783d321b1439e4688e3b11d9433e47390cf21b143961f59040a1b320a426c90d91da623ca867d0e310521b2486750e38d862442867cbc307de11443e08e4902a23a1c86786a7084643861c388b0a1bb1b0c47150db9c760f2c13890dc9d3713447bf8e3b8dd2436a0e4c15108a21ef43e08d9b1c923a6c0e483db019e) (ReplayFast.packedGroup 6 0x367c2c944b1853630ba254c633050112161eb8654839712140e590e285cf183445f41e58dfe10aa0e5c4850d7e072c17386430cd610042838599029624542d0865917a61304216872b0cbe0e6c1e981a1038202cc25487950faa12c46df87970d0618c46128d1305360f3c3b7875303ca084c1148c53143a047423687ba8c6318c42f285930dda193a258c6430d7e2f4c32c872b0cd601bc3238747096201bc88347478e5619547ae82cd0f2609b232fc14b0cb21afc5e9872b05ce190c32f874717661e5e30688b08e8f36fc0a586590e5605dc2d085990a0e19ac32a86310bca0f5c7ff864f0c6618bc2c981ad059e108420c88b10c1a1d1c1c1885a8e8f33f463882f319e11b0633587468cbf052c32c86bf17a61cac0a1859905ce190c33581c700de197c25886c08f271cac802846d1da51cae23587e88d83071c173866b0b32052c0a1865900de441c32fc65507ae3efa323c6bf17a61964335906b1c9e0ca4277843b0b7a16fc2ef865f1a0612c636d8bb2890b072c1738643090a441436086c90962165c5de83d30342070433581390caa35ac15e90a30e561b9c70f86468e570f0c1e283ef1ab1191e462886f107a158c0a88f32896304e417386430c8e1b24360866b0f2e1cac835865510ca189425887931a951cae32383730d921b04173864302721e5c756872a8f2f0dcc5e1842116e21e5c70f85570dd2217a3cbc8c5063220f2395c643027241ac19180c910ca3fac258812d1c3e1304462886f1272183479880650a5d191e36482e70c862ef4173866b0c861b2432386c10b2e04e432a8d6b0f2e06840e08f5d057a396439547978c862e2c3cb8e1f0dd243941c1885e8f2f23141c1886e8f27387c30688c48d830b9c32186c9177a0b9c33586430a0a1b2432385970caa35ac18e86c1034239640e082bd0e5704e46ac83c50dce387c48846c18272190c46387fd0f5a17ac488464782720f1c1e983d703661bec7c986550ffa355455a87ad083e33742f588d1053a0a2c6168f91192917ae2aa8e728ae70c5484e44b18c8615cc374892b1252134c76744a78bb643ec4bf448583960b9c3218599220a15940bb84851eda108420b85eb0c8e2ef41ca83730cb213042d0814b0b32141c77d8e8f0d8206840e080b3094e428c67281650e561b9c1e0859306b612442588d8e8e57190c37a87fd0ff21cac3da85290c1a2054068830f0211129e05983730982190c87686e70dea1ff43fc87990f6a129c29484870c16183444f87930af20c1484e4793a0d613bc45e46c19d1e3bec7fa82dd1b863a3c77d864321da07040cf828118d5191e03784848bd705dc21085990aca3db42d085070cd6195473d8bd30bca18c432786330c5e164c0d682cf00de36fa242c2e70c86191c5de86470a0e16640a585a102ee196426087930bd6121417386430cd63bec747879708321b040d083ef0382212c67282d10776164c24890750c4a3afa425ce8f1df643b40668f23001e16f42ee808b04163b2445846c19d1e130416e90f305b22d3c36047978c8e141c2cc814b0b42196426087930bd61214173864308460bf43cb81a1038202cc42582b507861b9c37a87fb0fb21a0c305860d21aa41d4460484b8cd60cd23cbc2fd1d1e3bec26082e70c860b748798ce505060b5c36087950f2e1f543fd86830dea183487246478a0e16640a585a10cb213043c985eb090a0b9c33586551cf6372c5e9842d0bca18c4327843b0c6618bc83a8593034206b416782fd0c86231c3fe87fb0f321f642518683090e1834461448585ce190c33583c707a60f5c0d786fb0caa1ff43cc848505ba2ef2242c643090917ae3c98659098216840a585990a0e0b9c321866b20223fbc0d081c1016617ac5e9842d1d1a1b9c2c980a1019a0c743188cdd061e20a2318c5e50c62193a2f5d0110b323fbc0d081c10f2605dc32c85a10286052c28382e70cd639ec77d864708320fbc6f38edb19ca17ac16883bb0b26124483a884a8bd717ac15c8f2307893b6e77d8f97019a43b40078f230b7a177476d46479df60b9c05984c10c86108c17e831d019a43b404f86e70dea1ff43fd87990fb2129c34184870c1623544858647120d3fbe80881770cb2050c0a585990a0e0b9c321866b038e3fbc5e98bbd1f7f19542f2831d19ca10ec211846b08da3efc00a4fef89820b9c321866b1cf63bec16e9045083243cc67288c70ffa1e643608feea213216c1be88e6a20f190c5c350f385ba3bec7cb90ed0382067c14089f593ea2352822c2dd1b863bec3358e7b0c86108c18e8f9721da09f4635c9f518d6232a808c79305ce190c33583d307ae19545de8643078e1bec3fe8799035e196426085a10b32141c16e84858b26121425388d5017620a2425cf251da51e4e0bb86590b42052c2cc850705ce190c335906b09de393c3c98625208a212c0d081c1023e396475fc8b12022239a425c2e70c86141c2cc814b0b4205dc835865909de19ac72787930c4a4114883906b0c4a3bec74782dd1d7e43b40e0819f050227d444f88d919f60e0c425504587a60f5c0d781b3083e07cc8798cdd1a962ad48228c2ca1e73bec16e85930922003c0558feb02451e4e173866b0296393c83586590b32141c32183290f26441c77d90f30342428c0e08f97023a43b413685dd1e45441e5e9843b0bbe3eec6a550f38652)))) (q (q (ReplayFast.packedGroup 6 0x64c0af85490a863ebc0a281a103821fc427e848d0b261bb407688bd097d03b6330868d0c0209aa055c04f0b2e15b42d989790dfa168405580ed0282051c0a281af03b205fc03a846508ea24b47398541086220e46728014907307cc45886430c1a20e44ce8a258c0a0832496c13907ae12145794431828e3b3a0ecc9790dfa02ac0768139028e16842cb856d028a06bc6c9819302be10c448b854312220764265cce51dfd076637381d888631b2409c83d7090a07cc49688b10c862444361843089170dec5c34431944a30b41168d0484bf08343c088b0835f03b40a3804f028a04e405589790dfa165c2b685b30b42071c312825f086205fc0d78ce509162c7409084fd011e370c225804d0a82314c26582c10b7a16fc0e08ff11ca1314e36088b10c8620e22a0cf5d0a8207042c5854c963b25e4076814701561bf4027814504be39ca41ccc2519f6085462945419ad61b5c24bc5bd21f5122e0a381391c3a01b474641af8c4a1b2432a892d0d82190c0d7443192f21bf405580ed028e051412f81390b2e15b40c9815f1d92189432a81f3125a1b044588643217e42d212fc4390c4a04e41eb841f090a06cc0f9892d0d8222c43218cf481db02ac02785970ada16cc4bc818f031642440af80ed1b2611b423a80811eca234c37e83d7083e104c242825f125a22c4321860d1639097e36484970c8624442a08b870c1a3e8c36d8d23114503b62b6818f02be062c05585970b6603b40dd811d107103b64bc86fd015618942428ebf122d02ae027859712f21bf424580ab01da01cc7648089027232543648655125a39cc12f86431f7606be48886c31a9503b6055804f0916051409c8c950b2e15b42d984c112f21bf42d081c7032603b46c981af0c3210c449681fb1ce6091c32189111e9a1f546bd85ea8dcf190c77286e71c3d06be0af8543028a3f4c6c08e1d1f1e0704672884b1dc903b62b6819302be05144bc86fd0b2e16cc2d081af0fe2360470e84fd038233942a485431dca0334425809f01da35d23f8c19302be3adc0ec41af835e10c618e8430835f15b40c9815f0a8605142cb85b3035e09b40fd8d5d1096360487681c0835f15b40c9815f0a9205144bc86fd0b2e16cc2d0832909fa360424681c118c60334265809f04d21fc425f40ab891604e464a89790dfa165c2b685b30b420f5c24281af015605fc044808300e613f4496848d0c863eec5d98d1f12ca164a246c48d1c39347e2c48f3099af3e3430e40ab891606bc4bc86fd083e0f5c0278145192a165c2b685b30b42064c0af80ab19ae31ac7e986190c2a07ec107826299af051427e8c6303f6098c13685ff0c39318e0af8543109638742468592815715b40c9815f0a8606cc0d78979083e0f5c0a285970b42048c70e80ab0b26212c0fd82631bf209b2245cc9512f21bf42cb856d0b66063c0c590911e1e3c742a4807f011213f424588d39b0238a2245c6fd0b2e16841eb841f090a125c762843903623b94066884b013e122c37785c50c3a234c3218fbb1639234e364864312223eec2a0cbb70a1e34ba24bc5970b423b142bc8ee5109607ec122c6c911a642e4633404f92f21bf42cb856d0b660e240b08e772002064c3648145048a0f4c0d083ef1cb207040908f5d10c60f0c2c686ed0a82013c03a89790dfa165c7648334809f0484646897709fa125c007804f0daa03347f884be8a830fbc1e983891cb2218c0d083c31cee05847ad825104be25fc24b85ef0daa1baa122d001028a050409c83891cee05842b681930b2e16cc4bc86fd1a3e09142a084190242363c026808f08ea3b2432a8af3925a22c432190ea8a8309142b689790b2e16cc37e90011a3e05841c481931cee15040e0819f122e205e458881715c301d470e48178c1a1b24312830921c6335a2a0c145028239dc0b0856d0326165c2d985a1035a04742a0907500ea11d476788b10c1a3b243e6c1c701d619542bc81f30c8631ec40b8b028a83047409c862512ee323427e800f009e01342a087cd09161b5414186611d1a1b04458830915c22bcc1768c629d1b209c126c90f115e3a3448242458ada25e42cb85b30dfa400468f8145028205841c481930b423d6c8408073048a36040e08edb1d9219540668579013e3be412686431f76323c66982df16053be62a08ef901423cc67c6884b0c393be62a082650142212c0fd4245883209146c74edb92f21bf42cb856d0b660e2473b90011a3e05840c980731d9f04e44968ec999ca387268fc145028204e41c48e7702c2064c1eb841f082612140d98d8f1a3e07cc4968ec908da11d432188b10c1a33d68598cfb152e128467a4ec9827224b43128ebf8d82190c5d94d1f82c2064c7ad824d125a190c7dd8d1f07d623ca746c06309aa184422f4e738846071c1ff4e4f8da2379e2aa8ef89ba7027c6e140698b3e066437480689a470fa46914dc38092039a6c7c37106d61b4c1a44d03810a3f32678c41d219532560a38f65071a062c0448031212d31ae236846b04da2d3e01e8f0692ff10e478a803b0375231e2df85c30c3d231601c81f8917f11d431248bd813e039a425c5bf0b821bba41ec13506911fa62cc85251b4e06ec7a38ef68f773e5c3d6c73517a51e66103820900ae18123cbc5651c8e382c4c8479388da1f3c21d476f882a2e823a3c0af0505197e2238dd28c8f) (q (ReplayFast.packedGroup 6 0x1ef43e48d9b0ed61dfc027815583320f7c1e486e9039a102416f83a6809f011c2ad85ad0f82392405580a5009e0f1c1e688cb019206ec09c8147109e0e04745404f8156011c2ad85ad0f921dfc052804f11ba05541b9838107c739dc427415587ca101a055c0a50156011c2ad85ad0f7e1e5470b88290342166426c815511aa0f540df8e230272117c42d41558c9202ec78d81548157029405588e70b32428c1bb83e302b21122055c401014a1504381896b008e156c2d687bf0f82385c72481a10b32428c7528ff911aa216c1e6864907023a2c5df86fb02723d1c35f80ab0fdd117e1c081511c99116e5b989db04522cda217c7790a562082052c0a5008d0d462698350814b1b2487184010b4e029205ac37707022132052c7031785013e2ad83770ac1001e05a89150ada001c0a38f650b2e16cc72385e90f2606340b0818b06e61afc21680470982013c052868d20fa06ec0cb81a1078e10bc47e88e911ea3a5c3fc8fb4885f167c276891b094e1bdc3f987f90f6a1b84293855f0f62121c49740a58ada051c7b285970b66391c2f487930a0e3d642b6818d02be165c2d080a4800f011c003804f11f10d4e4cd870a814b3c8c6c08eff014a3b12173cf65212e051c018818a80d7182c1734047809e02d448a89790e02011c05a89150ada165c2d984f3000e24447b29097028e41f485380370062065c0d0814f0376062c85083c706e61fd2023c0b5122a15b42cb85b309e6001c0b090a71221001e003804f11fd001e05a89150ada165c2d9804706fe0ddc0358373098215b40b788b111ce241c84081611052063c0c9813900ba421422f89170db213b4003890a80d702d44588f5b11cd011e05a89150ada165c2d98979009e132c3618353016a05bc035804681a710bc06940478aaa011c7c18e7d106d011e02388e680d724542cb80b50ada013c0354353816a24542b685970b6625e402784cb016a24544bc804f0e0220a4361850d016a24544bc86c90ada165c2d9869d0d4e13cc5c58b7107160c4c18b889f1232229c2178ba508721cd478a897f116e051416983b303790d46217860b08b5011e1f183770da215547db804681a71554288404782b21b442cf85550dc21f8c3f28d9b0eca35ec0e7835306a2034c02349279526280c0798af4924b0ae42bc445b8abe116a0c8c161071606421b6c6d106d9205e1938d028fff0f5480147c7888613ac675479f82c202241c58d828a67377423f44a59d06186c3e34157809e23ea0aac3cd1f4d02e62b481471eb243247fc40b5809e205c48a40078aaa140c26484870b3e10fc21787ff0f3a1e7c3ca8d7b0a6612947c0815502ae02e405a80068fd71cd43f5843a88b714443d58d7b1b2a1f9422d491987920f7c7198e7f080d241631e849091df0c2c084483986160ddc0ac8d7290431ed47734817849a216a256c4c909591ffe26a84871d991fc61ea81be8ddb1b0c41145778b2e428a1acc3590a99155e2b28e46821b1354086424d8aee23fc37685570702054412647eb8bca0b423e6c3cd2181155e0d087cd0702165c0df81390aae24423e6c54110511e86364871fa1c62e2a38bc31311a91bb60a888ff070215dc1ea83e50893112446a46e78f2a385c77446cd86fa237a346c5651aca1e5a30cc71f0e2d15de47f8381213e23ca246c8e9091a41022b9c287182115060bb8659099713e438044a78dd2249a246c3eb11d104ee3f58194800f001c399813a89171b441bb86e088930f3432484070fea1ddc2bb8e4488631ba486d424d861635ca122c787086507663338747033e164a0e5c7a10f5501ce0278072835f0a0c169417f8b7a1ffa055ce091b4e10d477d86c71e461acc7ac80ab033e3604076c1650cbd02ae7ac85670b32141c0de8593014238ac248407391f6215c4778381213d013e0e5891512f21bf42cb856d0b42071c027807306e60e3420e841719e202ac0d08faf0f66070409c8141028a06040c280a31d6a03b46c9907501d6421c3cc85090b123f02076c6c90c4a250436089110d862eda055c97900e633c41b9804f0dfa02ac09c89411222190c7b48e1f0da21ba448c40ab92f201cc67886c9083a0e3437e80ab02fe03b425390f081db15b483f8e29033e06740dd8015005600dc076417f8e6225e2076cfd3031902ae4bc807319e20dcc02786fd01562444366890681572494482855f1cfa243a039c04f0b2e15b42d9897901560f4c0d08faf038205140398419023e05fa039c0730b2e02ac7d7814507a606840e090cb12f21bf42b685b301da06bc0ec8ce5102e04e44138ae1049907660f98579019a003c4bb824520ea11d4458860d0f9906be05583d3219601cc07685971f5e051409c81a10382013c2b689790dfa064c2a1815f1d92168432a81f30af2091445886430dce122c47140ed8b2e3ebc0a283d3034207042b685b3023a1fc2039c0ab07a6432c2cb8faf028a04e40d081c1009e15b42d989790dfa06bc076805d0112020c03984fd1c3a1234672809f014619540ec843104b209143218911210a233c2b98820848b195412244318caa09940fd8d5d0b7a198448b86431f76334c6a482e1191d076610784490c0212fa0d7c419065205fe43187b281db15b40c9815f07a6432c2cb8faf028a16cc4bc86fd0b42071c0768c6b1fa6186430a820f04c6132c0fd40ed87a6) (ReplayFast.packedGroup 6 0x39da6fccebb1f8e103c70944b7833621b477781d6889712dc25d844b01cd37be0178dcc803f007c05e4d9597d2300410f8bc89b072c8c5928235165d076e0cd81da9af335e46c1829b053a2a726c1cd79151a0a9c7fb4d7985520aac14f8a8691ef35e447b8a5d055a3fda47bc2a311ed35e65f98a650542303a6bacd750456089c5c24d7596d608bc5b04b35966a2c3c2878b2a9ae718147954d23883a0e6268fc63b04f934160ae8d7e99eb13642d74b8382ba38bc5c1410b89be042a678c3e11c691f8626c87e11e893236748839298d7066c1f88fcb07a63ebc7308f6a98c70cf41ab801503da099a629c0e120e215fc2c184b9187f15240eb4ba5871239ba5c1c15d03b92bd61ae8af496ff06846f54b1d85763c0257ac23d040d2bce2e2820e95c32e345b0841f16fd29862cb8e5c943318cc6f4499d8fc241024cdcea3072512be26384ae92ef154c7c04941821e3232497c56f20fd1d1e31e8746925b0df474c49258aa63b52386cd5f0e19246e0b18fce9233180470348fd85aa372c16748f7854a298247ac1352179238e2f08d5a91c328d407f8af091bf142c2848346919f157485541cf82a2073a289c4a10a251b36366885091970e0442d48c9a12a1aaa45bc035124922d627185aa90a736042c948458dd216b46bc86f88f0b1ccc3c2482786260c5c44f482186260f3420647ff9a221bcc6a147fd8a8e016a3f3c3830fcd1fd632283150d051fbe0cc87ee8217018408545c98b921bac72b47ef81a23cf23f1ca19183e085c62845a98c1616a236ec6dd0a291f6e2a1815f1ca91f1e29d8f048a2704e4289478d90a21db61c188a48ed70a4c5a846f7966e084c5a4440388062e32370c0c70245185e101805a8b3f0aac5b6457593321aaa201cb7308062e62290c51f1c161482281c03903e513761bf83811091132e4ed8b37042e2d22252c123025a13ac07744938cee2e0a218c0391d1d006600c82e78b4e001a0ffc15907da07fa138c5e50bc6147212fc7031719055e6f481288033011c00c815680e706643748270803301cc2ad801904be04e40a3814505ce15bc04287c721c610c425242e785ce124c252c01904be12560a38910886320042f584c11af633ac3f285491cde0dcc1c486e10da2131447042e78032097c0a390e284bf01cc00c825f07a606ec846807304be0b9c2ad81c91dea10c4249c55b1afa241a218c90311a2192426885ab09961efa173c07304be3bd4871425f80e607242ad801904be3c641b98389071a02e41738431092a124c19784f71a06031430b44959196227c46480690fca3a72218c8ed11a21bdc47142e79e320e240e486c321ba23b446883e9033210c212fc07300321294173825e8927435c26b891685cf07242ad849321ae0b9a249c1c90ab60b9c2818d7d0c92124c47542e79afa233a12fc25f0392156c24a425f9eca41ec8658c9505ce425c39a85e902fe0e2420d800900f2188c12f44a58392156c35f86c320f6125647688d11d36240a0e3c08309b901ce2ad8019008e01cc0e386c919ce23e46be88f50ade021424a8139028a20043e384c511ed12563ff84a5119a1c1c32a90c2838f06847fc40738ab60064023859f00e623a467388f91afa0664374806911ea12543df81390b56129426b88fc80e741ec2b486bf0172420c47a82e702c213441b988df0da202aa00cc04702ae216c039876b07a6156c3b68019038e04e485583730706079419488b0838f15d43c64019838e00622bac3d30376046c0e486550aea190c21081708f1b0f4c77a81e51d460fbc37f84268edb071c33580188ed7011c47f45758ffe195475844dd865a04b21d3c58f038109c61f58271079619141d3876d0df1123631f905b05320a9462d4073838e01cc246801909ae190c83c84dd10aa1234039855b038e006426b85ab0f7e385c26e85750cd61dac1b986ff20c51dae24680730ab6071c00c84d70b561efc70b84dd0aea0f5c06485990382065c0e4814b06461f0c3ec87c10f6a1ef46cd86430ed6213c42686d102b20fa43868e5b03a2214c067807102451dae33581e5070e212430683090d0513762ad84d70b561f0472487bf1c2e1ef46cd864320f219ac0a884dd0f1a04e4855817506e60e0c02e876b0fb51e360e490e689bb05442ad84d70b561f0472487bf1c2e1e543de8d9b0c8619ac26e837307061e3409c817500ba1f6c1918329113e38ec45147db83ca0f1c0d986f9108a048a3c6c3730b3207247f286550d7e1b6c0b885251fe62eca26ec5990ab6135c2d587bf1c2e1e543e08643215604e40e484dd1fca1afc6d388eb1c76233a246c04710a201cc02384510f7a366c246477980aa37ba249ce3b1e52124c3fe476b86460ca444f8e3b11691c2e3a586ff08491bde37486d107961e321a8c6c306a11b6600d81e88ac3020c18f819304da098c0af8f548a8300d405182b920a209fa295c6c31c65013e02784068a4f0c2c08545118792384226ec4dd0fb5132e3ca8e171fc9129e0758ace88bf0f1c0dd4449987e1032217c0a109210f8e2ad85ac85bf0c34185882682ab13d432c40ed9eb203b46b740ab8ab63df2052c52b1dcd013e21787f4808f011c2ad85ad0f7a1f246cd876b0efe0554023855b0b5a1f243bf804f0156029440e83e505be0dcc1bb838107c6237216fc30b0815013e023855b0b5a))) (q (q (ReplayFast.packedGroup 6 0x17642198f2d0f6d072e02980e8831b3b8c046802b03790526731854c81c70ca404181228103104404080e3028e04e40c684cf029106360718f0d10510206040890a8293200448840e38102072c0a480e3031a241c48a89110ab211020c6cebb02ba362c2b784ad1c26103c0dd414991fe05740c6838b09be1e2c3cf81491221137e040815d1b16066c48185990ad23fe43cd438b882206341c544ad9d2624bc2cd438b8a1a241c0ae878b1c4223cc8718510831b10440cd8559031a06f42cc8441071506362088081016606341c589ed12150e2e2cc8910831b1044040815d1b163aec1ed819b037e0f1c25680f10b3601240c5818d06e615a41c544ad81661044040819b1052242c7fc845f93da2442208c1cb12290e2e713891081c716640a385691bf1020604088ff071615bc0ae8d8b01c2038c74b8ebb105238747098df9082e01bc20a85991162438c36490d8810310041c5856f02ba362c0718e971d76066c70e8e13031a020400a909306aa1e2a1c5c15d1b16038c74b8e1d120e072c48a815d1b16038441484df0ab2033c75d83db1ffa1f243bf838b11fe104418388b1192a117a208cebb07b605746c580cf03962454070882909be3ff43e4877f071623fc6b4855901c6066c2088e2308bf2444220d0e31af9104647983d70826104413d844111a90e2e1858d83081202cc22f41cb9bba165c4bb856d09da13cc0ae90a7122213e46c580cf121620a4483843f090e0e2c0e584ac92ef38c4764438b9bba165c2b6815d1b163aec0cd8977027237e4709818d037a045c0158941013e0e2c06687f107f13b463618ed09cd7157c3618e6a9d9f00bc0c54ecd80c21ca42934ec98e0225e2728c19b07a60fc47284ebf9dfe064a75ac0b9212d3ace25a86649d471d247ed44678a9a119c0c947e39d462f3411287e29d47078411887e29d3b28a46a784571a713a6e5a58b63051e2c8a74cc5db0c9d3a5e0af8ef09d2b3a542d64e8d9b3e18cc6fb82809d1714241a44e8382ba362a740c15d03ad207e187881e8fe306843f84e7f948e03cc4e3442f885e164a739ce73164539f614c8bd68ca716f43294e7396960a4452346d98bae1b62730c6c311091f6e0ad87da981f13843058cc897b72f6c7cf8f9d18b92f6e5f58c0f051a2f6a72bd0f51aa139561298dac96a72d4c3cc4e518b2e21b40df8131806604c2123c247206538be37e8f669c0b156474d4e0186ee0f842034ddd8ada36326e1c1691ac501d60af80751afd341668c8c11052631fa290c7cf0a4133ae2ff8dc68b7315b42dc4c538bb62e86142865096fb0d5c10449638b7e198228dc53d06c6146a4b0c96312c215321d2cabf171e0e741d28b5096a70d8c7024abf873a0e845a9451b8a36083402b854c932710745b942458eae143c12249439c5e0ff2174c2e916de3acc56642e992860ba417c8b3892872b041728abe9247003c005808e8e7703dc5234709801e002c04540b78a1e175439d81eb016e1c2239dc50f0e761d52238c4710c4923b62eb802503d11c6e00e871b00cd225e5cc8ba108222dca40bc6fd1ee11e6e0de818d0092166a3c9c15d032641a408b81a38346075a36ec4ef18a5158683d8f650bd2051c2cc856903161e4c32c414982c2051c2b485990336384c75d81d706aa06f40c681490092370a299c1471de912965d08e0116f90b4e207839283a3085c1148c40829f19d433d8d52807f02142b78323017207441c6803f1ad20f4406488170246053c252800900aa057c4a184af20a611fa0a7c00b132500fe0648085064604b427a8123102e07441c68389029e15bc2998e93125e3a040c6815b115a00fc72a800b094900fe01f82070f0100fe23584af007e3d3c169453383a20e340c08323010a048c1eb814512861e4447e44af892e37fa0e8c0851afe056c0af81d1018e15bc6ee41d1810a062c09c8d7f02c21524682814f017215bc2b081ef03da3e3c6758fd309ea181c7d081d1000e225a0e8c55512461b720a7c0c90a66021419180b90a0a062c7258d7f029e341409684eb0ab60c8c09684c10246033c0c581390b4e394425783d708460f6c2d587bd1b3607440cc880111d912be2ad80cf0b561ef43cd84ae8a6702142b7853302b6057c0638ddd8646048c0e483d7028a264c75a4533810a15bc0c6814501720214191856f0a66250c829847f088e03241eb8eb50246264e05488fc928702142b7818d0646032419f90650282048c72a80a91bb914ce29985e10bb60cfa299ce6f07120dcc042856f031a02e41918f8f03f214cc222847f08f6181c2ff84c113263e344a18e56932715f406483d71325395e8748d608a670214191856f031a02e47c780c907ae050440b812311fa187c05485328e371c6c3db4d618ab6358272acdbf03f2178423f44af911212bc4414e5187a2079271ec487098a190c71e85ae9c9b136405d8d8399ea3ec40844d759aea360a723c00f0e1924f66e582d503e51b06360893c9c8b391466c867319a1391633b86751a7d05262b4814921491ade35b83449c6b2c9c1438b509c573e9401c8dcb03f20b542df8d7981520a0a47bcd7911ed387e1fc8d629b87043c04f808b002a370c0d190929c2318ec14048538316064c0a285430a8a057c4294993838206ec2c58587033e38740af8f8c91bf237c4c94e0b828a03140dd4e098712) (ReplayFast.packedGroup 6 0x177428e4ba582c22e92749d09b0df13a2e1ee83e111b917de2b285f69ce7014c7eb4e6f807237323b9c5e70ee5397e2858e8a9b8f0e6c3c847698b86371a313c4750c4d1d763b4875c9c6b09944a9889e9c4b12d480d4e138d123ffa0f5c5d703d537e611f90388a87150c29a81929bdf095c6e64ddf8afa14d408f85b28d970d7481b45098a12141c2ee86ca91a31b0c4684ddb8a8614d408d81929ba7010c07c80669b9f125c3168660996b06cc00a81b1026d2a761448a9c98bb32d462e8a73052e2a1a62ec2ad0532317265aca8d18ca0a5465a448d891a416c1458c72994f12346534dc99b920a74152828b17c137266e48a65050e29f26e4c28d053e296a6ccc73508621472309d00d08b2184a4b1c5bd12c51ebe28387ae955731646a88225145520ce26d84d710652a8e5558aa31a5a127c69b4aab9556350c24e8ab69557126c2508aaa9b2b004400980e683c7006c0f143bb87764182369c6d31bbd2a165428d9517d20a2c5ec4d95853a0a4462d4245848a39ca069c6c301a5072e04f8113096a072a28dc6951f8902de2a5851a804b009405b47a3861e1e8a1c5c0290715360e15d8dce8bab043c6e940278baa009a125c24b208535b63598ec0974700bc5d14c438582415a482c2cd1fb902be0578904987b371c2e18de883b318e40ec4c3b8aba434a3d1c0d50f4530de34f908a8f1b13743c6468d8b2a1a3260fc4d91b052f36003888a979305747fd80dc887b166421e4b119a9a30bc1188a2693f70a7c1528a4093e327c44fd8bef043e307a4fdc219042633224f8cc51187608ac5e649ef93f627bc6b68235046627c24f7c9fb13de30dc11b8c4293f72c444fd821d043e28224fdcb1113f608946524b118436088c1108a0092a7254c5888d950436088c5f849539792254c113822f18792f265e48bc7046a2f3a588c21304322c426cbca0f042e302241dc4c5107535f600580a90905174e2e9900c976b2ed46be86710cea2eca6becb6d0cda2daa6b9c5c11d5132565bf81ba98c323dc44f4c55871a3c2a1bac55d06ea38947f345b98dfa13e42dc4b8f98f2318414d8bdc96ef0a2c52c499193223e5c5e94abf8aa235f254ccb8f157e2dda52fcf6117711b1e2ad8ed08b7709646f745898b761b1a2c2c5890b0a1532499ca5f14ea0a4c54c465d8cba24ca326c64d21bd2e8e12a8e8e902f165c40b4b7981ea26a25adc53d1c352d5e2cb85b6950b2a1452f828714e92d561eb90f6966b3dd413f85c7068d2cae1138c40962b083c6cb437586ea33c2588c21519492c3e7a485aa949b13e432c4a3f87123c824f6c56d0dfa386a2cdc0750b350db62aa86c306d927167c48f9492ef37246b94967968208bc58f4095810a39bc03a818b02b602524a9cc43045630da28ac5530a29254658f822b168125361148b1e925b142c283858b1ed523b601d84388e9b251409541ff83fe1d347a2479f830e06042a6479b89d23c7a3c5c5c50c4512de0cd886d096e00cc0df47898a9a0d94512472f850a1cba3c2c6a70e0d1dae01a8737850a07ca399c2851d5e04fa013c0271bb517ce142852c840301142f9822504011cbe2f08f388e1300bc0f946d98096060c045413f827e2924522829714a51b1e5908b31052e2c9a304c50f174d172e01b843b1b4e10f22ddc5bb05521daa2ddcb59051e2e522acc25b030a0e62288c02f18a9143641e8d9903790ec61d88b21054e2d421d8c29505222c9a0f4cbbd1e222eca09fc13f16b20a545ca413f855a0a645a8413d978604be5dc86db171902ee142812f027a02ec12285e703d2356c01e802f027e0a2c5888b55138a03fc1d88b5b0a1e397c41143b18bce09ca09fc13d0176091409785e7050a04fc52b82739df6195a09fc13d017609140f4802f135200f45268285025e179c6ad8a3f0a1e09cc4118315020a293c09f890e84e71afc2f38d5b1cbd09161228a45050e2902122c29d05162c820f4c2851e0204ba09fc69d14b102ee09e812f1696291c1488b23050a179c32b85c70d8e291c1488b23050a3c045b88a4705222c8c14285e71ab6397c589803d16ce143c05d8822827b04bc142813d12a607a41228273037206c409f8dbb0cad09ce74d82891c6904fe0dc813e848b2554143894c827f06cc12285e5027e2cac1438b66848b2c4c1438b0e827f178c2ed85cb050a009c1398b7116462dac09f89c704621b6422b8244827f143c013802b019a003c1d888ed0422248c384844f02de376c3c2813e8763143c01387550eae1ccc3c3813f1bb605bc1a4c44f011909ce142865503663d1c2f285e3050e2cd44118273138200ac1a44273820a09ca1a4c28503663d1c2f285e3050e2cd44118655019a027c55e80fd04e72cb434e8b3683d304f44a98285025e25445a58b2105362d440d981b903622c440128dbb0cae172c2ed85e30bca2d5c5ad8b550456143c0f487550eae1ccc3c3813f1bb605bc22784571dbe271209ec1c5025f0a14256844109be19244b3896516b20a241438b95166206cc0dc8035162a3b940668f950026027c5de8e5f06922b2c7838b79174604bc35885d50a1e009c411813d01f21cbc39b89d50e861e2481f833b1bb62ecc13986090b750d261d886bd0691137e3248b6c895b12b41528299169512b65ac828b16d911065238a53051a2912208cd911d41103e0a9892c8717)) (q (ReplayFast.packedGroup 6 0x2a6a0d7c625035e0ebc1178231055228121d7cb25047227020d7d0b5047208bc4f34159955a30941538d128277189444f88d913a62e141168b2e816f05542ca8e5d02da05dc2b28449016e002c3e78d65024604ec0ac81af0caa23dc46a41af85b2117416741598b2a10740ac83d117b63bec0d741598c4a195461e8a5d113e23645f88a011412089c4f2413b8b2a159405b87cf1aca048c006844902aa39740b6862502b2196427781770f0210fc20e84130922195471a8a5d20de0ebc09d449182ee104c20e83d11b4604ee1b5813a887f24cc21f82d908bb09c487f443f8caa318205bc0b702aa165472e816d02b21964277813b8b2a2f6c09d4353815e0eea09dc625191a10fa05bc1550f2e11242ca8e5d0cb213bc28385a1016e2f6c77d817f1e460cfc46a813b06a612440d085c884cb378447b40b7889219642df85e3016e047413240b78892178c2de81550f2e165472e816d0c4a196427785650a0e168419f88d508ba0fbc1e980b71161112632c84ef0b2a0554224856504e2155c28385a1067e235422e83d31c8e30e222ec5bf0a0e212c1a9813b817e067c09d8a5c86a7124414087af035a2972132c33f11aa23dc52e83d304f905b60aa85951cba0ca40378c0b02da0994136826b0e6a264410183d70e1909960b681550b2a397422e8659023a2f6c194806f0a0e168472c833f0c82235452e8d1f027505b60aa85650b2a01bc1948e5d18160d4c3cb865909de05dc28385a102da047408b845d04ca14842af8f9903b6104c436455f92ee181436b45218b8a2e5a22ec659023a05542ca873513220f5c32081c082db05542b2859500de0ca472e8c0b06a61e5c0ac865909de141c2d0826d04d61cd43d6899117a61acc4bb814301920f5c02b886d02d905662ca8e5d0aca05546058159065201bc8408c5501063bbc0af8af282b315940bb86590b2a39740aa879318162f6c2778bc908ba0dcc21083890a42245c321815888bb05542b285951792196472e8c0b17b613bc21fc90b1f76241c48b88b10c86157c67d8c25044e08b422e43539f123bca05bc4230f0202dc4bb83651865056661f88c1118643a445988790abe182c21f859d02b20d4a61fc60d19a628741148c2495e709ac57987ac987306545e34c0b8b2a159479285df0891300e057859297933e246cc8e8f1b491e4e5e484170f252f6e2b28e7b04e21122499cf9b059e227a48dc0351b990a663ad84ba82cf2a7c68c829918fd0576019802d024901ee0708d8b02ba03845ed84f102ce362c2a48ef10b1e15fc48d807b07321e3406281bd005a24ca03dc32d00f604aa499c12b0d262e323e8c55d1d290a463e88c7312660a446014bdb81c213c4197812b025200ac0b3491b81c213c425d87b90b1e30fa0b3c0e1002a246c0b38fd08b07160c1e245218ad206142904bd9915a13444534b8f971e2f6c1478bd897b72f6c6054c338d661b5a3c5c3450b821e2a5f9c38d1e1d02e606280850ade3adc05c90ac97df251481b812297d315fc2c180b0965708545954be197c230245fc823313d52f865f08a0f044e280a5f0c22d1e5d2f6e5c7828917dd2f6663c828719612f2e5e58bd9051e0a6c5a54bd996460a245904bcb964e2d441438b628ae7359c5e5857319712f2e7c3828917f12f1e5ed8bc717960a241518be097972fcc14b8bd6978f2f6c7cf82a921392f16037842a953b028c1404a8b95162fec637828719412a2e5458c5b05362f62545c28f05122fa253ecbc5178e0a245e549b3936630d41438c3893670a6c1478c32935726ac10f821d136526ae4d5823714dd29b64d68a6d044a2a2a53bcc5d14ee29f41458a9c94fb29dc63e82a114f929de15182a5051a29da37bc6f716e539f65f28e7d17f13bc627884b897c72f8c7784f078c922e1a778cef117d10dc66c78371026a3c4a77fc1f30a063292653c6491b62329c5b64dc98d5213dc84a4db18c922d62653c287166127ee6f0859f8b3e27ec598829d14a5167e591859f148d29766e48a5c815b09ec83780ad03ad271613e827b0b7e36c2246cf01091a329a28ec9c50a3939f6143828d185d3196143829d150529ce77f8bf894bb319452e82ab1cf9297652e829314e52f8e82f8f0694d329a41458be29e0f2f641468c029e0b3e343114e119c22164a77fcc6905222a4a77cccdf05562a4a454c4cf11513bd65358bf905162f92778d05d18b53bbe037826c9dd30bf408280f911c13b9e17e8e41053e0a7455b4ee5977e107c5b64ee3814609fc2df8f389db7178430f4de583420f0a6bfc5ff207235fa0e6c3eb0399259e6f28967167537966f28b85042a2cba6f2c21904462c9243ac06110e935fe0b08d7f0c492dd615a8748969b138c3414a9982ee25e40a64745877a37941e143a595320e945ba839f169907360688199039a1d142d7431d863a22c23b7c4210edd329603c818a97e33294116823317e13296652822918013b5638085b69da30374752c19b1d4931966e48bf318ca0a4454646478cde19dc5b644ad877e191a220c4ad08811f46499829905562f62224cbd30fa2155a0bdc44902f53b0676080fd020a26e2760c9c701f62b02754cb6913a203fc52743e587ca225274dc5d10462079a1afc35f0a990b2e2f382cb1ab521ee1f383eb10f52dd61d28b749d2f135c7bf8fb48f5b431c3d645df8bbe) (ReplayFast.packedGroup 6 0x321a157c09d0d4e1a9434986fd055e309c1168cfd1bba0e62157d06b013a010c35386a50d3e16842cb8d8d024a196429a80c5017e10e40ca82bf055e2bf215fc5a10b2e02fc0ca82bf058a235215fc2f5057d0abe17a8c88813b010c353869f0dfa0274198889f0b4204946ef8597017e06546c981250cb20314460845908ae2cb421c8c85052634aa04ec0430dfa0cc41188239013a1a9c35286930dfa0abc3f68c0512f6308c202845905f60ecc60a42fb86ba41245c18396855f08c411c80430d4e1a94157872715b22ffc17a82fb17ba304c1ae8bda880b16842b58fbd0a921722157c2310472089404e80430d4e116415786fd0b4212ac5688ad50ad615b41cb835d07662b5a157c6a705fa0f1c17a906b11aa049405982af0ec21ddc20283db076741cc1f2409d80861a9c352869f0dfa0ecc04e8da108fa22ec15984e515fa0bd417c8c891b6e3142272cda109ca2c0c24d8af889cb368417a82f905f60afc6db8f6f0756312a15fcc8f0936321a159c611126102761d980430dfa233435386a50d3e02741598ddf0cb222ec15f82c505ea0bec2728c891a3a0eac6f042c595b62c0c14982c515d5139617a84e5191e126c8358f15190d13966ef82c4857f08c415f8ad9058a0bd45ee44ab92962b4456a879906ca0d8c70143b380861bf4466869f0d2624b2162c5a11bc23cfc1da83b30b2e164a15fc45920d624c2159c09d0d4e049204ec0430dfa0cc2021c2bf05660b1419382850d4e1a9434f86930956204c272809d14fe010c6118d3d0db22aa2021c0430b9a299c55785f1803608c422c89810f25173604e85cd093e35222e6c6d9093e30aa272cb05160228ec56f809b02021b62255c6a70d4a1a7c34985a709560bd435386a50d3e13942e685f1145e28dc11888148be3005c04d80bd0e421d4c2f8849f160517c63c9849f15b9173651a8ad915fa026c36c44e58d4a1a7c33584e5020228bc51b8a39046217342f8861289cb1a9c56444ab8cd6204451889370956139452d8a7b046211643ae44e5802e210c39287a509ca116424f8c8e926f2f74644893714f128c65768ae9093e28c253fc0fb01e62aa2409cc9314fe127c6454811902229e407d8a30902303cc0808ae88ebb204470688128ca318cc15b8dab0ca10e163ae838498730aec50c4c358b7a30d2232c36308c920fe41d883e986b170c32b4b978192195249bc0990db1130e49b893b098624fa4a1c1c50259120e2418943172e0fe2263c4d7098d303601781f88347058c0d14c0b801e3d4a5fdc0a31cc92bde1d88a48944b0aac54f4189809a060c1c4818914491ace35990c68ffb0a1413f468f8d1e2bda2a5c54b0ff9174e2e9804513012b165628b628a03113c2804af78bf220c23e5c04b0f952b9e0fa81f30b7e3dca333cfdb0ccd2b8e73a8fda8ccf3394333483389c220ca17bc5ed007a07e419081fa85e32bdc1788ae305d62b9a178c2f705e230d257bcaf718920bb463b49e3981a278c11c8bfa97e3140c0dd4bdb840e08240078db482fb18e40be4bc98bf2381a048c00f001602425cbc2771cc505262d2814895eb398c6c54ac595ea2b12033c01700cd2de608189d0964b06740a64af581f22732047c04d005604740474af3889e13f2556cb27053e2e5221dc44f0875039e07880e68f8b18e423ac2b51e9511ce23a84728f1306147f546d980361c8c3c944738d1e1f12232c3650a99023e36c808f08ca11cc3c4483589b220d2502c2111b95186642186191ba526fe1288dbe8a23179c161851093270a1478047c58bf209643e2483589ae20d21d3c57f074d26460c281ba926b048428048918bca3bda43ac21119d5210e04c903090830d3c7614831896a3622404c5bf1189033614280cc8c7718ec6bc44c7898e134c49a40639012210c03188409013017c43a40d79012034406b88309013202406a889092ef13dc05c8d02926718cc3a38df705051f6e3ed88988ec71d1c3b1492d8c922eea46cc6491729230e14e8b268c0b2e543028b26917304b434e88f6916b08745ea48b38e1207cc01c818a8a47371429181f2913b37842b9482fa03e1092407c3d107de108a3f3c7e7101e019441747e780c2017c45c47e388422e623edc89d06a2225232fc285050e0a2c5938f3b14911876283865f1cf21532231c4630c391c463bf8e0086ef0ddc388848a8f5b35a4635441b8836264a28dc1190a351e5e2be892c8f27006c74d473580a62bd2233c56f08cd15162a287da84e7178c139472780ba1f8a38bc4c31cd51b8e7af8e7f01f22de2370c0f5137d177e2ef8cd68daf14b44c84487890e1b5a1b7c31f0dc1080e0b5820306dd1b5e2618ed681b7131436b8fc280f7036c03d46d79e0616ba291c52d0a4519060d1807a8c0b0aac52443018e2e0c0440c419382be01b40c945c98c0a37b22cecb3916d608944e3455f85a2246c16a41a5861a190c74940e5834a039400a41078e4e041a2abcbbf058e2962298c67b1751148601782ce89df431427f4491825a1a7416c445d973210645b144499e8222d221fd03903150ebe0429058835f277c4cc857282db3a1c29887e682ab1b441be86e28277331c22b8a02816f05542b2859502da2f240aa85951cba05b4312865902ee02dc2108121023e107c1918655027605640d788b082b305641d78c0d055a298a1d7c2a90556))))) (q (q (q (ReplayFast.packedGroup 6 0x1b447b48d610c22240a2a7ccbd082e338a297c06f06e60e5429988b10d9214ac415830721c62dc2295c82921c61b4426c80aa8a53138c2ad90dd0c1a16ac70785288a4f087c4e1450f86ee08ac11489d289cb2ea459f821f16d113762ae81510e26114220dc7ef10bd055620d8154898f19b466643279c56048a0fec9db16e603fc52c415382a607f4193416d922e05b4458407b89e2131c2a4816300f5131e07087d70c81130e59a8744897b251c82386a882ab1f8c5b1415382a605520c4c38d0311023e124808e864f0df419340b5816a1b32256c4c7098512ae0788832891b05ac30b440f808638a2204cd7f208d10164d58a6c87eb26cc53e43e5950229a21ecc5950bed0ed61878b4c8757159c20743798c922e72196c285048a12a42cf4315850a0c4c6fa8ee71df23902189ca7318ca3bd2180c285169637d44fd42fb9b160bec0ed42ff8a1e2d9a16ec37905fd0b1611a821b16810ace3248bbe85230e4c3668290853b0e4c05a8290821b2a4c0868cde849b04b481f8a5c831b1b844db410d8942331a06bc21913ed023658b860917850226030810c8087010c0bb86c921f1012e85c8bc28087010c02588fe8087012c380804711160204025804300ba023404484f91b1a19642a783d90192043c2cb819b037a04e448888cb0d86216c6f387a70bd5022602182bf0b2e3bac044408d811a035c087c0191115035e04683d50096035c276810f0cb221bc126889881af0f540d085970086035c7758edf0cb21a9c34e829d11a9035e04683d5008601741e3810f10de226441180d711b5043e42d882905662352046c3d50342165c02580431dd638840448393016a13e40468a4d013a0f6c08a810f031a06f446d88d711a204e472740d78626035a14ec5a10a0e1b5c1808a5c831b0f540d081bd005a06341d58ca3152a0a9414e8cf305962ff20c6c48d150902260cd818d181600240248af480d70344560404b8e620f5c37e804b016e438c36488d50c8a4402025c06b07ae0f4c37e841d083e010c02583d70dfa107c87186c911aa19142428cdd062a20a2035c3d70dfa1074021805d078e3774260856121c61b2446a80890c8a41ac04186fb058a22fc0358bb68113377426083d70dfa107c021805d078e438c36488d50c8a1bec16e80890e1212146338c2d19ba2fec14e8ab485bb1fec3ec82c5104624e430587f4858b1fe4492890680971954025408d83b6045c0bd404b8b2e168428385650cb21b5c025846d11aa1e3c5e981b31df60b742568a5c80971f3c2838093011a3b4c02585de80870b14196804308260ed483580b70b4e0fd48848dc307c90fd62d38ebb07cb001c3ed43b587ae107c0218485122e190c414857111a90ece003880686ff398c6b14377938e2dac1188b2286bf2d9452580ff139d0cb61628043083a245c3d080b707ae0f1c414832d15c10cc6270860b00c214bc72d432d862a2352193c6d11d4d0c061da8c0285f705a41fc42f9850a0f62169c36106bd0b16380804380861bf447f41cf819e073a032c9c716ce115c5b54043857e020415f8eeb00861bf446582fb098213e434e86a306020f54710839310b61e8436b82f905a609b441b8819102a0194162430191960f1c180885b10520b4c37180cf064e370c1ed84070ef63b34483432787263a2c1fc8b808603438c364882906162dc217dc8cb0b2e19642d9809d02f6438c364853d05f60f5471083a9075a0e4c0538ca90602364409680c519690bee36490e307b20bec572882885f72ebc5b8810513b10be636b826d104e2d82169c1b30d190afe023888a85670e0441087771c2e1b0c3e640eb81fa040c4d34063820228ca021c06300861a9c34f86fd0b4237742cb82b3033616cc29a886101d60cb4088832701b206f446681950732140c3b6829081d7377432c88611dd603ac1908659119a339c364864917790ace03186fd0b4e0abe003887e81d71f9c1cc878d19ce1b2450640638d4e1bf40318ddd1dd61964432817b07b60bf41e384090eee385c0758381055e0c841ec83f521c61b241698b8a855f0e643d040eb87b621bc361852b06ee217c1fa885c80c71a9c6ee8043019e1a9417e83c700c60cb40758e191052011c423889507020184206877b0e52135429340638d4e377402186a50dfa018c835801905f6211c44a837f055e01946918a0880c7169c0758e19000e21e44058063056505ee2cb8d630a7a16ca021c6fd008623fa04ec5971c2a16ca021c043065a1a9c6ee8597013a3bac2d9853d1b160afc023884700c2225204ec5970d4e3774021832d0d2602742d9853d1b160afc4eb89b905f2270c12189cb070218da06bc563070205440bd40438d4e1bf402180d71bba0e6426e89ca857f011c40542b386fe0cc41ea839907f62824503861107c9027604e84bc81af1bf445286a70dfa1a4c34f86a500860afc77585970b6614e429e84bd1b16035c15989bc858b0e643c689e114160aac4d742bf864e16842cb8d8d024a14d405f8195058a0afc44f83978c92275217dc01910f10b1650f89bd05ea27e215fcd8d20d614f46c582af8032184444a409d897614e42bf85b280871a9c37e8043013a0cc41648124813b010c37e8331013a010c35386a50d3e1684157889f024a19646ef859720d6031405f88c108720654149845517510a4e6978c190526) (q (ReplayFast.packedGroup 6 0x39a409686a313de22c2072c3d701c90296765891080fb3c346c8870d1f2603241938feb1c5601f457a409181220c9a02ec55d215211440a881750f7a01746cd81cf0245024604880a5050618cc2df8c0d05b103960c3803f0096072419180c90b2e07042c78591039a04cc83580b701ca053401c802d067e0c9c87e826c839b165c2b68e5310a5061e025803f06460792072c04b064600fc2bb81e481a7034c41a882481a71364072404b81a6012c1f9888a81a70b9c06940e58956135449d40d380960fcc1a380e500960f5c01f83f3030e0f6c1f780d31cee0c92069c33101a6226476e889481a7156c2d687bf1af613640e6892901a624aa198c8230d860eaa072c04b07e60d1c02583f307ae061c1f783db01ca0c96192888b0ab616b43de8d9b1e86106a192c80310161d3c0cc882c81cb012c01f81611c1215bc0c781390d8e2442025c03f064a2d541eb859719ca0394248886d033606fc065833111ca012c48e835112410cc601f832516aa165c07288e520ea20ac3d1891e81cb0c9424880e507ae165c0cd81bf027221b40658ce5007e2d54368837d1ed20f440258823121e04e47b483311205012e32c8143009613f21e8c597007e2d5483a83d1105103961eb83250b2e12440cd81bf10da032c672803f16aa138c2878e3110ce21c429483511cc62bd4072814310dd143e27183d70b2e21b401f8b5520ea143c294c8710f4621aa287c59b1d05138e7188804892314841924007800e22621d5cabf106d0636493818d01f203fc51e4383988e27dc1168bd4864b0e0c2cc849107ae0c940cd81bf122a216c473837d027230ec4144325922a0c941d5855b07ae138c0c3c03f030d0eae248885c864b0e0c2cc850f07560df41eb803f171a1bfc192842307b6233c09c81bf032e1d3a287c49110b50eae2cc88070ab63b642d687c107562202271c3db0b5a1ef46cd882b1e8622321c1c491007e1b24884871e86f70e0c1bd884c89bb02041a3449189220f5c01f84e3064a1bfc26e842489c70f5c01f84230922137604083fe892335a41a3882911160f8c3de8d9b1e8a239a224c76305050ece10a89ea83ff30a4680822d1441061e417842282db119c312409384462ce2025cfe115e900fe037816d00de0dcc025803f03fe298404981c90272061a0ffc325071a072406483d7076500fe04990e100de024c025803f072a27b443988ad101a07fc45143e789ee1c3a049c09303920dcc1f383891116001c09c83e9919e216a1f3c093009608441ca832507ae03240e48211076700fc2b140938126012c19283e70766001c44386fd02ee0fa21f3c3e711150fa63648e6121b10f9e41481ff87c61ef46cd87ee812707fc025832507ae00fc108816f072a0f9c2b08e2f0dfa024c0bb84270d92433c1ae8ce31456087462c43e78aba16b43e08e49103a42dc43e41ff807e07fc1c4884e83ff00fc46e8373103a21f436881fe830f0fa4424404b809602041f98c8c82db0fcc04083948097061c0b681c906460324025838707120f9a1f4c873119e22b20c3c16d03920c8c1eb80c900960e243cb8387007e061c2cc8d5f1c8e070447e85870b220fa41c3902f11890fa6499833e830f061c0b681c902720dcc48b83e9110e221426b880087d3233c00343e7816e41ac7c98ead0f12048c7d6812c82db14840258187070e05b44438387000e05b622887c11c9205b44144187830e012e037839507ae012c83d8f651c46051c2f481bb01963bdc4978d8080970e341eb803f0ae2239c02586c907ae00fc47983e9082a10844bc83e71f4234a21f4c6c9071a0fa42cb89790b2a105c00388071cc221cc444831909210fa61c688ad1226221c4128fa106320fa42a7404b871a0f5c01f857106e6012c40d88e50a522282025c5c906e61b4422483e90ede012a224c8071cc2143c444404b8da2156c1b983e9009602ac37684492171012e36485cd0096138c411880d061213722e6c6c9082e173485c8b9e8b9b1b24271880d0dda0c2465e45c9914623747bd88f08b2b1ce47d983428ae30c8c06481c90ac706141934561800e223a297c84907122282295cc8319d1143e27180aa89bb0844361860d19c63aac66c4491997a32dc1ce8c9e86ef0ddc28789c1046e2cba0e8c4dd0922074445a403f807e394401f85218b4e2f3226ec49113d6084c4fb4491940607445fc43d192161e8c48b40a58a4223f201fc0a5007d0d1e003889a807f00fc443803f000d0c7610482070b8a376213cc00710ed00fe052803e83032adc3798aba814b0fcc6b48e90807f09e41e8803f07de0e2418e818100de21cc1b9855d100e017c2d6873d0fa21f0409c87b51c923a1c05286bf1cc2369c440431d84f201bc1b9831d039204e4467431d9162137402f882884f300fc0c3c38910b5060619180c90392428c2138ea30b3239d437f82771d5a0cf400a802d0072124201fc06f007e05bc1ca403f807e14ac42e831d064a108420a81a100de0f4429981810d921ecc0c28187028209e415b82b108ea2e644d18fdb0afa39d43cc83471ae62c443798aaa8a5700fc037839506460dcc299852a83030f440dd8b751f5d00fe037852f072a428c2cc857d0af6072409c83d1019201bc1b98e0b007e06040c2818711fa04b409182770982387402a854d0d9e158486e80aa8ac315847b488aa8ac3) (ReplayFast.packedGroup 6 0x23542b982d11f360fd410886970d0e31ec3c0821f043202144a083a081df02541978211007e23540a881f2812b0cbc108803f11aa012c0e6804b014a0cbc01f88d5012a109c0ab8211007e2f6c025832f014a0254213803f11aa03bc0dc869702a90746485845f120d06e63ad857481df1a8c08e8780812b0cbc108803f082e03bc4cc80a30eb6025413f40ef865e00fc4ef88d4814b0cbc108803f116603ba025c3d3009502566e486ac80970cbc01f88d5012a012c20e80a50372378418a41b9814a0254025841d007e0cbc10888d5062606e40d983b304fa07421d9d08d023a12541a285c10b8a171c31186570d5d09f61048c3509790296025803f065e084446a8f6f02a1012e1978211007e012c7b781f280970294197803f00962352052c32f042200fc46a824d04fa021407286971bea1a1c0528f9b07ea087c4a0821907432f5c56982f517e9039601f80e511a909f6197803f11aa22e43c08de10d2e0b42126c945206e2f6c095869d05a102561978211007e22cc04a80ef9cce03bc2114095812a00fc10888b3065e0e845f74095807e0844459832f12a602542b7827c812b00fc10888b3049a0cbc4a9827d09ee340c744808508f6027c04a427d807e0844459909504fa0ecc2ed84c70c450ece197803f11aa0b441d08a5c849b0cbc4a9896d042200fc46a85390a92151c29f85fd0326119c7829095089a176c278827d049a0b441d0c211037206cc4bb818b206e12543c58952868303bc01f88d507de2f8418a80ef085601b401f83ef00f22e944a4816111aa378475081b9036602fc65a89410682063c807853912a6425437787670f7238dc5f18b2b1cf903be01f88d50826173407783ef174a37841688a8b0d2e1a744488c7b12a62e3c117823506ce2fb45eb8beb17ce114c1d088ea81df17342e485cd082600fc2e9859f014609fc2e180ef0d460eca077c03f04fe18f431c812b0d5641bc84a8d690f3601d407745d38d2e1a743a689528b9b104c01f88d51f36055e47b86330d3a055a2e4c08500da104c01f811d0b92004c2e6859f04fe18e446445cd8d2e081c4a945c980da39a405182d10d2e30d410689528b3f00fc2c488d48b37113c31043eb87d6224a1d9c20912a50b261648b728037006c10b85d287533f241d487f687070e0c6cb822107650a1e01f828711a915862b08c1114d60ab461745618ac2289468c4561855215822bbc57706490a1e1438595966e0a3c5ae4577a0da01f22b0c2a7156d0c961928604890b2e441568a4e888337a40714305890a245c321856116da245c01f830511a906c624281b1088115c601f88d507a6010c78c8bf30ac7229c4568e05114506c6242803f11aa245c3218563194e00fc46a904b12ca06c22b1c9170c8612142b0c2fd1dc906c601f83d303610b2e1658ecf1e0106c66cf80a3036206e470844c98dbe158426486df107d158649f84d910750f961f28a9117ed153e6c887d71add14b635082d68a531244088811f01390b461688bc711a9147667288d48a1f165c0218fc68193032446a44fd8b7a3d5a18bc4cf00bf0c5c02f8b0e83e705e40f9803505a9138e04280830e121b043128c7a892b01b403c8d81092a06f21eac3d511a9137e27c8ddc898f00fc61a44ab84d6238c1314495a1263a82220c03f11aa110420f805c85e731a467082f3197d12460cd83e8888300fc2cf88d488370aa45fc440587e21d22155c2ab11b10fa60218eec85ab29dc16a88d487cf19245ca8b510cbe2d8a16bc2d713e9076e6af8eb482f70cac72c41138b2e010c436817b0226076a1ebcd910e190c9e3be8e390b5d0a7617e832706610a4614e829087a334141e88c2f052e2f921e8c28f0552325a1d7c1471f8d0eae1b0835b0779016602c846486fb288410b8c5686f739146708d4f0cfe35121b8c33f1992334c3378cd4867f0cfc33c867319b50cfe2638cca866334ec33b867d1a910c9e33a867f1a810c9619282a9054e294a192ca41055a2cc2191ca5b14ea08bc53d42c996ee2d72155c4df051236c2143cb37112e0a1c5ae41cd8e1207cc0bc8dad006a07320aac42102aa0996132829b05522db2132cb2305462cc20e7c2ad19bd073653b8123187a167420282a1054a2e520a8c17902a107265238a49053629020e3c6530bb60eba0c3c0a91e7e361c2c941758d3a250a0aacaad02a90546164844081cb09945e340a59fda378463d40918a5a147203ec3b11ef22bda02ecb37177e0aac52c404b913a0c5201fc091122a0f5c072804b007e072409c807d00ba36443868e4b014901761eb80e5009600fc3a583db039204e419180c900ba054442d405d80ba222a0a8c07d01ca012c191803f17e6020c1eb842b0192071c07186a30d3a09ac83280530152387203ec09100f904ce0b0837106d50246072803f16a901f6048807d068d0246072804b064600fc09983d70192072403e8151101e38ac1f3809080fb012c19183d701ca00fc3a581c907e201f20a8c04b01920c8c5f780e5007e0f5c3a581c902720ffc851859911621b241bd815107d239820a8cc451952084c10e821f180e28342dd8cfe82670f5c025815103923c3409941518096054424a81c882a3012c191803f08460fbc07280c9039204e4715870f09822002099c04b064600fc21180e507fe399c06481c91c1605045f788fd04ee))) (q (ReplayFast.packedGroup 6 0xa140bc41f3850a41ba0f8c2851f2d07be1428d5a83db0a143ad41e5850a36820f0c2cd11a9076e16188d483a307b446a41cd850a07ea0e3c2b911a9070e16088d483730b1c46a41b7857a2352065c0cb11a906c615d88d4832b0ac446a4193856e23520c7c2b511a9030e06188d483130a140fa4175850a07da0b6c2850665057e142833482b70a1413d41598c9623520abc32111a90556142865482a30a1432b4137850a0a02099c2d911a9044e0f788d481df0b3c46a40e5850a0652071c31f11a9030606088d4817309dc46a40b78a8a063a055c06d03922d8c5918dfb051e2d2a053ca470546294a052c29718bd025601f8075071a0ee401f8075012a3ce46ad81ba812b00fc2df81f104fe02940098deb0375020e01f88d500de01d40364079882e337a03acae703e501ce01f88d500db09945ca8b27053e2d8a003c07500da0d4403980b70b4e001a03ac07320d60b9c44040738922044c1f885290a1e36441f9906b14c202dc021804b007e195407287591d5e356c4cd85bd162901b653089168097012c1c6806c809701cc025816f007e235403683730a5e22bc03a864511561b241b686c31f560f1c09c90b1037618943608b971a9501d6039830503b501ce2dc832f009601cc036897707120dcc01f88d500ea35a413c90e911561b0c5ec80aa80eb020409b40738ad20cbc01f88d50a463d9475a81db20f63fe401b82731df60efc52e406d809600fc46a80a7017205040a28f0d01c601b475080750caa01e419488a310e601cc48b4079807e04cc46a4075865e0542036c0e301720514053804b007e23540078075032601b42b68079085603bc0a8808302ea12a461b81568107038c03c80a701ca02e407780e3028a01e40a880a7007e356c04a8083116503be0718079001e02e40a280a7007e235413d8155178e03bc16a4155807e23547808b971f5101e605c8147032614ec29b853500ea057c00780e3014e00fc46a8329065e09ec459816d0caa0b5c08f88ed0d8201e41498d130936343a071c15501c601b400780b90366029c01f88d5024609ec02984ab0a06056452e40e3817205540d980a701c6056601f82cb11aa37d412240e3860a055405c8e1d03660514053803f11aa056407180a914ba020c6ad415982aa0c144bb8043014e012c01f856311a9055619783048173062c0368ca502aa02e4762415582aa06ec025857082ab062c3ac803f17e63c64053804b11aa04de1a388a31c0a229a053c04b007e23541e981a1014e2fcc0c581bb081e3c64036811d0236108c750815b026e22cc75e8154814f0f4c0d08159014e062401f832f0caa0ca445988d50ac20cbc37f4189807e06840ac80a7065e195419488b302820f4c05f81b51d42376c0c98537032a167a0acc0b907d1029e1e9842b0282382c025803f11aa07944bb8151017e06d47508e690326150c29b8195014e22cc16881578d3a05565ec8b8e814f00fc0a083d31c1607940a880bf1cd23a84059853312ee35a42558053025613c40534151884610ac01f85cd1e023574459844105a904ce47b82d511663d3c07140a783a20d1a041c5c10b7a020c3e38f0f02820cbc41e81331e42080c0e1884b1d42038c16a81b7014d04ce7878083065e00fc25581331ba2038a099cf0f1e1a06cc1ff874a81df00fc05c88b306520c140f240b98ada36340c9811d1d6d025601f8ee280f301e4612828f191d01e6154829717bd012e04a807901721f8c05c8133012a012c108803f116603bc0aa89e302ae33b41168a12817302e40a881578096183448b40b9812a01e40258211007e235472a88c7017205546fe856082ab012c108862520d61bfa05cc04b0422189403c811f01710546099809500f2012c108803f11aa05440aa81571d5e30a20abc1e105523f8c6a6863308e905560998079042200fc46a84211166055414782a902ae08b485a899918e1055e50e899913f1055603c8421007e08444598b2e82a3084401f88d502a21084459815902aa0a541538bdf13ca30043288221179d054601f88d515620ab41538d4d02f230a2099c09500f2046c4c880790096084401f81510a22055c329813282af0544025803f038d05561088a9b14c62a5c1478215064619445374151807e235404a807902360c9403c803f0e8104ce81c896681df08441c1840903fe03bc1178231141d03be7428c0880f301e404ac04b060901e60258211007e01e484c803f01de084403c8dad11aa23dc051804b118e09fa03cc0ef042200fc57380ef012a012c108803f11aa0544051813312e20ddc036808500f2061408e89411cd2142c0c489f11bba360425681bf0afe0a620a8c0ef012a084401f89910f0230f4091413380962e5a077c0950712012c108803f03e60b440778653041103be01f821103e6012c1689099042200fc0f988d50096138c3c040a5807e3d2a04ac211007e22cc04a84230096084401f88d5014a0b4447b80a304fe16fc2e1861f12a608241f780e4814b012c01f8654812b084401f8eff0362012e108803f065e012c1c48e59116602941a08133085203bc2ff86a3012a06cc21f40ef807e012c1c48211065e22cc6ba409580960e241978211007e22cc1a08e590266382436488d5025230f487183e4809702541978211007e2354077804b02a209342b94151809603bc04a832f007e) (q (ReplayFast.packedGroup 6 0xfbc009833d04ed020e01f832f0032017c040817b00ea0fbc72c8a61068e068402580830d3a041c4a780bf1d4226643a483c307562e3c7d78f6b0b1a134426280ed1fa22402040c01914c20d1c025855b065e00fc646874b07b616b43de87c110b6239c3b287b51c920b740a9405f9f960fcc0cd803f0f5a0fc42028d7d0681013e0448829057e02044658081009e156c20085a7016a035418581690e06216c1f187c90efe1cb4205882107b6077406784d90216017c48388b109d2055c66840d592160c2c040804f099e0354193885b051a102c206855d0b561f2439681090216241c30d83db0422100402785a70cd61c0c1e6815719b2036c32d90070d520bcc0d88bf8851b216c48588b10aba0c5a05ac0891052239c1858401009e0f841468081016a102c3be8e3919e90a3641c888a82a722c40a9885a84bf2e645df82a9166d013e48a8089009e2f32057c0af1f0a0b42087c019037d041e0dd82b703910226087807b0112041c040801907ae0a34479890b12223c243df8d7b1c2e00641eb8081051a0f243748e3b0df2032415d85131491041e03d801907ae245448589110b2e12446c980b30e2e041a044c401011202047108c8d080202d412f410386de06ea072c99901461ff407285bf02060a644b74221837e0704019822082f70e1c0bd42b180322e62139c93d030d088e1118840848b1a2481241d78b320eba0d9c7fd007d061e7cd80ee82e70d6c7bb4133800e1c2a04ec8f7026502260d08597008616842878491009e1b7471080c909f2137c2948d8d013a14d40c380b50726022454585bd0b7e19a40d941518b02160a044c0430b4207bc5e38dbb02a1013e044804f056223fc7758903020f143c09c86c30bd615546bd87a90fca1fe42458e331252388448e4089809e0ac447f850f092202240408139006602cc09880cf09aa041c42d413183363a047c98af48113022402782b111fe154c28781390dda14546bd87a90fca1fe4719848b105a38844154089809e0224411404f86e20ac428784910066165c77580430b42159432c84ed0d3a1a9c0988173019a013c0eb827305a21acc5e941d78a0e0d4c0eb41738086030c051824505a1022615888ff092202cc28781390102216c1c0806102e61cfc394830b01110dc615888ff0a1e124405981391dd6165c0bb85b50b6e3dc44c6853d0982362c067837110460e240838869090e1e743ca90ef1aed041e0308381020d0e260bb83711dd6240a1b8c2b111fe3bac1b888370b2e16d429e8d8b019e16dc26084910166143c09c85eb0f561ca447743718a1e12440198eeb02ee10e47dc42b18b2e010c01f86fd16b60ac21b7c2d5049a3e6a081c10305360aa44c74103932e0a7c4c240fd942a28ac3798a2681eb03d407e8a2d02062b0207ec0fd0e7503de7608b69159203e44e840eb84f607d4225406380c6274407580f7137501ae185806a81f72da45b6849b16cd018e07d806283930dbc0e482a111850dbe0e48b63054e2c8a1b6c9c3138e084c4e041b38bce06ca1a2c09f00a60052075c0eb1dd22742075cee901d50cc65c88a4f054e2cb2182c3050cee19f46a943059a8619c46a242f9983a115c4f4429d8a321b22138c0ff017903de07e80f7135903ee07d827080c72384082806283cf1c8c0f3429186ae0c7207acb69149e03d4564419989b6245a00cc0190086245200cc01911fe0f4c0cc803f078e23cc2ad86491089066600c88fe812315744ce404f8296141c6b78af500aa052200cc019053a0f1c14884510f921dfc185840c80330a741e382f90122222c00c881d07be1dd40cc8e271006013c8578822812320a4040829d060a3234048855b078e1b242d68b8b0f921c4486e4091853a2e34200804301221c1a182c29d078e05a46b190d107b6242c2038e27064e24442668091122d0be6023888b01020a7420080431c42323412f429d87020a4615f808110b5075e0cd85a50e8e1ebc31d81d702d20c12146c5510aba2152138cee911c203cc54440a584e2029465d82891901029615180a484e3343463b828d1959075673181d6837b0dc414e867b066106ce2f086aa8123166404881b308221fdc1d481bd07e61adc1a285250b82172a0dec091036610441d482f901910246768819b1ff216646c8807b0b4a06f42a78d6f0a7a05a40ea809106da3b442cc819b037a153c0ea8d911ade01ec7528ff90a7a05a404880b1007e0c12048cd6f0b3202bc2478291012200fc1fc409181220be4138832f14b90a462cc83d307aa09c4048829084e309c40a8436d8f5e02c41d68280850b0a1454e4075850a01d20c3c285030d0246142809086a33e9446a403f807e23521a0c28509850cd61428ae686670a144ba4323850a2fea190c28520790c7e142904c862b0a145ed4313850a2fc2182c48311a90b9e33388d485b30dbc46a42cf8aae2352166c2851b650b2e2af88d4858f0a144e240ad850a02b2161c2851d190b061428de0857b0a1461e42bba006235215cc64d11a90ade1428502856b0a1450c42b1850a12da14cc2851e710a4e3f888d485030a1468f427f98c6235213ece2b11a909ee1428f3e84ef0a147ba42738fd62352126c2850a2d091614287ba845f0a146fa4221850a15e2063c0c711a9080e142904e83ff0a147b741fb850a26920fbc2851dc107d61428d9c82f3) (ReplayFast.packedGroup 6 0x2bd40d18ea117d207020b9c1731e2d088600b827083ff0c340fdc013122d07c60f882a50542006468c41f1956e0a8c0f4c019153d07761828cdf19c219bc66840ef81de24cc04e41cf8bae176469841c980263b220a5c5990012052c0dfc1bb037e35946c041378b7e04da0c4c9f3043228720bdcc2917aa08944f5417997a2309411289e682e300fc021833311a5057e54c819d07d1056e14a8b5c827f004c27e4133803232e2085c507169d041e00c81c081d7302461886db185103961ab903a81b700645e540d3807e02ee0098154816b042c025842480bf006402f40818096006401f805f81760f9a025c04b0832108420f81328097020402f804b083e00fc06d815e81030cac04086fe80bf02d420f803f0582017c01f80b50146034c13d87c5010203ac35390c5066622f206dc69f0b11034e00980d30102012c20f803f09fe132405540d381021a7c37f40818dfa02d4025841f0b2e00fc7ae80810b3d02d6069803f016a0552069c03f0096107c19240b58096107c01f869f0649012e20f804b06561a7c05a803f0ed6034a05ac03f06560cd2025c03f016a09440728397083e108420c804b016a039409f823b04a2094c108803f02b605c414b8f07168600fc1bc8045007e100406d810682e3039401f841f11b1056e02580e51b6200fa09fc253007e36c401f88d9007e0a5c5d94107869e0e1411140e5883e03544c9803e81b7036c0f8803f0c9207a206dc64902e1034e09f803e816b107c05a404b8832107c01f80d300960ca42a081ff0376039457140d3a01636dc20c8421083e00fc0af88b704a206ec08380d302820b1c0f78de315c5034e45b80db037609ec0728ae303f607cc27780d3090a036c0f9827b03f6034c2778baa81b7165c06d83e8820f00fc1b58da9147e039601c813516fe0b1a06dcfdb033e056a069c4c1099235c406940d5807200d40dd40ab965a2eac1548b908107179c01c817481030b040d0822080fb2acc68b82a7185501be13d83bb00dd01e6296818680e70a5c55b406f84f60a046fb815a809f164403e82c30649004e00c804f007e004c37e806f00e605e439b81890ed6002c2df81b3027d01ce00c832b178901be027801300f21bf42d08081007e006403788170b2e25e45ab8797191a10ac0418353058101be00c804f007e01cc00986fd1c5e01bc192804f00261bf43508b5680df03c400c842b030e027403780890152248c37140898c6606ca03cc04f00261bf400c8427009e004c37e808100320cac4bc83950849004e04480ab00f2013c01f801901750036009800d019902ee15580bb05420a6c1448b21038a291205dcb4b052a0a3c52381c5164502260448079003202ec1de80d50d7a379206ac019011201e405d83bd010235645bd804e8177013c1958079007e006405d81790e6502ee027841907b601e414340ab811201e405d8081009e01cc078801901560bf4195845d077a0c741788d9503421d12055c01900f2013c1f3803e8113013c01f807900e60c0c044801901550226027803f011209340e280a5803206ea044c089009e00fc03c80d50032020405d807f014a0cac3b58073060602aa06ac0bb01020ffa044c079009e00fc00c813e80ff21ec43e83ed11b901e6027803f003201e406a804f007e0b0403cc079009e020401f807301e20064044807f0146036a03fc04f007e01fc037833501ca03b600c83248113013c03f806f007e0064044804f007e039404ac01900d901e6039804f007e03b418880e500fe006420a8417197201e404a826480f300fc00c8417082a32e403c82a900de07fc5fc40ed809e01fc03788b081cb03b4027807f00de05bc05d807301ca22b429788730ab61f82072c04f00fe01bc01f817901ca1a7c34b8073009e00fc078817b06460dda072c04f007e01fc0378081062a013c01f807f00de05e4076801913322644265407f81ca013c01f807f06560cd4040831504f600641929009009e0cac01f807300321a84345869b0976259c19888a911590396027803f00fe0cac19a80191332041c02780a3007e01fc160808100e603c400c80db90c600340d0834080ff013c01f80e500e60064181818b00fe07342df87fd0146036a03fc04f007e03940c5801900e60c0c19a80ed017602040788009001639c403f80350ffa018c2e1820f04d61a8c084418b859a002c58e40e5809e00fc039830301da03c400c817b133225c401f80e5036a0c8c0c5417b809e00fc0a9c0190391042e00c8422821332e40e78a9281db013c01f807301e2020400c80ed1332028c16087fd0b7e0a6403681a1019a00341a081078832097a076c04f007e01cc181801901aa036c166800b0026325206dc03f064a0cd41958b63148e0ab45b640d5858e08bc19240bb8032013c02f803f00e60c0c07880d5015602d419580ba815716241d880ab0d3e16545cc40d584de0b1c1608577060102d601f80898ed60c4a040c04f07e60204445804f00e6034437e80f1102e129a041c04f007e0064350858881030d1c4458073009e00fc18180d11c9901ce039804f809e23fa039c829065e00fc00c8081085601bc03a89df0ae626640394081809600fc00c808101060f5c1f986c9191a23cc8719109079633ba041c04b10b602045308347007e11443df8e171c7623ca040c01900be068401f80810106)))) (q (q (ReplayFast.packedGroup 6 0x6240bc433394be276a196cb73176219fc5dc431d97562eb43388b68861b0dc40694277834209da156c9b1055a285a166cfe905610a6614c839911e50a661ee88f281230e24198837901220bfa13ec33513ed00764ed8b49177200745d341f3809e245a0e9ccc108ae33220dec30d079d06ee1428281046e07220dac25302d905d605d81a903cd05ce23f890682a307ec077c31901dd051614089d90de62752077c31b0719020e00980ef014a020c1b88325028a051c364838f1785051607783a51719050604e85e3075503d609480f5105103be0778123863a0e1a077c123070e03140528141028a03bc7a7805502ea054416e81a10af606ec0b9831506c20cba0a8c2f3101235e2091c0c5014a03bc091815082eb01d415a809c82a307cc13e412382460ccc04e8137802612ba091c2dd0b3203bc0628083014a048c0b3832482471b24054838f071a27bc0298e1d074a059c6854111914207ec1c6884906ea22b2077c27301aa061a06dc09d0f22061a062c12301b5020e1f4858b010606842cb85a10b22031407740db8dc620a2062c0a501aa10c40fc80d5000e165c2f68bd3007d020e0d0819f014a0cb406a808302ea04dc16a40bf82a2036a044c3cd011102b605f80c506fe2bd4208811101c23a7c73180c9015a071416680da815b02b414c872f0b7a16fc33480af837a07ea056c50b0b4a02bc14b81d3015a0edc0da87f6876713dc48343b1a1a238fc0b1841106010ebe32c8b4e875b2b1c0798a4a8757027487f818680ef01dc48341a587921ba41ee81a503f50ea62218906837f16640a385691e3a06fa1d3c56b120d08be0178efd1bf1012e025822e8113012c04443a580961e321d0c04b0f090e6602583ea85f7012c17d439780961972157c04b055d0e560258ed48727012c70f4391809615621c7c04b19cd0afe02582be866f012c19b438d809622921c4c04b11d10e1e0258398870b012c47c4379809621421b8c04b0e090dbe02583fa85ff012c43f42df80960ff2163c2c71a8d056e0ad8a58835f1a5c0d740438b32010a067c36f0b3203240dc81b520aa004c6b586c5019e0bfc02581fb103e004c16f40cf809616641b780c90026165c0fd80b30afe243447c88231c7a0c6c60f8909019e373c862436f8176012c2cb801303521c1c5df41a98c8607ea063c99902a502c600a81a9018e02e40584085810a241a1b5c47d120d0d4e2f3864e8397390c0e543518c86079a1a7c10703722dca1a0c04b0e0e0ac217fcb7105fe2c4a19ec02b005e0272106c3571bb2083219acc5708ae313a199c0d51b990aae0d082aa8663012c47d416d809605b2197c04b07210cae025838e8653012c1fb43278b021644083429f835e034a0b3c0130dfd034e193816701a60a7a0b3c16709610c9e099816719bd057e0af847500b90546482817080f3054416e4019803201e2081c0190205029e00c80a680870064021403f803200fa111c0190445052e00c814a864b006420140ef803203ba191c019219506fe00c81be864300646d7407d803201f2055c01901550c7e00c8330863b00644c840fd803203f2057c019015d0c5e00c886c81ab006406a41518032054218ac01915c50c4e00c8de48623006428e4075803201d2182c01909090c0e00c8fd4860300641d341d78032075a179c01906a10b9e00c82e685e3006456242cb80320b2a16ec0191fb509ce00c827285ab006416a42d780320e92168c0191d4509f600c827c813b006404e42c780321ffa161c0190fd10b0600c86e4857f00644c441878032061a15dc0191c450ade00c8dea855700646c242a980322842152c019195d0a8e00c8d1a853f0064608429b80320b5a14bc01905a10a5600c895c851f00644c1428d8032257a144c01907810a1e00c8b3c850b00645b142818032273213dc019150d09de00c83c484e300641de426f8032261a135c0191a21099600c8d1481a70a7c0f3404b809607ec0698eb080db01b414241678546106a039c01900e6059a0e0c019172106be00c81ae837700640dd81c10afa1e7a12fce1d21250936025870084431a5475941cb803218040e5883105ad074e05481d307761122101c67303f507c610181c683df19fc0fd41e780322e520e4c019172505c600c82aa82bf00641e8407380e6325c1568a8280e70a540394109803204220a7c09b044102d612a8c0c809f013c6a78d4d0ce23362037c02103cd013e0a78cdf0cda19ec6704007800e0722021c51d1ade06fa01fc1bb164a0702003c04f007e001c14c804b01a6010c12f404f8086012c4bc87970b2e001c01f85a1037607047ed81ef009d00363198ba0800f012c01f806f016a00e40038a99001a057a05ac06f000e010c06a8171037501be069804b016a05dc2cb8043131a1e5c36485ef002601ba05ac1770b2e3d8c021897e80df012c0bb8f63007e010c2d086250a0a02d40378588821307c408441cd9a6e19ec69941b39a8634fc33d8cd081130f2c474408184aa0c82037c06f007d01b62df831e8097093404080a3009600fc00c808900da00d40e681b2849b006401f804b01a6029e0538b9516da0a8452940a7849a0ab4053424d96c60a9452441cd8b7e0732117c57b0afa2d4a100caa7154a19b4554401d803a115c02287150401089611286790ce630aa112cc210cda308a111cd910336) (q (ReplayFast.packedGroup 6 0xbc67585ff019240e41ba8229044e272a01ac211005e17fc5be802f0496084404185ff006a0c8437585db012a0c1c0644035806a00bc1258211010633ac6fd809501920dd4178822900da273a01ac211206a00be1088093015e00bc1bb807512a200d40c4822b045e0cf40268297013a028c00a850b051a40ac0474035806a00bc1bb80af00ea25440498189005e02bc03a8951045e09c203ac21f04262cba01ac035036e0512036c8f3073a01b201ac0c7005f024c10880e5005e00d448285e700ea02fc15e8081018901d610881b104e21cd4139403580ea00bc0728093006a05140e3818904e105161088082806b00bc0578211037600d411c80c4806b084401a8e8f028a08dc5d986f3176d01d61088074805f024c057802f04662e8c0fc81c9041a1bcc5d9420d843e0aec5a1402f846600bc50240e5815e024c1088291046600bc6e580e483f32d1c10f8bb681cb08440418211012602bc01a81f90b7a03941068233846608dc293420d8b8216f41064233968208744e940e5815e024c10880e502a207ec08e84e50cfa19fc5d941c9850e087c0e440af81262dac057859d16720864591802f0422372c10c8b2317462dc414286f316d902be4aa895701260844117823306ba09c415f8377009a40ac04780c7036e020a047c09d011e02ba15fc541010508e680a829484670a141089037040e25141bb80c5001224147478b6d0de62dc2117c09304220d5c1ac903706ed024e049823316d62d8411c822f138d08ce6ba8211046608d648280828127024c1628b85043e2cea049cb6b01262d82117c22f1ae908ce108823504660aee33d81fa84672e14119821b13a62d04026820b0c020a565da81fa846b2e1c11a8bb284e70784062802f04e509c616b825f84e223ca036c06d0ed235e2036c295009a020c015806d1bf6028c00a809504be022c064429595862d7c4e480c501f201b46fd8095019108ae5cd8b2904562d92144c36506ae0d741b1858512c20a34232858b052a256414482ba851b0afc146895b05770e7447941bf89ae07ea0bac0310699052e0938658811302240ba40b7828e15a42cc81bf0576052c052832f0b2202da1c1c66d03f50dfe1d38e1a86930ea425c40f181e20d221bec0f115e50d6e0788500811703c404540cd81e2033219bc0f109fd03a607880e8855b03c419b412d825a20a2092c125105104a60948828825704ac4144247848e20a2154c3b31051021e043882880e301c44144085810a20a2064c0c91051046608c8828823f047c4144117822e20a208dc11b1051047608e882881c7038c41440df81be20a2060c0c11051045608a8828803b0074414423f855a0aa2117c23f045d056e0ad82b084bf067412f428b8f8a0b9a0f4c2dd0a1906060c081e8817f02fc081414f8516053a1acc23d052101b603681c6839f17440e7434d889e10e21a0c44f0c490cd62408906866711e44834325886e241a17dc4e9120d0b662358906853f11b4483424789d6241a111c461120d080630d8906810f021c48341f38c2a241a0efc435120d074e23b8906836b11bc48341a388d2241a038c071120d062e2b3890682f7111c483416d888a241a0b4d0210c69057613088be82ab0f340ba40d981b2286a06bc17b06fa08c406b413188b61a8c1bb4127920e13d4414412189e6241a084c10916dd018e0318127105104264eb80ff14a904061ad835881e7271c7548101148d038623e890701c203cc0e989fe81e7114c22c89fc81c311f44838cc91402115466140dd875a273a06ccd3f08ae34b2058c0f3040102b627081fa80f7004c0b640739d720b5202ec4e7120d00e614f818b0211007600980ad03360fa401c81070b32038400e86c90cca0dc448b838f072e355a01cc19b015a041c2cc80a500ba00e4098405d833602b417d8d8b02d23a040d183e906e2007405283011b220174058802d05b2081c1958383071900760cd80ad020e16641f480a50602007486880e100f60ec42a484b9097e0dc448388ed12c63ffc039893501ba036414d40dd803a01ec056819b07d20c04868854901c212e4083859907620dc425f896300e624d405288ed120e00e411180d997920cca039c0ad066a03141928255075500760cd80ad07d200740398335025a021c009837101b901ce00e819b015a0fa400980d900e606541e6834080e702b4052819b020e16640098f37169e00e41f4837100e6088c07181151cde11f406e40d9802602b40cd83e901b20d041e488f281bb12b45d840d9815a066c1f4801306e20174071801d014a0c046c88e21040e3c3406c81150656037206cc1a302ba02c200ec19b015a041c2cc83e9014a0c046c88389120e13dc1b8801d0242046417d8d8b0346077c74080d900ba02c4071803b0656241c7e9824701bb0e0c088405d82aa017206cc039169e02c40da8fd2803b066c05683e90712241c27b8371020e166405280f1066a0c941088087018a03641c98039169e37bc11e8e6301ba07cc1bf834d003907ce05680a50712241c27b8335010e0e4c01c819b07d20dc41928def1e1a041c2cc88f50cca01e46c181f2872702b406283351b2202740c383ab092e1e443b98e21041d0e26056819b07d2113c00984fa86ff0e4c19443759646270407c8abc86c3266405f4335815a020a124c56f120d062612486ca82f3) (ReplayFast.packedGroup 6 0x1d60fd837101a90156081803d0bda10f45a781090876062c6df810b020a0bdc0ca82530476037402a807521120ea400a848d0a96052403f407583f60cdc0cc833500ea27440bd8d8102d202c202ac055062e408a02ac1090316168c7f0804305ba015206ec03d0bda10f46df8b4f0876040c082825302120c4406e41098022050c73640dd8922062c00a817b066a0174811848d00ff0b74194807f01b904160068103969e17b401e843b031636fc03b804281ab1994027405580a623cc1b7816700aa1292058c0b101a9016602c82b081f70aac47940f381e6097a039c07306d503de0098d6a81e703cc29540f581fe28a2079c39f073a31b206ccd071a0219b468440d596022bf43368afe8183265406240ab805a03c2047c5b3011e13841d340a7944619e450f403f807600fa03ac16d066901ce27080d880cf07ec0b984e106b60362006c067010602ac006807300ea042406080d5014e044c0e880f301ee048421d80650d4607f2079c0ff05ca290a06ac0c101ea019a060c0f3010602ac03381fb00ea0424039800d0182029c5da81d101aa291c5b6872b09422d9a06ac0ff0ce2294a060c1fb0106360c08181d101aa03fc18d80c10e5639ec52b8bd3071d03de00980f281eb1a740fe40f386e207f206acb4b017b0bbc59c40559cbe004402a8051068604046c7407580ce031471281fc80e7019c06281fd00ea12d43488e4300e501d6041800d048202ac084806703fa02f434e81fb0182031461c8285169603cc06a830300e903ce1af839f05a223ca06ac05306ce125c10740c181fe19d452840bd810600341208294801b019c0628153030e02a4006805305e6039c710820f0b7a07f404e869d07550036062818700ce003404182670d1e04240368b390bea2c8c142809d03f6098c1b986070c7e054c05584c10d061f7c3bf80bd0ea21d546e08771205233c46f982f2817b00340f140af8cea07ea055c9c700db0c3c0fd4067811e03cc06081050259017e19a836b04ce062c5a7402b8026066200bc08f002e2dcc015805f00da1354100819880bf005c5b9802b00be25ac04780c914b202941938301025a04a40168049010e36043d78175093a2e9a00bc095002602ac4ed80af017e2964092801720122d740ad809b01c6076c05e8b370e421b6438c8bb90bb637c45a484cb05de01140338bc10bf2166a05fc0131eb902be04a80af05660322057c08f177e127c52c40ab812a023c08d8a590156127c5df40ab823604545678511059a064c5ae82f5178240b41768b48812b07ec26d808e81270ac42ed85dd0101023e5d880858026093203cc2750c52193a03ac07911e500d601a8a4f03f601d4596831f010a064c0068b6901ea0bcc80987550ee20e6c0de81c0810b07ec3218baa80eb19ac01a808f032a06c45b48085175600ac12c8074811f00d41828d83175500d60fd808f16d2017c0db8bab0cd600d45e48074811f1f145d6818f13322eac0558c4307062ea2045c01305590216754812c80eb19f429840718026198a036c32d03f5017e036805f13320ad407a406d814e05c405181fb03ea00d2015c1fb005603bc04180c901760252017c597074e16ca015c08301aa1cdc0a880c8801b00bc108800d017e0b2c015808f042208d201ac31d0c8e2dbc33e8bba805700bc006802b052e16ec057402b80da00bc108834101f600ac0578035005e07ec18c8085023a0844342838701ed00ae10880fb120a024c057802b005e176c036800d017e255c4aa8b6102ba2da409581d30c3e17ec7c680710f96060c0454071810a01c40e98f8d00ea0caa095c0fb03f6084400680bf09c2032207dc02f015e00342dd818681ef03dc10d8b450cee2cfa07bc493171102be1088035015e08d44e381fb063203ea036c211006a00bc03680f7015e246c07940f78422003405f802f01ee1a5c16540fb801a0b5410880bf019103de01a86f70b7600ba036c211001a02fc01786990595003601a802f042201b405781f1018a003414089c713520a840d889d501e61a3c06389d681e726a44e38b79025900360368211005e00d405781f1018a003459c828714860a8407f81b1025a2d0c3478b45018f19c40fd400d842200bc01a806d015e07c42f0821d0182031c05386990019031e0368211005e00d405781f101820a140d88b6d16e61a8c6b986f3218e2dc2060c0f3025902be1b6808f811e085c10e8b22811f00d44a68b3880db023c036802f0422030431380af16d2031c1a081b516ce03ec24e80e5836e291a063c211005e189c34b8ff301f502be108802f0182023c057862704262cb40fd86770cfa2ccc3428b308183023c01a86f6815f023c01a86f7006a00bc10880af0c4e2cfa057c02f006a2ce410880af0d0a07ec33b8b44815f00d459c8b430cfa07ea049c03501262ce41138b1e8127086c10a8b22811f00bc10881f1010502065df80598de62f0a01ac02f00b2084401780350102246c06240598bfe084481c4035805e17fc1088035164601645b0822d2072271a03ac02b02c2059404580c080b300d44aa8957005e17fc1088ceb208e40e4105807500b204c42384035805e17fc1088035010240e403a408190ea00ba01ac02f006a0a5c10885ff0d3237fa03ac0f7025501b601780950c6606bc62940358422020c01a8361012900d601a82110106))) (q (q (ReplayFast.packedGroup 6 0x2a3c0abc6330026055a0d0c5e502ad067e2cb80c9018506762cb849106220304065822103a905ce1d48172825304a40fd40d981b207ea007c00f03f5035606a81fa8333303c0fd4121824207ea08ec11d03f5046e08d81fa80f301e40fd408f811e07ea053c0a703f501ce03981fa823304640fd406780ce07ea088c11103f5042e08581fa821304240fd4105820a07ea081c10303f5064611281fa831307340fd4183867e07ea077c0ef03f505f61da81fa81d303a40fd40e781ce07ea06bc0d703f5030606081fa82f73a5c0fd40b7816e07ea058c0b103f505d62d481fa812b02540fd4091812207ea040c08103f501fe03f81fa82e342ec0fd416d8f4607ea0b5ce2d03f505a683381fa82c740740fd41619f1607ea0aed01703f5056e30681fa82b30c640fd41579bae07ea0a9c4d303f5054633c81fa829b1a040fd41499baa07ea0a3c60f03f5051630581fa82830c240fd41338d0607ea028c05103f504c60c5878e807300e4164412d99c604cc3798cde82570e9c199401987360062094c66b02f9037606e88f2824319ac1ad411d8cd60df208dc66b066d01e6335807881130e6c04441198cd632ca033c66b00cd044e13b88f2822319ac0a0410b8cd60c3206dc39b01b5042633583aa820b19ac1a941038cd6072a080c31511e503e618988f281e70a4c47940ef8cd63b6a074c66b1231039e335883081af19ac23140c385ba23ca060c66b072902e61cd9018816f19ac6de40b18cd63a6204fc27f11e502563358496812323cc3358630810319ac73d407f8cd6216202dc1a711e5015e1cd828280a319ac330404b834223ca01fce5704c9004e0098962803323cc1e480908023141c02887791f1a1b4c619400f87920d42004c03f001204840d18597049a16d2005ce2111e5002600583230012003c00981fb055a03bc1c38371074a32aa004c0190012013c01f81a3053e088c16c800f001600442838c8d0512004c1338337031e168c08082d304e1006e02983451ce6058c0734019807e002c007829f009e0b641368157066e168c1348009064a077c2838223034600640ce81ad1b020d142e58057091a0814619854c803300fc005800f053e013c16c826d02ae0cdc2d182690012030c2cc83250a0e088c0d180190966014c1a285931ade039c0b187f70b0a0da47394019807e002c14f804f05b209b40ab81a304460044021848d22120dc45c64009809e00fc0d1829f04460b64007800900161664283809d0536055c19b801b04d2006404a85a30b1e16440d081d9097d006e01f800b009e002404e815703460a7c008800f001600fc19b85a303f6013c004829b013a166428382d90446068c64682d301ba012c145829906e2006a008c147032202da005c1fb22061b24004808105610026004800b007e0bec1b8400b8016433482a80a48017016c00581b9001200fc11180950b1e004425f405b801606e401f800905f6003c15681930a0e0a7c15885a305b2088c0d1804f003209a40258095033e01fc0d0819d01ce03cc3bc86bb02020d2a025c599062d00660298042801700fc192850700120bec0fd85a30bca003c16c829f009e002c0db85991fbe012c00c8345033a36f200cc26701de31a462082ef19c1002e01f800905f6179402783aa8013003c01f829f066e1a8434e800920a6141c01f829f001e0cdc350869d05b2013c7ef800b003202a4074805301bd002e007804f007e068c14f82d9066e1a8434e800920a63f7c81185a502b206dc04f85990336075c074842f00a61de413386b905721b5419583a5188e31d416d8caa80130024005803701d20632025c0b10a361a2414b401b9a42349c3368d2480231794709400f807e091c1548223053e068c027801d0192029401d801b001e038c0608186801f0324041804b001e3c841d283a11719003e05282070412003c00880570c063afc0a682b70b0e1872025c04b020e162c2c384650f31006e01f80c9014a0b64111829f009e037c071811901f20ac406b805b053602e408183a51a0e272c604801b188d02e68478e1d017223cc1e4838c820700fc16c804f053e032406f80e3070d03e601f82a906e1016e027803f053e0b6406480df0232038c052803b04461794866843d028e050c188801500b605ac08840df84ce020a01fc04f007e0324052803b01be0a6c081831105ba0a0c2df80f8820716641a640f9807e0324052803b0875037e2f2843a81bb068404ac599020d00fe009803e80ff06840cd836e807f0d6c2cb800700be00fc03ac037069900fe01f80a480bf004c03a405586f607ea027c01300fe0dc403f805f03f601540e180c903c2013c06a80b10129035626d81b2816312d419b409580be07ec02a80c903c202c406a809509b640146a140d58cf619f469f8b07200a03e451040b183f601540e180c909b6334480289dd1405025658580f9144d01fe5a78075849a05da02fc0550bda00f421d82d9012a032202ac05f00aa402c01e85ed087a004c6b582dd020e07a4479819b06de0dc4252405f969e17b401e843b0296124402a81db031636fc02183af00ee017481180c480ab17b401e843b169e01540a58dbf00aa038c16a8103007a17b421e8b4f021210ec03f8f4f01be05ec029805f03e6080416c83711b1207740fd405f80be0aa403a407f9b7e040c02a80e30189) (ReplayFast.packedGroup 6 0x4016803300062efc0c980bf001a35446148ab11922175c011400d800600cc0008bbf017e064c52c8b3716ba17440114003805a0094000802d001a061c00a8003177100660158d3e802b01b45b9400d805a00645d38001166e00440168019001a2dcc06481590616073c01487b70eae1e1c00a80051785005606580c9015a00540c280f11d5a00dc5d84015858602341c2400d805a00045b9801900220034064830b00e6005401b838f1aa100662f2800902c6015200ac073015e2f047ef82450206001c1338386801b025408481870bca2ee400180af031a01cc07380f515710006019802d002200e4000803f19b2179c805816319220b846a74001802200cc01c804f000203240e28d55025a07bc18582c7006e0e3a000c011005a00cc01c804f002a179c805810502c602d43148055007a00046718ce1001a31a400f82ef118a08f46204001898202bc55c82a3193228a404d814f046e03fc390871d003a049c38c875f000209d40b7839f003100f609d80af1d3900560c08039025a00f412a8014807b06040968123002b03f407f80148073076c5df40379e6a2f4c090818a805b00b4019c01100b100b65df82b1016218cc04a80bb0c0e00b401983c9006e0cc40df83e30f861f64099803904ae03ba01cc2fd030e01b4064403782ee0e3a019c0b10c5e18cc2ed809501f603e41aa80330b4a0b7a019c0950bb602c431980fb01ee18bc07c83551ab20ce446f804b016e033c052402d80222f0a013c3a900ba04aa011c09b12e5007e5498c691636331c04d80270f06007a008c0230bba004412e817f0291004601185dd01021b240bf8d6d0a1216640a4811904ae062c08882971aca028c00885a1000e32340b280d70cb100460b386c9004617740bf8119031616640a48257022235940168081052e028c06682611df63f7c0219027002100b601185dd01021b240bf81490232095c0a5811102160322011c023005a02043648efb0066093c0718089006e059c0af40378b32196408f80c280673bec0bf805101020a52011c023006600d624885208067008c0528167005a06ac14e80810d9200d400b4023805a008c0d5829d01021b240198167006a03541c88072806b046c09083a900ce2e8c12d807701a6010a019c0230d92050c01980851531008e364859900460224025810e80471b24040802302ce00b401b80d504b601cc2f48db91e4600ac01a403782420024098403581aa063c1608112804716842cb86c907b2141c2b2851f0d6a028401185b28063178c03f8507016d00b61c383230d9100965df8b7305762ee2011c009006e033200ac03905aa0274027810d154600540c48d37018e34e434784730189005601c809d009e2a8c08682d5002a2adc15d80c715622ae42f085f902520464123401589422efa002c6c30865000e00a8005000602ec0db8157017617444be80af14a9005600180af002a008c08b81571599008e05d81b70326031405d81b70326181c04180bb036e402c0c982671b8e014c13680a9012a083c1ae809f020100560188034800b00c401a8003015e402c59980e90006402c00282e3163d00168058005022e2af2002c003015e02ec0db900b0326181c002801500120be40628e4301bd0056002900b0c6600c44e884570342305a002c6330c0e00140d0836a800b000c05d81b72016181c0048247000a05740578c1d13d22b7c5338023046e1862002c0bb036e402c0c98024800702ec0c9800320162c8a001c0bb0326039405d86330326181c002803d0176005404b80bb032600140048099005a000c5b3402da01618cc05d81930c0e084411881470f0226ec1238945132a015c00540038132000c30380bb032600140168457138d00b605d81b72016064c123871b137600960418267003a2652002d00b017606dc0c98111000900562e88972800b174405d897d006202ec0c98633034201042e88ac1004202ec0db900b0326045c0548ccf03d625cc3a88003000a1d0c0248025163200b400a8135193a1ac406d833a8083330408b8aee806307bc0d180310176064c31981a116cd00f60d080e0806307bc0d181510062331401e804f013a00ac06440318056068c01e818f032a018c0a880311542306c2e88041022a40b457d8c4d01320864037404182a213043038087142d00c601e80e3031e0654031815100f6299401889b50be20104022902b14e100c601e8195031e018c2608031022a0b9c1808599087a0d341a4813e80f700f403d807d0ba225f203ec03d032a0544598407b807a063c0ca806302a201ec6178add0172067c0b3407b8ba200f4071818f032a018c0a88973000617c40a981bf159605442608607022a40540bc801d005e09e2031c20302a213043038ab3032200ac2e8897d12e62c2400181150be2029a01ec151040600f403187c51775018e01581510406068c03181f700fa17cc69a4063807a05440f381a30982181c03d806315420a9c60d8251047e021e22c836a80c7130409289bf01d900f60d181ef02a213040c18cc503ee07b404e85ed007a0794031802b0876021a0d1c1ef02a213040d181a7035a060c24e81ed151906b60158607085a1304229836b034e021c03d41a7834613042298151093a069c0c78ab7005e059a0d3c02b034605440f7849d01922a320d1c1ef040602ec0c981b7093a)) (q (ReplayFast.packedGroup 5 0x5b400580072046220c0028003002a01aa003c00100ba0014008804b0002165c00a81ff0b4206a45b689551b7602dc0588065002600140aa80010006165c00880f30186001c00a800b0baa02ac02682e88007001400a81ff00020554001819f019200341e481690dd2065c00787f2802b00140aa8015035202cc04282ce802b00d40004011834a0012001c005000205540048659005e01d400180a4801f0a94147826f1ea209ea006c0050002055406483e880170014008800f00b606a4000800d0b4a055400e85970922002c1858311011e2db406585b1002a06745dd4015800a06a41858b6d02aa063c5ac896505de0bd45a1801b159500460028001001a16940aa801d0336165c248830b0622023c06580bf036e0a144aa85b116960f2405b81d51cc6002c0098e73017a2dba006c01d000a05540d4830b033600042cb834f177d0016000800d0b4e001c1578379003a143c09c8005028a01840b0805f0709003600085a7055e000400e85970182021408e837e800b017401740018352059c00080111a0e03dc0068155000a0d1c7ec801d1a1600ac7d08cf9001200da008c00d0702001426e8856801b0cc4002c00d0dd200140df800102ce06a42d7855b0f7a1efc0bd8e1700d20f2c37a81a9002e2efc4b4812f00120254793813701262e9c24c8211023229641c581c5166d00360b3800d0352012c008896b002e2efc05d8009070a16640188107006e0322008c1bf0b5e1efc0d49076801b011c002c1a9037e16bc3e187d9000a1efc000816711160074036816b02fa05d432d8607001a04f40d486bf0dce02cc06e86c8801b181c0df85af0f7e385c0d486e91c761bd435f86c30db603640b88cf903b600240758ec719ed00160a0815b0265000e01d834c80030214019800101762efa000c011005a00cc0018bbf012a064c05f800d00320024002801504860ac40008c9b18b20bbc1768d57161a18b425a807080330044006802b1a8e00041354005800a096c0398035024100160028121002d00160038386800300040028b36802b048c1c38007049205cc08d40058066000c1678005000600cc5df819316b9001601081eb0eae1e1c3aa87710ea21d7c008802d0066000400182fd177e02540c980bf001a005404d800507920bf40458243003205ac1778b48803300ac3e987dd1b3638e43f785af05fe124419840058b9e00ac17e837304ea01e41e784890c5617940a6808b0faa1f7c12d82430f2a1dfc251840b000a0bac13e4015805635441328c29133e26845588c91003204cc3788021013600243e981eb1a661d443af84990f620e8c13a86290c5601446a7400d8022) (ReplayFast.packedGroup 2 0x140d48155000216840ff8015000600ac2cb80110096001c0048ccb13160242003c0050006004402580010b2e00ac00a81ff0b4206a40038ccb131636ec058800b0332009a005c005002a001c0ff8003005605b4005902315e2034444140078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24660 : (runProg 6 (evenMask 217) (s24660,get4 s24660 0) p24660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4465 u26 26) u63 63) u90 90) u127 127)
  have u81 := (R (R (R (R Z4466 u26 26) u63 63) u90 90) u127 127)
  have u33 := (R (R (R (R Z4467 u26 26) u63 63) u90 90) u127 127)
  have u97 := (R (R (R (R Z4468 u26 26) u63 63) u90 90) u127 127)
  have u23 := (R (R (R (R (R Z5520 u26 26) u63 63) u87 87) u90 90) u127 127)
  have u38 := (R (R (R (R (R Z5631 u26 26) u63 63) u90 90) u102 102) u127 127)
  have u60 := (R (R (R (R (R Z5651 u26 26) u63 63) u90 90) u124 124) u127 127)
  have u62 := (R (R (R (R (R Z5652 u26 26) u63 63) u90 90) u126 126) u127 127)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s24660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z960 u17 17),Z6824,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1625,Z7448,Z1625,Z1625⟩,(R u113 Z2614 113)⟩,⟨⟨Z182,(R (R Z5238 u26 26) u90 90),Z182,Z182⟩,⟨(R Z1093 u81 81),Z6969,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1888,Z7608,Z1888,Z1888⟩,(R Z2864 u64 64)⟩,⟨⟨Z366,(R (R Z5618 u26 26) u90 90),Z366,Z366⟩,⟨(R u23 Z1203 23),Z7160,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2101 u102 102),(R Z7762 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z594,Z6456,Z594,Z594⟩,⟨(R u60 Z1432 60),(R (R Z7354 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2316 109),Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4829 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R Z6877 u64 64),Z997,Z997⟩,⟨Z1669,Z7475,Z1669,Z1669⟩,Z2677⟩,⟨⟨(R u65 Z225 65),(R (R Z5340 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1109,Z7018,Z1109,Z1109⟩,⟨(R u38 Z1962 38),Z7643,(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2882⟩,⟨⟨Z398,(R (R Z5697 u63 63) u127 127),Z398,Z398⟩,⟨Z1240,(R (R Z7294 u16 16) u80 80),Z1240,Z1240⟩,⟨Z2204,(R Z7811 u64 64),Z2204,Z2204⟩,Z3375⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6687 u64 64),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1471,Z1471⟩,(R u109 (R u107 Z2409 107) 109),Z3684⟩⟩,⟨⟨⟨Z88,Z4921,Z88,Z88⟩,⟨Z1019,(R (R Z6917 u16 16) u80 80),Z1019,Z1019⟩,⟨(R Z1807 u33 33),(R Z7511 u64 64),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u62 (R u38 Z2742 38) 62)⟩,⟨⟨Z276,(R (R Z5389 u63 63) u127 127),Z276,Z276⟩,⟨Z1133,(R (R Z7056 u16 16) u80 80),Z1133,Z1133⟩,⟨Z2049,Z7667,Z2049,Z2049⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u78 Z486 78),(R (R Z5859 u63 63) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1296,(R (R Z7315 u16 16) u80 80),Z1296,Z1296⟩,⟨(R u107 Z2233 107),Z7837,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3437⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R (R Z6764 u16 16) u80 80),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1515,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1515,Z1515⟩,(R u113 Z2508 113),Z3760⟩⟩,⟨⟨⟨Z159,(R (R Z5020 u63 63) u127 127),Z159,Z159⟩,⟨Z1035,Z6937,Z1035,Z1035⟩,⟨Z1864,Z7572,Z1864,Z1864⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z335,(R (R Z5591 u26 26) u90 90),Z335,Z335⟩,⟨(R u23 Z1152 23),Z7083,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2068,(R Z7686 u64 64),Z2068,Z2068⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z6262 u16 16) u80 80),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1393,(R (R Z7333 u16 16) u80 80),Z1393,Z1393⟩,(R u43 Z2251 43),Z3528⟩,⟨⟨Z883,Z6783,Z883,Z883⟩,⟨(R u23 Z1577 23),Z7419,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2552 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u81 81) u87 87),Z6843,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7452 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u60 Z2636 60)⟩,⟨⟨Z187,(R (R Z5243 u26 26) u90 90),Z187,Z187⟩,⟨Z1097,Z6976,Z1097,Z1097⟩,⟨(R u45 (R u38 Z1898 38) 45),Z7618,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,Z2869⟩,⟨⟨(R Z377 u16 16),(R (R Z5632 u26 26) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1208 23),Z7167,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7767 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3317⟩,⟨⟨Z611,Z6460,Z611,Z611⟩,⟨Z1445,(R (R Z7359 u16 16) u80 80),Z1445,Z1445⟩,(R u109 Z2323 109),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4837 u26 26) u63 63) u90 90) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R Z6882 u64 64),Z1001,Z1001⟩,⟨(R Z1676 u80 80),(R Z7482 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,Z2681⟩,⟨⟨(R u65 Z232 65),(R (R Z5345 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1113,Z7024,Z1113,Z1113⟩,⟨(R (R u38 Z1969 38) u46 46),Z7650,(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,Z2888⟩,⟨⟨(R Z403 u80 80),(R (R Z5724 u63 63) u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1244,(R (R Z7299 u16 16) u80 80),Z1244,Z1244⟩,⟨(R u43 Z2213 43),(R Z7817 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3395⟩,⟨⟨(R u109 Z663 109),(R (R Z6715 u16 16) u80 80),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1493,(R (R Z7383 u16 16) u80 80),Z1493,Z1493⟩,(R (R Z2456 u46 46) u64 64),Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4939 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z6923 u16 16) u80 80),Z1023,Z1023⟩,⟨(R u107 Z1827 107),Z7531,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u62 (R u38 Z2754 38) 62)⟩,⟨⟨(R u78 Z287 78),(R (R Z5431 u26 26) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1138,(R (R Z7062 u16 16) u80 80),Z1138,Z1138⟩,⟨(R u38 Z2053 38),Z7673,(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z500,Z5992,Z500,Z500⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2239 107),Z7843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3463⟩,⟨⟨(R Z746 u16 16),(R (R Z6768 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 Z1523 62),Z7401,(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3764⟩⟩,⟨⟨⟨Z166,Z5036,Z166,Z166⟩,⟨Z1039,Z6944,Z1039,Z1039⟩,⟨Z1874,(R Z7577 u64 64),Z1874,Z1874⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z349 u87 87),(R (R Z5598 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1158 23),Z7101,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2081,(R Z7711 u64 64),Z2081,Z2081⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1401,(R (R Z7337 u16 16) u80 80),Z1401,Z1401⟩,(R u107 Z2272 107),Z3585⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z6790,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1584,Z7424,Z1584,Z1584⟩,(R u113 Z2556 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4790,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z6849,Z989,Z989⟩,⟨Z1653,(R Z7460 u64 64),Z1653,Z1653⟩,(R u60 Z2648 60)⟩,⟨⟨Z191,Z5270,Z191,Z191⟩,⟨Z1101,Z6980,Z1101,Z1101⟩,⟨(R (R Z1939 u97 97) u102 102),(R Z7626 u64 64),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,Z2874⟩,⟨⟨Z382,(R (R (R (R Z5642 u26 26) u63 63) u90 90) u127 127),Z382,Z382⟩,⟨Z1213,(R (R Z7175 u16 16) u80 80),Z1213,Z1213⟩,⟨(R Z2176 u46 46),(R Z7786 u64 64),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3337⟩,⟨⟨Z615,Z6480,Z615,Z615⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z7364 u16 16) u80 80),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u109 Z2327 109),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z6888,Z1005,Z1005⟩,⟨(R u38 Z1749 38),(R Z7488 u64 64),(R u38 Z1749 38),(R u38 Z1749 38)⟩,(R u113 Z2713 113)⟩,⟨⟨Z244,(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),Z244,Z244⟩,⟨Z1122,(R Z7030 u64 64),Z1122,Z1122⟩,⟨Z2023,Z7654,Z2023,Z2023⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z434 65),(R (R Z5760 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1248 u87 87),(R (R Z7303 u16 16) u80 80),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2224 43),Z7825,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3413⟩,⟨⟨(R u78 Z705 78),Z6724,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1499,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1499,Z1499⟩,Z2478,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4981 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,(R (R Z6927 u16 16) u80 80),Z1027,Z1027⟩,⟨Z1847,Z7552,Z1847,Z1847⟩,(R Z2782 u126 126)⟩,⟨⟨(R u23 Z308 23),(R (R Z5437 u26 26) u90 90),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1143,Z7068,Z1143,Z1143⟩,⟨(R u38 Z2060 38),(R Z7677 u64 64),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u43 Z519 43),(R (R Z6242 u16 16) u80 80),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1383,(R (R Z7323 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u43 Z2243 43),(R Z7848 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3488⟩,⟨⟨Z750,(R (R Z6773 u16 16) u80 80),Z750,Z750⟩,⟨Z1547,Z7407,Z1547,Z1547⟩,(R u49 Z2526 49),Z3823⟩⟩,⟨⟨⟨Z174,(R (R Z5053 u63 63) u127 127),Z174,Z174⟩,⟨(R u23 Z1044 23),Z6955,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1880,Z7592,Z1880,Z1880⟩,Z2844⟩,⟨⟨Z353,(R (R Z5604 u26 26) u90 90),Z353,Z353⟩,⟨(R u23 Z1162 23),Z7112,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2085,Z7743,Z2085,Z2085⟩,(R u62 Z3165 62)⟩,⟨⟨Z579,Z6304,Z579,Z579⟩,⟨Z1411,(R (R Z7341 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2306 45),Z3602⟩,⟨⟨Z925,Z6801,Z925,Z925⟩,⟨Z1601,Z7429,Z1601,Z1601⟩,(R u49 Z2576 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4812 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z6869,Z993,Z993⟩,⟨Z1660,Z7469,Z1660,Z1660⟩,Z2670⟩,⟨⟨(R u1 Z195 1),(R (R Z5302 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z6997,Z1105,Z1105⟩,⟨(R u38 Z1950 38),(R Z7631 u64 64),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2878⟩,⟨⟨Z389,(R (R Z5662 u63 63) u127 127),Z389,Z389⟩,⟨Z1220,Z7232,Z1220,Z1220⟩,⟨Z2197,(R Z7793 u64 64),Z2197,Z2197⟩,Z3353⟩,⟨⟨(R u45 Z634 45),Z6588,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z7369 u16 16) u64 64) u80 80),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u109 (R u78 Z2362 78) 109),Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z6897,Z1009,Z1009⟩,⟨(R (R Z1779 u97 97) u102 102),Z7503,(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u38 Z260 38),Z5373,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1127,(R Z7035 u64 64),Z1127,Z1127⟩,⟨Z2044,(R Z7659 u64 64),Z2044,Z2044⟩,(R u113 Z2930 113)⟩,⟨⟨Z459,(R (R Z5806 u63 63) u127 127),Z459,Z459⟩,⟨Z1254,(R (R Z7308 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u107 Z2228 107),(R Z7831 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨(R u78 Z717 78),(R (R Z6732 u16 16) u80 80),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1506,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1506,Z1506⟩,(R Z2486 u80 80),Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4987 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1031,Z1031⟩,⟨Z1856,(R Z7566 u64 64),Z1856,Z1856⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨Z328,Z5477,Z328,Z328⟩,⟨Z1147,Z7076,Z1147,Z1147⟩,⟨(R u38 Z2064 38),(R Z7681 u64 64),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u43 Z531 43),(R (R Z6250 u16 16) u80 80),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1389,(R (R Z7328 u16 16) u80 80),Z1389,Z1389⟩,(R u43 Z2247 43),Z3496⟩,⟨⟨(R Z773 u80 80),(R (R Z6777 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z7413,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u49 Z2532 49),Z3829⟩⟩,⟨⟨⟨Z178,(R (R Z5207 u63 63) u127 127),Z178,Z178⟩,⟨Z1077,Z6965,Z1077,Z1077⟩,⟨Z1884,Z7599,Z1884,Z1884⟩,Z2852⟩,⟨⟨Z359,(R (R Z5611 u26 26) u90 90),Z359,Z359⟩,⟨(R u23 Z1167 23),Z7153,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2095,(R Z7758 u64 64),Z2095,Z2095⟩,(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩,⟨⟨Z589,Z6336,Z589,Z589⟩,⟨Z1421,(R (R Z7349 u16 16) u80 80),Z1421,Z1421⟩,(R (R u45 Z2312 45) u46 46),Z3616⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z6813,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z7433 u64 64),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2602 113),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4738 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z6828 u64 64),Z970,Z970⟩,⟨Z1636,Z7449,Z1636,Z1636⟩,(R u113 Z2616 113)⟩,⟨⟨Z184,(R (R Z5240 u26 26) u90 90),Z184,Z184⟩,⟨(R (R Z1094 u81 81) u87 87),(R Z6970 u64 64),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1889,(R Z7611 u64 64),Z1889,Z1889⟩,(R Z2866 u64 64)⟩,⟨⟨Z369,(R (R Z5619 u26 26) u90 90),Z369,Z369⟩,⟨(R u23 Z1204 23),Z7163,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7763,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z599,Z6457,Z599,Z599⟩,⟨(R u60 Z1433 60),(R (R Z7356 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2317 109),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4832 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z6878,Z998,Z998⟩,⟨(R Z1672 u80 80),Z7476,(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5341 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1110,(R Z7021 u64 64),Z1110,Z1110⟩,⟨(R (R u38 Z1964 38) u46 46),Z7644,(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,Z2883⟩,⟨⟨(R Z400 u80 80),(R (R Z5701 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1241,(R (R Z7295 u16 16) u80 80),Z1241,Z1241⟩,⟨Z2205,Z7813,Z2205,Z2205⟩,Z3378⟩,⟨⟨(R u109 Z657 109),(R Z6700 u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1474,(R (R Z7379 u16 16) u80 80),Z1474,Z1474⟩,(R u109 (R u107 Z2419 107) 109),Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4928,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1020,(R (R Z6918 u16 16) u80 80),Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z7526,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u62 (R u38 Z2748 38) 62)⟩,⟨⟨(R u78 Z281 78),(R (R Z5402 u63 63) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1134,(R (R Z7057 u16 16) u80 80),Z1134,Z1134⟩,⟨(R u38 Z2050 38),Z7668,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u78 Z492 78),Z5972,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z7316 u16 16) u80 80),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2234 107),(R Z7839 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3439⟩,⟨⟨(R u78 Z722 78),(R (R Z6765 u16 16) u80 80),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1516,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1516,Z1516⟩,(R u113 Z2511 113),Z3761⟩⟩,⟨⟨⟨Z160,Z5022,Z160,Z160⟩,⟨Z1036,Z6941,Z1036,Z1036⟩,⟨Z1869,Z7573,Z1869,Z1869⟩,(R Z2836 u87 87)⟩,⟨⟨Z341,(R (R Z5592 u26 26) u90 90),Z341,Z341⟩,⟨(R u23 Z1154 23),Z7086,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2069,(R Z7687 u64 64),Z2069,Z2069⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z6264 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,(R (R Z7334 u16 16) u80 80),Z1394,Z1394⟩,(R u60 (R u43 Z2252 43) 60),Z3553⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z6784,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1578,Z7421,Z1578,Z1578⟩,(R u113 Z2553 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4783 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z985 u81 81) u87 87),Z6844,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7455,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u60 Z2645 60)⟩,⟨⟨Z188,(R (R (R (R Z5246 u26 26) u63 63) u90 90) u127 127),Z188,Z188⟩,⟨Z1098,Z6977,Z1098,Z1098⟩,⟨(R u109 Z1930 109),Z7620,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2870⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z5637 u26 26) u63 63) u90 90) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1209 23),(R Z7169 u64 64),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7768 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3323⟩,⟨⟨(R Z612 u80 80),Z6470,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,(R (R Z7360 u16 16) u80 80),Z1447,Z1447⟩,(R u109 Z2324 109),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4848 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R Z6883 u64 64),Z1002,Z1002⟩,⟨(R Z1677 u80 80),Z7483,(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z233 65),(R (R Z5346 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z7026 u64 64),Z1114,Z1114⟩,⟨Z2006,(R Z7651 u64 64),Z2006,Z2006⟩,Z2889⟩,⟨⟨(R Z404 u80 80),(R (R Z5742 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1245,(R (R Z7300 u16 16) u80 80),Z1245,Z1245⟩,⟨(R u43 Z2214 43),Z7819,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3397⟩,⟨⟨(R u109 Z664 109),Z6717,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1494,(R (R Z7384 u16 16) u80 80),Z1494,Z1494⟩,(R (R Z2457 u16 16) u46 46),Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4953 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,(R (R Z6924 u16 16) u80 80),Z1024,Z1024⟩,⟨(R u107 Z1828 107),Z7541,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2764⟩,⟨⟨(R u78 Z290 78),(R (R Z5432 u26 26) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1139,(R (R Z7064 u16 16) u80 80),Z1139,Z1139⟩,⟨Z2055,Z7674,Z2055,Z2055⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u78 Z503 78),Z6110,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1306 u81 81),(R (R Z7320 u16 16) u80 80),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u107 Z2240 107),Z7844,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3464⟩,⟨⟨(R Z747 u16 16),(R (R Z6769 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 Z1528 62),Z7402,(R u62 Z1528 62),(R u62 Z1528 62)⟩,Z2522,Z3765⟩⟩,⟨⟨⟨Z167,(R (R Z5041 u63 63) u127 127),Z167,Z167⟩,⟨Z1040,(R Z6945 u64 64),Z1040,Z1040⟩,⟨Z1875,Z7584,Z1875,Z1875⟩,Z2840⟩,⟨⟨(R Z350 u87 87),(R (R Z5599 u26 26) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1159 23),Z7102,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2082,(R Z7722 u64 64),Z2082,Z2082⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,(R (R Z7338 u16 16) u80 80),Z1407,Z1407⟩,(R u107 Z2273 107),Z3589⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R Z6792 u64 64),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u23 Z1586 23),Z7425,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2557 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,Z6851,Z990,Z990⟩,⟨Z1655,Z7462,Z1655,Z1655⟩,Z2651⟩,⟨⟨Z192,(R (R Z5276 u63 63) u127 127),Z192,Z192⟩,⟨Z1102,(R Z6981 u64 64),Z1102,Z1102⟩,⟨(R u38 Z1944 38),Z7627,(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2875⟩,⟨⟨Z383,(R (R Z5643 u26 26) u90 90),Z383,Z383⟩,⟨Z1215,(R (R Z7176 u16 16) u80 80),Z1215,Z1215⟩,⟨(R Z2177 u46 46),Z7787,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3339⟩,⟨⟨(R Z616 u80 80),(R Z6530 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z7365 u16 16) u80 80),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u109 Z2328 109),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4871,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,Z6889,Z1006,Z1006⟩,⟨(R Z1755 u33 33),Z7489,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2714 113)⟩,⟨⟨Z247,(R (R Z5362 u63 63) u127 127),Z247,Z247⟩,⟨Z1123,Z7031,Z1123,Z1123⟩,⟨Z2026,Z7655,Z2026,Z2026⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z5773 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1249 u87 87),(R (R Z7304 u16 16) u80 80),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2225 43),(R Z7826 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3417⟩,⟨⟨(R u78 Z714 78),Z6726,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1500,(R (R Z7388 u16 16) u80 80),Z1500,Z1500⟩,(R Z2483 u80 80),Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4982 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,(R (R Z6928 u16 16) u80 80),Z1028,Z1028⟩,⟨Z1849,Z7557,Z1849,Z1849⟩,(R Z2783 u102 102)⟩,⟨⟨Z309,(R (R Z5439 u26 26) u90 90),Z309,Z309⟩,⟨Z1144,Z7070,Z1144,Z1144⟩,⟨(R u38 Z2061 38),Z7678,(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z522 43),(R (R Z6244 u16 16) u80 80),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R (R Z7324 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u43 Z2244 43),(R Z7850 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3491⟩,⟨⟨Z764,(R (R Z6774 u16 16) u80 80),Z764,Z764⟩,⟨(R u78 Z1548 78),Z7408,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2529 49),Z3826⟩⟩,⟨⟨⟨Z175,(R (R Z5195 u26 26) u90 90),Z175,Z175⟩,⟨Z1051,Z6959,Z1051,Z1051⟩,⟨Z1881,Z7593,Z1881,Z1881⟩,Z2846⟩,⟨⟨Z354,(R (R (R (R Z5607 u26 26) u63 63) u90 90) u127 127),Z354,Z354⟩,⟨(R u23 Z1163 23),Z7113,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2092,Z7744,Z2092,Z2092⟩,(R u62 Z3176 62)⟩,⟨⟨(R Z586 u16 16),Z6312,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1413,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1413,Z1413⟩,(R u45 Z2309 45),Z3613⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z6802,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1604,Z7430,Z1604,Z1604⟩,(R u49 Z2579 49),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4826 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R Z6873 u64 64),Z994,Z994⟩,⟨Z1662,Z7470,Z1662,Z1662⟩,Z2673⟩,⟨⟨(R u1 Z200 1),(R (R Z5306 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1106,Z7004,Z1106,Z1106⟩,⟨(R u38 Z1955 38),(R Z7632 u64 64),(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2879⟩,⟨⟨Z391,(R (R Z5671 u63 63) u127 127),Z391,Z391⟩,⟨Z1221,(R Z7237 u64 64),Z1221,Z1221⟩,⟨Z2201,(R Z7795 u64 64),Z2201,Z2201⟩,Z3357⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6673,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R (R Z7372 u16 16) u80 80),Z1466,Z1466⟩,(R u45 (R u43 Z2383 43) 45),Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,Z6898,Z1016,Z1016⟩,⟨(R (R Z1780 u97 97) u102 102),Z7506,(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u38 Z263 38),(R (R Z5381 u63 63) u127 127),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1128,(R Z7036 u64 64),Z1128,Z1128⟩,⟨Z2046,Z7663,Z2046,Z2046⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5807,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R Z7310 u16 16) u80 80),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R u107 Z2229 107),Z7833,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3433⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z6736,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1507,(R (R Z7392 u16 16) u80 80),Z1507,Z1507⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3756⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4990 u26 26) u63 63) u90 90) u127 127),Z139,Z139⟩,⟨Z1032,Z6933,Z1032,Z1032⟩,⟨Z1858,Z7568,Z1858,Z1858⟩,Z2787⟩,⟨⟨Z330,(R (R Z5498 u63 63) u127 127),Z330,Z330⟩,⟨(R u23 Z1149 23),Z7077,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u38 Z2065 38),Z7682,(R u38 Z2065 38),(R u38 Z2065 38)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u107 Z542 107),(R (R Z6252 u16 16) u80 80),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1390,(R (R Z7330 u16 16) u80 80),Z1390,Z1390⟩,(R u60 (R u43 Z2248 43) 60),Z3498⟩,⟨⟨(R Z774 u80 80),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,Z7414,Z1572,Z1572⟩,(R u113 Z2549 113),Z3830⟩⟩,⟨⟨⟨Z179,(R (R Z5235 u26 26) u90 90),Z179,Z179⟩,⟨(R (R Z1089 u81 81) u87 87),Z6966,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1885,Z7600,Z1885,Z1885⟩,Z2853⟩,⟨⟨Z360,(R (R Z5612 u26 26) u90 90),Z360,Z360⟩,⟨(R u23 Z1168 23),Z7154,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2096 u102 102),Z7759,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩,⟨⟨(R Z590 u16 16),Z6338,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1422 60),(R (R Z7351 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2313 109),Z3617⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z6819,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R Z1622 u87 87) u127 127),Z7444,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2603 113),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4750 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,Z6839,Z972,Z972⟩,⟨(R Z1647 u64 64),Z7450,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2617 113)⟩,⟨⟨Z185,(R (R Z5241 u26 26) u90 90),Z185,Z185⟩,⟨Z1095,Z6972,Z1095,Z1095⟩,⟨Z1890,Z7612,Z1890,Z1890⟩,Z2867⟩,⟨⟨Z372,(R (R Z5621 u26 26) u90 90),Z372,Z372⟩,⟨(R u23 Z1205 23),Z7164,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7764,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z605,Z6458,Z605,Z605⟩,⟨(R Z1434 u26 26),(R (R Z7357 u16 16) u80 80),(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u109 Z2320 109),Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4833 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z6879,Z999,Z999⟩,⟨(R Z1674 u80 80),Z7479,(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5342 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1111,Z7022,Z1111,Z1111⟩,⟨(R (R u38 Z1965 38) u46 46),Z7647,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,Z2884⟩,⟨⟨(R Z401 u80 80),(R (R Z5704 u63 63) u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1242,(R (R Z7297 u16 16) u80 80),Z1242,Z1242⟩,⟨Z2206,(R Z7814 u64 64),Z2206,Z2206⟩,Z3380⟩,⟨⟨(R u109 Z659 109),(R Z6712 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R (R Z7381 u16 16) u80 80),Z1477,Z1477⟩,(R u109 (R u107 Z2421 107) 109),Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4930,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,(R (R Z6919 u16 16) u80 80),Z1021,Z1021⟩,⟨(R u107 Z1818 107),Z7529,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u62 Z2749 62)⟩,⟨⟨(R u78 Z284 78),(R (R Z5407 u63 63) u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1135,(R (R Z7059 u16 16) u80 80),Z1135,Z1135⟩,⟨(R u38 Z2051 38),Z7669,(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u78 Z496 78),Z5976,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z7317 u16 16) u80 80),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2237 107),(R Z7841 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3460⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R (R Z6766 u16 16) u80 80),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1517,Z7398,Z1517,Z1517⟩,(R u113 Z2512 113),Z3762⟩⟩,⟨⟨⟨Z161,Z5023,Z161,Z161⟩,⟨Z1037,Z6942,Z1037,Z1037⟩,⟨Z1870,Z7574,Z1870,Z1870⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z344,(R (R Z5594 u26 26) u90 90),Z344,Z344⟩,⟨(R u23 Z1155 23),Z7095,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2074,Z7701,Z2074,Z2074⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z6278 u16 16) u80 80),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,(R (R Z7335 u16 16) u80 80),Z1395,Z1395⟩,(R u107 Z2269 107),Z3572⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z6788,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R u23 Z1580 23),(R Z7422 u64 64),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2554 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4786 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),Z6846,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1651 u16 16) u64 64),Z7456,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u60 Z2646 60)⟩,⟨⟨Z189,(R (R Z5257 u63 63) u127 127),Z189,Z189⟩,⟨Z1099,Z6978,Z1099,Z1099⟩,⟨(R u109 Z1931 109),(R Z7622 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2871⟩,⟨⟨(R Z379 u16 16),(R (R Z5638 u26 26) u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1210 23),(R Z7172 u64 64),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2155,Z7772,Z2155,Z2155⟩,Z3326⟩,⟨⟨(R Z613 u80 80),Z6476,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1456,Z1456⟩,(R u109 Z2325 109),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4858 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R (R Z6885 u16 16) u80 80),Z1003,Z1003⟩,⟨Z1731,Z7484,Z1731,Z1731⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z5347 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1115,Z7027,Z1115,Z1115⟩,⟨Z2018,Z7652,Z2018,Z2018⟩,Z2890⟩,⟨⟨(R Z405 u80 80),(R (R Z5749 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1246,(R (R Z7301 u16 16) u80 80),Z1246,Z1246⟩,⟨(R u43 Z2222 43),(R Z7822 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3399⟩,⟨⟨(R u78 Z702 78),Z6719,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1496,(R (R Z7385 u16 16) u80 80),Z1496,Z1496⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4979 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z6925 u16 16) u80 80),Z1025,Z1025⟩,⟨(R Z1833 u97 97),Z7548,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2773⟩,⟨⟨(R Z296 u102 102),(R (R Z5433 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1140,(R (R Z7065 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2057,Z7675,Z2057,Z2057⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z509 u90 90),(R (R Z6234 u16 16) u80 80),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1360,(R (R Z7321 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u107 Z2241 107),(R Z7845 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3465⟩,⟨⟨(R Z748 u16 16),(R (R Z6770 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 Z1534 62),Z7405,(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u49 Z2523 49),Z3773⟩⟩,⟨⟨⟨Z172,Z5042,Z172,Z172⟩,⟨Z1041,Z6947,Z1041,Z1041⟩,⟨Z1876,(R Z7587 u64 64),Z1876,Z1876⟩,Z2841⟩,⟨⟨(R Z351 u87 87),(R (R Z5602 u26 26) u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1160 23),Z7103,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2083,Z7736,Z2083,Z2083⟩,(R u109 Z3151 109)⟩,⟨⟨Z559,Z6296,Z559,Z559⟩,⟨Z1408,(R (R Z7339 u16 16) u80 80),Z1408,Z1408⟩,(R u107 Z2275 107),Z3596⟩,⟨⟨Z921,Z6794,Z921,Z921⟩,⟨(R u23 Z1589 23),Z7427,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2558 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4798 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z991,(R Z6855 u64 64),Z991,Z991⟩,⟨Z1656,Z7465,Z1656,Z1656⟩,Z2664⟩,⟨⟨Z193,(R (R Z5284 u63 63) u127 127),Z193,Z193⟩,⟨Z1103,Z6993,Z1103,Z1103⟩,⟨(R u38 Z1946 38),Z7628,(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z2876⟩,⟨⟨Z385,(R (R (R (R Z5646 u26 26) u63 63) u90 90) u127 127),Z385,Z385⟩,⟨Z1217,(R (R Z7184 u16 16) u80 80),Z1217,Z1217⟩,⟨(R Z2178 u46 46),(R Z7790 u64 64),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3351⟩,⟨⟨(R Z617 u80 80),Z6552,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z7366 u16 16) u80 80),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u109 Z2356 109),Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4872,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1007,Z6895,Z1007,Z1007⟩,⟨Z1771,Z7492,Z1771,Z1771⟩,(R u113 Z2718 113)⟩,⟨⟨(R u38 Z251 38),Z5367,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1124,Z7032,Z1124,Z1124⟩,⟨Z2032,Z7656,Z2032,Z2032⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z440 65),Z5797,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1250 u87 87),(R (R Z7305 u16 16) u80 80),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2226 107),Z7827,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3418⟩,⟨⟨(R u78 Z715 78),Z6727,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1501,(R (R Z7389 u16 16) u80 80),Z1501,Z1501⟩,(R Z2484 u80 80),Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4985 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,(R (R Z6929 u16 16) u80 80),Z1029,Z1029⟩,⟨Z1850,Z7558,Z1850,Z1850⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨(R u23 Z310 23),(R (R (R (R Z5442 u26 26) u63 63) u90 90) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1145,Z7072,Z1145,Z1145⟩,⟨(R u38 Z2062 38),Z7679,(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z525 43),(R (R Z6246 u16 16) u80 80),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1387,(R (R Z7325 u16 16) u80 80),Z1387,Z1387⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7851 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3493⟩,⟨⟨Z767,(R (R Z6775 u16 16) u80 80),Z767,Z767⟩,⟨(R u78 Z1553 78),(R Z7410 u64 64),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2530 49),Z3827⟩⟩,⟨⟨⟨Z176,Z5199,Z176,Z176⟩,⟨(R Z1067 u17 17),Z6961,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1882,(R Z7596 u64 64),Z1882,Z1882⟩,Z2847⟩,⟨⟨Z356,(R (R Z5608 u26 26) u90 90),Z356,Z356⟩,⟨(R u23 Z1164 23),(R Z7117 u64 64),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2093,Z7749,Z2093,Z2093⟩,(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨(R Z587 u16 16),Z6316,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,(R (R Z7344 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2310 45),Z3614⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z6803,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1610,Z7431,Z1610,Z1610⟩,(R u49 Z2588 49),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4827 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,Z6874,Z995,Z995⟩,⟨Z1664,Z7471,Z1664,Z1664⟩,(R Z2675 u124 124)⟩,⟨⟨(R u1 Z206 1),(R (R Z5309 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1107,Z7005,Z1107,Z1107⟩,⟨(R u38 Z1956 38),Z7637,(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2880⟩,⟨⟨Z392,(R (R Z5679 u63 63) u127 127),Z392,Z392⟩,⟨Z1238,Z7283,Z1238,Z1238⟩,⟨Z2202,Z7803,Z2202,Z2202⟩,Z3372⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6674,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R Z7373 u16 16) u80 80),Z1467,Z1467⟩,(R u45 (R u43 Z2393 43) 45),Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4893 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,(R Z6900 u64 64),Z1017,Z1017⟩,⟨(R (R Z1782 u97 97) u102 102),Z7507,(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z268 u14 14),Z5383,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1131,(R (R Z7053 u16 16) u80 80),Z1131,Z1131⟩,⟨Z2047,Z7665,Z2047,Z2047⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5813 u63 63) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1292,(R (R Z7311 u16 16) u80 80),Z1292,Z1292⟩,⟨(R u107 Z2230 107),Z7834,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z6743,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1513,(R (R Z7393 u16 16) u80 80),Z1513,Z1513⟩,(R u113 Z2506 113),Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z5001 u63 63) u127 127),Z141,Z141⟩,⟨Z1033,Z6934,Z1033,Z1033⟩,⟨Z1862,Z7569,Z1862,Z1862⟩,(R u23 Z2797 23)⟩,⟨⟨Z331,(R (R Z5587 u26 26) u90 90),Z331,Z331⟩,⟨(R u23 Z1150 23),Z7078,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2066,Z7683,Z2066,Z2066⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z6258 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1391,Z1391⟩,(R u43 Z2249 43),Z3503⟩,⟨⟨(R Z775 u80 80),Z6779,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u23 Z1574 23),Z7417,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2550 113),Z3831⟩⟩,⟨⟨⟨Z180,(R (R Z5236 u26 26) u90 90),Z180,Z180⟩,⟨(R (R Z1090 u81 81) u87 87),Z6967,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1886,Z7601,Z1886,Z1886⟩,Z2856⟩,⟨⟨Z363,(R (R Z5613 u26 26) u90 90),Z363,Z363⟩,⟨Z1201,Z7158,Z1201,Z1201⟩,⟨(R Z2098 u102 102),Z7760,(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z3310⟩,⟨⟨(R Z591 u16 16),Z6356,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1423 60),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2314 109),Z3618⟩,⟨⟨Z936,Z6822,Z936,Z936⟩,⟨(R (R Z1623 u87 87) u127 127),Z7445,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2604 113),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4771 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z983 u81 81) u87 87),Z6840,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7451,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2628⟩,⟨⟨Z186,(R (R Z5242 u26 26) u90 90),Z186,Z186⟩,⟨Z1096,Z6973,Z1096,Z1096⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7613,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2868⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z5624 u26 26) u63 63) u90 90) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1207 23),(R Z7166 u64 64),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7765 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z607,Z6459,Z607,Z607⟩,⟨Z1444,(R (R Z7358 u16 16) u80 80),Z1444,Z1444⟩,(R u109 Z2321 109),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4834 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R Z6880 u64 64),Z1000,Z1000⟩,⟨(R Z1675 u80 80),Z7480,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z231 65),(R (R Z5343 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1112,Z7023,Z1112,Z1112⟩,⟨(R (R u38 Z1967 38) u46 46),Z7648,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,Z2886⟩,⟨⟨Z402,(R (R Z5716 u63 63) u127 127),Z402,Z402⟩,⟨Z1243,(R (R Z7298 u16 16) u80 80),Z1243,Z1243⟩,⟨(R u43 Z2210 43),(R Z7816 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3394⟩,⟨⟨(R u109 Z660 109),Z6713,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1490,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1490,Z1490⟩,Z2435,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4936 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1022,(R (R Z6920 u16 16) u80 80),Z1022,Z1022⟩,⟨(R u107 Z1819 107),(R Z7530 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u38 Z2750 38)⟩,⟨⟨Z285,(R (R Z5414 u63 63) u127 127),Z285,Z285⟩,⟨Z1137,(R (R Z7060 u16 16) u80 80),Z1137,Z1137⟩,⟨(R u38 Z2052 38),(R Z7672 u64 64),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 Z498 78),Z5984,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z7318 u16 16) u80 80),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2238 107),(R Z7842 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3462⟩,⟨⟨Z724,(R (R Z6767 u16 16) u80 80),Z724,Z724⟩,⟨Z1519,Z7399,Z1519,Z1519⟩,(R u113 Z2515 113),Z3763⟩⟩,⟨⟨⟨Z164,(R (R Z5028 u63 63) u127 127),Z164,Z164⟩,⟨Z1038,Z6943,Z1038,Z1038⟩,⟨Z1873,Z7576,Z1873,Z1873⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R Z347 u87 87),(R (R (R (R Z5597 u26 26) u63 63) u90 90) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1157 23),Z7098,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2080,Z7708,Z2080,Z2080⟩,Z3105⟩,⟨⟨(R u107 Z556 107),(R (R Z6280 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R (R Z7336 u16 16) u80 80),Z1397,Z1397⟩,(R u107 Z2270 107),Z3578⟩,⟨⟨(R Z906 u17 17),Z6789,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u23 Z1583 23),Z7423,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2555 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z6847 u64 64),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1652,Z7457,Z1652,Z1652⟩,Z2647⟩,⟨⟨Z190,Z5263,Z190,Z190⟩,⟨Z1100,Z6979,Z1100,Z1100⟩,⟨(R u109 Z1936 109),Z7623,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2872⟩,⟨⟨Z380,(R (R Z5639 u26 26) u90 90),Z380,Z380⟩,⟨(R u23 Z1211 23),(R (R Z7173 u16 16) u80 80),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2175,Z7782,Z2175,Z2175⟩,Z3335⟩,⟨⟨(R Z614 u80 80),Z6478,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),(R (R Z7362 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u109 Z2326 109),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,Z6886,Z1004,Z1004⟩,⟨(R u38 Z1742 38),(R Z7485 u64 64),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z5348 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1116,Z7028,Z1116,Z1116⟩,⟨Z2020,Z7653,Z2020,Z2020⟩,Z2892⟩,⟨⟨(R u1 Z414 1),Z5754,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1247,(R (R Z7302 u16 16) u80 80),Z1247,Z1247⟩,⟨(R u43 Z2223 43),Z7823,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3412⟩,⟨⟨(R u78 Z703 78),Z6721,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1497,(R (R Z7386 u16 16) u80 80),Z1497,Z1497⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4980 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,(R (R Z6926 u16 16) u80 80),Z1026,Z1026⟩,⟨Z1837,(R Z7551 u64 64),Z1837,Z1837⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨Z300,(R (R Z5434 u26 26) u90 90),Z300,Z300⟩,⟨Z1142,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1142,Z1142⟩,⟨Z2058,Z7676,Z2058,Z2058⟩,Z2999⟩,⟨⟨Z512,(R (R Z6236 u16 16) u80 80),Z512,Z512⟩,⟨Z1365,(R (R Z7322 u16 16) u80 80),Z1365,Z1365⟩,⟨Z2242,(R Z7847 u64 64),Z2242,Z2242⟩,Z3467⟩,⟨⟨(R Z749 u16 16),(R (R Z6771 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),Z7406,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u49 Z2524 49),Z3800⟩⟩,⟨⟨⟨Z173,(R (R Z5046 u63 63) u127 127),Z173,Z173⟩,⟨Z1042,Z6954,Z1042,Z1042⟩,⟨Z1879,Z7588,Z1879,Z1879⟩,Z2843⟩,⟨⟨(R Z352 u87 87),(R (R Z5603 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1161 23),Z7111,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2084,Z7739,Z2084,Z2084⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z565,Z6302,Z565,Z565⟩,⟨Z1410,(R (R Z7340 u16 16) u80 80),Z1410,Z1410⟩,(R u107 Z2277 107),Z3601⟩,⟨⟨Z922,Z6796,Z922,Z922⟩,⟨Z1599,Z7428,Z1599,Z1599⟩,Z2574,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z6865,Z992,Z992⟩,⟨Z1658,Z7468,Z1658,Z1658⟩,Z2666⟩,⟨⟨Z194,Z5298,Z194,Z194⟩,⟨Z1104,Z6996,Z1104,Z1104⟩,⟨(R u38 Z1949 38),(R Z7629 u64 64),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2877⟩,⟨⟨Z386,(R (R (R (R Z5649 u26 26) u63 63) u90 90) u127 127),Z386,Z386⟩,⟨Z1218,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1218,Z1218⟩,⟨Z2196,Z7791,Z2196,Z2196⟩,Z3352⟩,⟨⟨Z618,Z6586,Z618,Z618⟩,⟨(R Z1464 u124 124),(R (R Z7368 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 (R u78 Z2359 78) 109),Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4875 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,Z6896,Z1008,Z1008⟩,⟨Z1772,Z7502,Z1772,Z1772⟩,(R u113 Z2719 113)⟩,⟨⟨(R u38 Z257 38),(R (R Z5372 u63 63) u127 127),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1125,(R Z7033 u64 64),Z1125,Z1125⟩,⟨Z2043,Z7658,Z2043,Z2043⟩,(R u113 Z2928 113)⟩,⟨⟨Z455,Z5798,Z455,Z455⟩,⟨(R Z1252 u87 87),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2227 107),(R Z7829 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3420⟩,⟨⟨(R u78 Z716 78),(R Z6730 u64 64),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1503,(R (R Z7390 u16 16) u80 80),Z1503,Z1503⟩,(R Z2485 u80 80),Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4986 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,(R (R Z6930 u16 16) u80 80),Z1030,Z1030⟩,⟨Z1853,(R Z7560 u64 64),Z1853,Z1853⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R u23 Z320 23),(R (R Z5453 u63 63) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1146,Z7074,Z1146,Z1146⟩,⟨(R u38 Z2063 38),Z7680,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u43 Z530 43),(R (R Z6248 u16 16) u80 80),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1388,(R (R Z7327 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u43 Z2246 43),(R Z7852 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3495⟩,⟨⟨(R Z772 u80 80),(R (R Z6776 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u78 Z1559 78),Z7411,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u49 Z2531 49),Z3828⟩⟩,⟨⟨⟨Z177,Z5203,Z177,Z177⟩,⟨Z1076,Z6962,Z1076,Z1076⟩,⟨Z1883,Z7597,Z1883,Z1883⟩,Z2850⟩,⟨⟨Z357,(R (R Z5610 u26 26) u90 90),Z357,Z357⟩,⟨(R u23 Z1165 23),Z7137,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2094,(R Z7753 u64 64),Z2094,Z2094⟩,(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩,⟨⟨(R Z588 u16 16),Z6332,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z7345 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2311 45),Z3615⟩,⟨⟨(R Z932 u81 81),(R Z6805 u64 64),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1619 u87 87),Z7432,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2591 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4828 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z996,Z6875,Z996,Z996⟩,⟨Z1666,Z7474,Z1666,Z1666⟩,(R Z2676 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5314 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,(R Z7008 u64 64),Z1108,Z1108⟩,⟨(R u38 Z1959 38),Z7641,(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2881⟩,⟨⟨Z395,(R (R Z5692 u63 63) u127 127),Z395,Z395⟩,⟨Z1239,(R (R Z7293 u16 16) u80 80),Z1239,Z1239⟩,⟨Z2203,Z7808,Z2203,Z2203⟩,Z3373⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6685 u64 64),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R (R Z7375 u16 16) u80 80),Z1468,Z1468⟩,(R u45 (R u43 Z2395 43) 45),Z3683⟩⟩,⟨⟨⟨Z87,Z4894,Z87,Z87⟩,⟨Z1018,(R (R Z6901 u16 16) u80 80),Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z7509,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2734⟩,⟨⟨(R u78 Z275 78),Z5384,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1132,(R (R Z7054 u16 16) u80 80),Z1132,Z1132⟩,⟨Z2048,(R Z7666 u64 64),Z2048,Z2048⟩,Z2946⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5843,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1293,(R (R Z7314 u16 16) u80 80),Z1293,Z1293⟩,⟨(R u107 Z2232 107),(R Z7836 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3436⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z6747 u64 64),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1514,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1514,Z1514⟩,(R u113 Z2507 113),Z3759⟩⟩,⟨⟨⟨Z158,(R (R Z5011 u63 63) u127 127),Z158,Z158⟩,⟨Z1034,Z6936,Z1034,Z1034⟩,⟨Z1863,Z7570,Z1863,Z1863⟩,(R Z2834 u127 127)⟩,⟨⟨Z333,(R (R Z5588 u26 26) u90 90),Z333,Z333⟩,⟨(R u23 Z1151 23),Z7079,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2067,(R Z7684 u64 64),Z2067,Z2067⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z6260 u16 16) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1392,(R (R Z7332 u16 16) u80 80),Z1392,Z1392⟩,(R u60 (R u43 Z2250 43) 60),Z3517⟩,⟨⟨Z776,Z6781,Z776,Z776⟩,⟨Z1575,Z7418,Z1575,Z1575⟩,(R u113 Z2551 113),Z3832⟩⟩,⟨⟨⟨Z181,(R (R Z5237 u26 26) u90 90),Z181,Z181⟩,⟨(R (R Z1091 u81 81) u87 87),Z6968,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1887,(R Z7604 u64 64),Z1887,Z1887⟩,Z2859⟩,⟨⟨Z365,(R (R (R (R Z5616 u26 26) u63 63) u90 90) u127 127),Z365,Z365⟩,⟨(R u23 Z1202 23),Z7159,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z2099 u102 102),Z7761,(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z593,Z6364,Z593,Z593⟩,⟨(R u60 Z1431 60),(R (R Z7353 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R u23 Z941 23),Z6823,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1624 u87 87) u127 127),Z7447,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2605 113),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24660 ok24660)
