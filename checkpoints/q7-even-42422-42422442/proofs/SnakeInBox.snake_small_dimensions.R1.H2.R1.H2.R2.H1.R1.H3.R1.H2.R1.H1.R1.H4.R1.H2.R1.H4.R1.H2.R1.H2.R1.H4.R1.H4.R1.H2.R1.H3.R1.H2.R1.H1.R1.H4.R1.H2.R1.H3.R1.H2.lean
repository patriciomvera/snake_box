import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s34238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 1044925280483213348) (lf 57349)) (node (lf 3020234789) (lf 1117009268907638868) (lf 3020234789) (lf 3020234789)) (node (lf 69823216705567) (lf 9150422816960100646942) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 7010429355525432049672) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 3211631) (lf 846774590507466800) (lf 110512261177481)) (node (lf 1417261) (lf 7379535378184181071888) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 9150404810258172526636) (lf 13893181639) (lf 13893181639)) (node (lf 1941677) (lf 738678309214519308) (lf 1941677) (lf 1941677))) (node (node (lf 44531361882121) (lf 878296495538143256) (lf 8707800054874742849596) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 7379517368183718068248) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448521) (lf 7822320309438543102010) (lf 14027448521) (lf 14027448521)) (node (lf 8121131065) (lf 7674728317161321299980) (lf 8121131065) (lf 8121131065))) (node (node (lf 10330573028832560988180) (lf 878301994438541356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8120705081) (lf 900819985864507420) (lf 8120705081) (lf 8120705081)) (node (lf 16711884953) (lf 846753701330124812) (lf 16711884953) (lf 16711884953)) (node (lf 3162383) (lf 9002857866071852417044) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3408201) (lf 9003056033251550101540) (lf 1597579)) (node (lf 100616656707719) (lf 711647907975233552) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866551) (lf 1144001175227039774) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577781927) (lf 6936723444023752441864) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3408255) (lf 1044938474622779440) (lf 10403045515)) (node (lf 59926672416781) (lf 927820693310636048) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 7822320301741961707564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1958095) (lf 7010501415318493364236) (lf 1958095) (lf 1958095))) (node (node (lf 114909770817677) (lf 94568939094044) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852204083) (lf 7822284261949826400280) (lf 7852204083) (lf 7852204083)) (node (lf 1744981) (lf 9150485886046581620800) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 765699907515662356) (lf 2056427) (lf 2056427))) (node (node (lf 1946378251) (lf 878304194132918326) (lf 1946378251) (lf 1946378251)) (node (lf 94902964506261946789871642) (lf 954868679756480540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 137453047988378) (lf 116009482977316) (lf 137453047988378) (lf 137453047988378)) (node (lf 3490077) (lf 1062942981286101034) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 846770192460939306) (lf 11074084997)) (node (lf 57727112241161) (lf 7084261372214724771856) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575921) (lf 6863008542915004121128) (lf 4362575921) (lf 4362575921)) (node (lf 136904835915945) (lf 936823494652919816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95117487743109) (lf 734173610343907344) (lf 855781789896474674) (lf 95117487743109)) (node (lf 130303739076749) (lf 900803493189877784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053955576127045770) (lf 7600896327959819272246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 76969572433932) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946361877) (lf 136350381572124) (lf 1946361877) (lf 1946361877)) (node (lf 7852040213) (lf 9372062965723380514840) (lf 7852040213) (lf 7852040213)) (node (lf 680007) (lf 9150512912042392404040) (lf 680007) (lf 680007)) (node (lf 8523833455) (lf 8781388850795878055956) (lf 8523833455) (lf 8523833455))) (node (node (lf 1302559) (lf 927848738104918074) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 1144030862041055260) (lf 138001528610987) (lf 138001528610987)) (node (lf 942183) (lf 116010422517808) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 747687701318516772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1044928579018096682) (lf 10134610055)) (node (lf 1044928033423917192) (lf 7084324422609508073488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613893) (lf 9371846801737359360040) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 6051171644292049518604) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 107212048007184) (lf 1098981670956531768) (lf 9731956871)) (node (lf 16040386703) (lf 7084306412609045069848) (lf 16040386703) (lf 16040386703)) (node (lf 100948774286038799349235726) (lf 954863182198439990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 855760899175546892) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 927848736225869854) (lf 2080563219) (lf 2080563219)) (node (lf 855784546461073558) (lf 92364077334556) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 950352988990685192) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 801722101290909716) (lf 3219847) (lf 3219847))) (node (node (lf 10805829777) (lf 927851487487967304) (lf 10805829777) (lf 10805829777)) (node (lf 35738221912093) (lf 7822194193255813709854) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 630578717843881992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 846766893926055972) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7231970443788607258660) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 5829855753602429288464) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405495) (lf 7600923336363444011038) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 87970057486344) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 3375481) (lf 1071954575231434800) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 9150422809263519252496) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 837764093791649836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291535) (lf 846764700271607820) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389073414974177288) (lf 864774695835664408) (lf 9003074060844199149628) (lf 10035389073414974177288)) (node (lf 92487031319406406267060242) (lf 9150404799263056248856) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1712329) (lf 954865381221695546) (lf 1712329) (lf 1712329)) (node (lf 1121531563521933528) (lf 8781587004781436207116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929301) (lf 878307491996762156) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953443865) (lf 1116992771199516700) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 882782498349154316) (lf 1007709) (lf 1007709)) (node (lf 3457297) (lf 9003056024455457079316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3342667) (lf 765703199339659302) (lf 1089541)) (node (lf 127005875298439) (lf 837748699420655632) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292319) (lf 9150539910550412492830) (lf 12819292319) (lf 12819292319)) (node (lf 66527500755017) (lf 6567806576947399835656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624500363) (lf 3178881) (lf 1062953972912341040) (lf 13624500363)) (node (lf 59927477723149) (lf 7822347307946563190800) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455598217) (lf 954857684640301100) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960233) (lf 8781388846397831544844) (lf 16040960233) (lf 16040960233))) (node (node (lf 936836693155233932) (lf 102265520603164) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3422855189) (lf 7600959361861928157208) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 1116998268757835840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816699) (lf 882793497827508244) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 100066497495094) (lf 10671579275) (lf 10671579275)) (node (lf 94905178115550791936065562) (lf 927851479636181020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778319) (lf 950363985986175012) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 103364830920752) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 1044928579018031146) (lf 13221601413)) (node (lf 31338833158153) (lf 7822131135164449013776) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953567420) (lf 7822257249148155150376) (lf 12953567420) (lf 12953567420)) (node (lf 16712016073) (lf 7674692286165279014920) (lf 16712016073) (lf 16712016073))) (node (node (lf 94567664820362) (lf 878296495001272336) (lf 1098976173398360114) (lf 94567664820362)) (node (lf 1062944631225090188) (lf 1116976278524887064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 7379562420672666271798) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 936825693676109836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 139646432993308) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 837756396002066460) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 9372062992111659581512) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457101795695841518534718) (lf 6567806583544469602324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777367054) (lf 900825489529700416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 6862945487022662680606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 116011093688368) (lf 1990885) (lf 1990885)) (node (lf 3260715) (lf 765702099828031524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 7231970447087142141994) (lf 13745036271623)) (node (lf 10994520700901422022666) (lf 7822194185559232315408) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 46734412128261) (lf 7822347321140702724136) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943787) (lf 6051198665889813790732) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 954842291477438480) (lf 1071984262045827128) (lf 10671480971)) (node (lf 130853293572238) (lf 9371702677753190219800) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405532717199) (lf 9150512902146787754038) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130803) (lf 1062926485121597452) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671562903) (lf 1116982328389730334) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220062870) (lf 1144006672784883740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 74773166489608) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 8781451901190661357588) (lf 3318163) (lf 3318163))) (node (node (lf 12953329817) (lf 113262784528460) (lf 12953329817) (lf 12953329817)) (node (lf 12685107373) (lf 7084369466302363254814) (lf 12685107373) (lf 12685107373)) (node (lf 7047258181) (lf 7010393326728413020168) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 1044925280483147812) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 9002857874867945439268) (lf 1335429)) (node (lf 1026913085091496068) (lf 6862873421732043227152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575607) (lf 900806791993557022) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 738665108900970504) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3473785) (lf 107756703383600) (lf 1006739467)) (node (lf 33538124898317) (lf 7600923328666862616592) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648386740300070990) (lf 1062937482385784844) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 79724190736521) (lf 927848735823216664) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 837753098675372056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 696403) (lf 9150512904345811009594) (lf 696403) (lf 696403)) (node (lf 136905708339416) (lf 666610813934665742) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7969714099905612644488) (lf 107213927055404) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 102259682131996) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 950349691261059092) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 90170691289124) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 1044926379994775590) (lf 4630585349)) (node (lf 31338833174565) (lf 927820693310242832) (lf 31338833174565) (lf 31338833174565)) (node (lf 9371810785588751548574) (lf 6862963506918730334248) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13282196222757368004648) (lf 846751500763267080) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 24740957921293) (lf 89619861889040) (lf 1062957271447273520) (lf 24740957921293)) (node (lf 103915460059301) (lf 9371900831738748370960) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 9150512896649229615148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857723298000) (lf 765688906225369100) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3422724115) (lf 109962102112284) (lf 3422724115) (lf 3422724115)) (node (lf 4094107669) (lf 954846689524023320) (lf 4094107669) (lf 4094107669)) (node (lf 972894631594852500) (lf 9371873836529263165504) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846332093) (lf 738671705970737172) (lf 16846332093) (lf 16846332093))) (node (node (lf 837756402512576650) (lf 954870335600754742) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 113254932774940) (lf 105016045559963) (lf 105016045559963)) (node (lf 1769680) (lf 116009885630506) (lf 1769680) (lf 1769680)) (node (lf 3178789) (lf 134151156957232) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 6936777505910978658346) (lf 7231862348606289805445)) (node (lf 57728186064937) (lf 6715371526736136437776) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953551008) (lf 864783492532666408) (lf 12953551008) (lf 12953551008)) (node (lf 9150634525732254580904) (lf 7674701293364533772296) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43431850270731) (lf 837759150552727568) (lf 9002866889763781591090) (lf 43431850270731)) (node (lf 12819194023) (lf 6715326495137909162008) (lf 12819194023) (lf 12819194023)) (node (lf 100344827939109294114947140) (lf 9150449851752004452406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564565) (lf 1098955282677366796) (lf 7852564565) (lf 7852564565))) (node (node (lf 116558434312338) (lf 878296495940796446) (lf 116558434312338) (lf 116558434312338)) (node (lf 93696104730989123407855654) (lf 927828389891653660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 1117009263874179148) (lf 1777815) (lf 1777815)) (node (lf 140204511707326) (lf 8707628896098669903892) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 720663361889681550) (lf 927847087293972544) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548349) (lf 9150341752166807830558) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1062965522482430002) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 7010528450110397169700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 9002857878166480322602) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 7084369458605781860368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1026937276696404162) (lf 9371900844932887904296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 666609714423037964) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1116971880478695440) (lf 7231979464182001549372) (lf 1187857)) (node (lf 26941055115281) (lf 7379472332187444281368) (lf 26941055115281) (lf 26941055115281)) (node (lf 1071971074416623758) (lf 9372062982216054931510) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114783987) (lf 7674692288364302270476) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282224791) (lf 1144021518340046878) (lf 12282224791) (lf 12282224791)) (node (lf 3825655833) (lf 900814488306286620) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 950340894631034892) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 882786895388934164) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 139646433067043) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 7822239229252087496734) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564549) (lf 8781280757807751200776) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 801730897383931940) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 8560172045895129923620) (lf 1335431)) (node (lf 10847144904496058220550) (lf 7600743184681767469072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114341567) (lf 9371846796239801221150) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3219847) (lf 130849266139184) (lf 9597722763)) (node (lf 26941055082509) (lf 900799095412162576) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 9150449846254446313516) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 1144021517937393688) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 9371783742546483036184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 9372062984415078187066) (lf 1745107) (lf 1745107)) (node (lf 8255332411) (lf 846754799298150414) (lf 8255332411) (lf 8255332411))) (node (node (lf 972865490711117960) (lf 954870334929666092) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576115755) (lf 1144016568389681180) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 846758099376635924) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 1098968479770247204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 7674692302657953431590) (lf 2483200005)) (node (lf 26940786663433) (lf 6198817656675055681552) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592313) (lf 7600833269868454576168) (lf 4362592313) (lf 4362592313)) (node (lf 13282196222757233557544) (lf 1062924286098276360) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 42334217805837) (lf 878285499884830736) (lf 1062977062656868400) (lf 42334217805837)) (node (lf 130304812884139) (lf 774702701744455704) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 9372062976718496792620) (lf 1663051) (lf 1663051)) (node (lf 15973810384) (lf 8560054939110678544396) (lf 15973810384) (lf 15973810384))) (node (node (lf 10403094675) (lf 113260637044764) (lf 10403094675) (lf 10403094675)) (node (lf 7852204053) (lf 9150512885654113337368) (lf 7852204053) (lf 7852204053)) (node (lf 778329) (lf 954873077803089992) (lf 778329) (lf 778329)) (node (lf 16779215036) (lf 7010501419716539875348) (lf 16779215036) (lf 16779215036))) (node (node (lf 10478164998020038606868) (lf 878307492936286266) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103916399583387) (lf 954876376337989660) (lf 103916399583387) (lf 103916399583387)) (node (lf 14497218720) (lf 950367284923760682) (lf 14497218720) (lf 14497218720)) (node (lf 3326245) (lf 129753110380600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 128104447402121) (lf 7822176171160722800656) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 9371810772940340330536) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 8707800026287440527368) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789794823) (lf 864770297789153296) (lf 9003074055346641010738) (lf 43432789794823)) (node (lf 16040583339) (lf 9150296712871999160344) (lf 16040583339) (lf 16040583339)) (node (lf 1695823) (lf 7822320307239519846454) (lf 1695823) (lf 1695823)) (node (lf 16712114389) (lf 8560090967907697573900) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910035) (lf 878307491057238046) (lf 1677910035) (lf 1677910035)) (node (lf 105015642841255) (lf 774711497837576220) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 9371900865823608832078) (lf 2023623) (lf 2023623)) (node (lf 25770786880) (lf 846758097833033748) (lf 25770786880) (lf 25770786880))) (node (node (lf 855771350710796430) (lf 1116999922857476160) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094124061) (lf 7084324430306089467934) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 5460866824533992112136) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 8781415881189735350308) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 8560226092389193351210) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 7822239221555506102288) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026937276495052932) (lf 7379517379178834346028) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429720636300764741676) (lf 7674512144379207122956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854089) (lf 1144021517400522768) (lf 8560172059089269456956) (lf 26939175854089)) (node (lf 1369129474381414440) (lf 9150359763266782461976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523155985) (lf 7822284280641524072506) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781943) (lf 9002857861673805905932) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 878307491728326696) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136297) (lf 1116987273641295900) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040025) (lf 950352989259120652) (lf 2040025) (lf 2040025)) (node (lf 3326217) (lf 1071938082557067284) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 7379535385880762466334) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241477) (lf 6051198663690790535176) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 8781451909986754379812) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3326271) (lf 1062939679261130788) (lf 90119)) (node (lf 3020201989) (lf 1144030866671910996) (lf 3020201989) (lf 3020201989)) (node (lf 69823216672799) (lf 9371783745845017919518) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 855781789896425520) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 837748700628860944) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 9371765739143089799212) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 765699906978791436) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398541) (lf 878301993096364056) (lf 8781587031169715273788) (lf 44533509398541)) (node (lf 1466419) (lf 819738700165857304) (lf 1466419) (lf 1466419)) (node (lf 1712335) (lf 9150485882748046737466) (lf 1712335) (lf 1712335)) (node (lf 66528306077753) (lf 8707745985290935238668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252196339615170568) (lf 864785690750451747) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 100060658843676) (lf 3825541145) (lf 3825541145)) (node (lf 778333) (lf 950362884863918092) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 8707718968091217477652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3424585) (lf 8781713118765142343716) (lf 1335443)) (node (lf 12282290311) (lf 756683904920027152) (lf 12282290311) (lf 12282290311)) (node (lf 12819325087) (lf 7822347315643144585246) (lf 12819325087) (lf 12819325087)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3473791) (lf 1062952873400696880) (lf 11476787339)) (node (lf 33538124849165) (lf 954842291477512208) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 9150485875051465343020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773485263) (lf 7674584201973245181964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817673) (lf 107213926793244) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094058533) (lf 9150449835259330035736) (lf 4094058533) (lf 4094058533)) (node (lf 64327135043605) (lf 9371846814931498893376) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056379) (lf 87970862727188) (lf 2056379) (lf 2056379))) (node (node (lf 3959660571) (lf 878307492667850806) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 1116998268757737500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 950357388916310052) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1098971778305130538) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 855777391849898026) (lf 13221568645)) (node (lf 31339370061861) (lf 7379409277394614468624) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 9371765736944066543656) (lf 4362543153) (lf 4362543153)) (node (lf 16712016101) (lf 1044909887320424456) (lf 16712016101) (lf 16712016101))) (node (node (lf 774698310208405636) (lf 711647910458277904) (lf 1044932977064607794) (lf 774698310208405636)) (node (lf 130304812884109) (lf 83567984214040) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 7822257256844736544822) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662515) (lf 846753699786522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 136352529055772) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950966112276) (lf 756691601501437980) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 679959) (lf 9371873840927309676616) (lf 679959) (lf 679959)) (node (lf 8523833407) (lf 9002749779680795328532) (lf 8523833407) (lf 8523833407))) (node (node (lf 10551960965571011592206) (lf 954870335869190202) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 1144050653250650140) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 5570494512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 747687701855387684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 1062942977796014122) (lf 11208351879)) (node (lf 127554691580040) (lf 7379472327789397770256) (lf 127554691580040) (lf 127554691580040)) (node (lf 46734412161093) (lf 954855485617045544) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 639588116658765836) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 927848735286345744) (lf 1044939574134423608) (lf 10671497359)) (node (lf 16040583311) (lf 756688305382555672) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 1116992771199696950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523817079) (lf 882782497342423052) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080563207) (lf 954852741804097566) (lf 2080563207) (lf 2080563207)) (node (lf 1107989974220161190) (lf 927833887449874460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385289) (lf 116007603929096) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 6936777493816350752788) (lf 3227907) (lf 3227907))) (node (node (lf 12953329823) (lf 954873085252239432) (lf 12953329823) (lf 12953329823)) (node (lf 4094009373) (lf 9150359766565317345310) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 6567671468958578475016) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 855774093315014692) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7674692301558441803812) (lf 1106053)) (node (lf 774711505958748292) (lf 6198790635077291409424) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575611) (lf 7822284265248361283614) (lf 12953575611) (lf 12953575611)) (node (lf 7449944167) (lf 882793497022201864) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 3408249) (lf 1098976173398310960) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 9371783738148436525072) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 7600896322462261133356) (lf 1646665) (lf 1646665)) (node (lf 1648386740300103782) (lf 882793497290637324) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10035389090457605750796) (lf 878307490654584856) (lf 9003056047545201262654) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 9371765728147973521432) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027399313) (lf 1116994970222952506) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437736) (lf 8707908114877520871436) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88520954912905) (lf 900814494413422636) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023593) (lf 1144014369366392860) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 1062926485121818636) (lf 761883) (lf 761883)) (node (lf 3522833) (lf 9003074038853966594068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3375437) (lf 6936741474914936373286) (lf 872488965)) (node (lf 8486322021408760414342) (lf 864770297587531792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 66527500738633) (lf 6936741458422261956616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3211649) (lf 1098982770468175920) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 9150512881256066826256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 1116987273641558060) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960209) (lf 9002749775282748817420) (lf 16040960209) (lf 16040960209))) (node (node (lf 936836693155217544) (lf 107214866432028) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852154917) (lf 7822320290746845429784) (lf 7852154917) (lf 7852154917)) (node (lf 102762974708232082422267924) (lf 1144019866924712000) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315707) (lf 1062937482922655764) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550660251) (lf 107214598144054) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 954873077803057180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 1062965521542905892) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 107762877497392) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 1062942977795948586) (lf 11074183301)) (node (lf 57728185999397) (lf 9150296708473952649232) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624304800) (lf 9150422822457658785832) (lf 106115624304800) (lf 106115624304800)) (node (lf 16712016041) (lf 8560136001704948105224) (lf 16712016041) (lf 16712016041))) (node (node (lf 94567463469188) (lf 819744752043212816) (lf 8707709977384637136946) (lf 94567463469188)) (node (lf 1062952877763674252) (lf 1143997876691763224) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 864791189114060854) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 1044912086343614476) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 139651063988252) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 864777994168942620) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 954876376337989708) (lf 1777875) (lf 1777875)) (node (lf 140204310388927) (lf 765693304271880212) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86441664369572064459407374) (lf 900827140743299136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 7084306415907579953182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 116011227922480) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 6567806592340562624548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 7674692304856976687146) (lf 13745036271621)) (node (lf 10994736881380184383522) (lf 9150359758868735950864) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 97926681079912863791333380) (lf 9150512894450206359592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250155) (lf 6272559594774731063308) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480967) (lf 954870333050617872) (lf 1071986461069115448) (lf 10671480967)) (node (lf 130854635782286) (lf 6715389545532692463640) (lf 130854635782286) (lf 130854635782286)) (node (lf 1071971074416656582) (lf 9371873831031705026614) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114800375) (lf 1098955282677432332) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282175639) (lf 1116979577060089886) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 819749693805658140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 950363984107126792) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 9002812830075578630164) (lf 3326211) (lf 3326211))) (node (node (lf 12953329809) (lf 116559171977292) (lf 12953329809) (lf 12953329809)) (node (lf 12953559213) (lf 7379517371482252951582) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 7231754255613330292744) (lf 7047258149) (lf 7047258149)) (node (lf 3408183) (lf 1062939679261065252) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 8707718976887310499876) (lf 1597573)) (node (lf 1026915284114751620) (lf 7084234350616960499728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691372703) (lf 7600959365160463040542) (lf 106115691372703) (lf 106115691372703)) (node (lf 6912794663) (lf 6936714436824497684488) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3506553) (lf 114354578456624) (lf 2885787659)) (node (lf 59927477723179) (lf 7822284257551779889168) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 864785691555921964) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 1071944681640542220) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520417992845) (lf 954852741401444376) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376620322978) (lf 7600896311467144855576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 680003) (lf 9371873833230728282170) (lf 680003) (lf 680003)) (node (lf 136905574121688) (lf 87970460073998) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 972865490711134356) (lf 927836092177694764) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638710399027) (lf 927843783054671900) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 738671709124853780) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 801730904363253796) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 846767993437749286) (lf 1409392645)) (node (lf 22542605918217) (lf 954842291477118992) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 7084324435803647606824) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 882780298319101960) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143965709) (lf 107215269134371) (lf 1044949469739221040) (lf 42333143965709)) (node (lf 95119232770189) (lf 9372062961325334003728) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 9371873825534146887724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15973843176) (lf 6936741460621285212172) (lf 15973843176) (lf 15973843176))) (node (node (lf 3422740499) (lf 109964249595932) (lf 3422740499) (lf 3422740499)) (node (lf 7852236857) (lf 1116976278525280280) (lf 7852236857) (lf 7852236857)) (node (lf 1098997070630109332) (lf 9150539929242110165056) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846266557) (lf 6567779561946705330196) (lf 16846266557) (lf 16846266557))) (node (node (lf 33537050976269) (lf 1116999922186387510) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 116553870311452) (lf 103916399648939) (lf 103916399648939)) (node (lf 14497218720) (lf 950357389318963242) (lf 14497218720) (lf 14497218720)) (node (lf 3195173) (lf 97867272749106) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7010564482205951082538) (lf 1105927)) (node (lf 57727649128457) (lf 6862945479326081286160) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 7600923341861002149928) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 7674728314962298044424) (lf 7449976939) (lf 7449976939))) (node (node (lf 43431850270727) (lf 878304191582781456) (lf 8707908135768241799218) (lf 43431850270727)) (node (lf 11476983951) (lf 6862900447727854010392) (lf 11476983951) (lf 11476983951)) (node (lf 100344237589254090412032012) (lf 9371810780636921724982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712114419) (lf 801717703244398604) (lf 16712114419) (lf 16712114419))) (node (node (lf 116558232961156) (lf 878304192522305566) (lf 116558232961156) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 954849988058529820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 1144030862041055308) (lf 1728711) (lf 1728711)) (node (lf 140204243271870) (lf 9002776801278559600660) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 855771900802187414) (lf 927848738507571264) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362575931) (lf 9371702681051725103134) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 103359663538232) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 7674611236765148987428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 8707718980185845383210) (lf 40134926016521)) (node (lf 12550774955) (lf 7379517363785671557136) (lf 12550774955) (lf 12550774955)) (node (lf 954873085387358340) (lf 9372062974519473537064) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930564993069) (lf 6936642381429482881036) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9346855575561) (lf 1116999919636250640) (lf 7674701321951836094524) (lf 9346855575561)) (node (lf 35737416605713) (lf 774702703892070424) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071970524325265550) (lf 7379562422871689527354) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880247) (lf 8560136003903971360780) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 774711505823563816) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 94563100622876) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 87970326142988) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 936830091722686484) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 139646433067075) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 9150404802561591132190) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 720654014831771656) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 6936777502612443775012) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 8560226089090658467876) (lf 1597575)) (node (lf 12282306727) (lf 7822104113566684741648) (lf 12282306727) (lf 12282306727)) (node (lf 140200686117023) (lf 927828389892030494) (lf 140200686117023) (lf 140200686117023)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403029131) (lf 3416479) (lf 134148203675696) (lf 10403029131)) (node (lf 59926672416805) (lf 7822320286348798918672) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 9371810775139363586092) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 6567779557548658819084) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817679) (lf 89620801110044) (lf 114909770817679) (lf 114909770817679)) (node (lf 4094107699) (lf 7379562404179991855128) (lf 4094107699) (lf 4094107699)) (node (lf 1728707) (lf 900825483691229248) (lf 1728707) (lf 1728707)) (node (lf 8255266875) (lf 846754799298215950) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269787) (lf 1116999921515298860) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 900825483422728220) (lf 34638576050203) (lf 34638576050203)) (node (lf 2056395) (lf 116009483894820) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 93469226172458) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 8707709970787567370278) (lf 4630814725)) (node (lf 57727649128487) (lf 6346391609265000529936) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 7822194198753371848744) (lf 4362592305) (lf 4362592305)) (node (lf 16712016103) (lf 7674647250169005228040) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 89619861569552) (lf 1099005860212703280) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 819738698689249304) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7084387493895012302902) (lf 5302231115) (lf 5302231115)) (node (lf 15839592656) (lf 8707628891700623392780) (lf 15839592656) (lf 15839592656))) (node (node (lf 12013707411) (lf 113262784528412) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 9371873814539030609944) (lf 4093943829) (lf 4093943829)) (node (lf 729159) (lf 1117002666804346952) (lf 729159) (lf 729159)) (node (lf 16779149500) (lf 7231862348601457147924) (lf 16779149500) (lf 16779149500))) (node (node (lf 10478164998020038606860) (lf 900827140340645946) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138001394393259) (lf 1117005965339246620) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 1044951123436044330) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 134151156957240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 9002812842170206535722) (lf 4765048839)) (node (lf 128104447385737) (lf 9371702673355143708688) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 900812289551695912) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 8781587002582412951560) (lf 7181262891) (lf 7181262891))) (node (node (lf 9961376916589078724614) (lf 878307490117713936) (lf 9003083062545895768114) (lf 9961376916589078724614)) (node (lf 16040419471) (lf 9371657641756916432920) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 9150485880549023481910) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641205973) (lf 8707664920497642422284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 135801968418983) (lf 837761893560287260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 9372062995410194464846) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 855765297221992468) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910169) (lf 1144019869408149568) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064438813) (lf 7379472335485979164702) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 720652915320127496) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 9002776810074652622884) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605864921497911300) (lf 3260781) (lf 9003056036550084984874) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 9150404794865009737744) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 819749695282135084) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 8707529812508821061644) (lf 1941739) (lf 1941739))) (node (node (lf 44531361898505) (lf 107212584484888) (lf 8707746011679214305340) (lf 44531361898505)) (node (lf 1369121227708629008) (lf 9371720692151699734552) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535523123217) (lf 9150449853951027707962) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372063017957968363702) (lf 8707718963693170966540) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 31337759285257) (lf 1144006675268616232) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 1144008871808172060) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777817) (lf 116007872364556) (lf 1777817) (lf 1777817)) (node (lf 3178765) (lf 1098959680723943444) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 1144027565989544014) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 837756397210255390) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 666607514862911496) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 9002812838871671652388) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 1071946878650089508) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11732696719620923899934) (lf 7379562407478526738462) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 16443547813) (lf 765699906710355976) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 1044932977064558640) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 7600896307069098344464) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503843527) (lf 7084387488397454164012) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 87970325856268) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 878304192119652376) (lf 8707908141265799938108) (lf 44533509398537)) (node (lf 3959873587) (lf 7600878297068635340824) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 9371846811632964010042) (lf 14027448465) (lf 14027448465)) (node (lf 8121032761) (lf 8560226075896518934540) (lf 8121032761) (lf 8121032761))) (node (node (lf 10330573028832560988168) (lf 864785697394393132) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8120639529) (lf 927841584031383580) (lf 8120639529) (lf 8120639529)) (node (lf 761939) (lf 846753702135431180) (lf 761939) (lf 761939)) (node (lf 3408145) (lf 9002866873271107174420) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3457353) (lf 9003074047650059616292) (lf 1597587)) (node (lf 15503646887) (lf 774698303697944592) (lf 15503646887) (lf 15503646887)) (node (lf 17114325179) (lf 9150512888952648220702) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3506559) (lf 1098981670956531760) (lf 13624270987)) (node (lf 59927477723173) (lf 1116971880478769168) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 9371846803936382615596) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 8560027917512914272268) (lf 17114718443) (lf 17114718443))) (node (node (lf 720655664502898824) (lf 100066497314844) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 9371810764144247308312) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632900) (lf 927847081589702720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816755) (lf 801728704534691860) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959676955) (lf 900819991971561526) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 1144019866924613660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 116009483042852) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 97867272699952) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 882798990016774186) (lf 10000375941)) (node (lf 26940786647049) (lf 711647911062257680) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 7084387486198430908456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241449) (lf 7010609499510527197192) (lf 15638241449) (lf 15638241449))) (node (node (lf 79174300680324) (lf 878288798419763216) (lf 1062947375842525234) (lf 79174300680324)) (node (lf 846771849111306380) (lf 927825091356753944) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710789) (lf 9150422830154240180278) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 855760899175481356) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704458261) (lf 139646432731164) (lf 5704458261) (lf 5704458261)) (node (lf 11363716799950563344404) (lf 774706000279355420) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 581655) (lf 9150539933640156676168) (lf 581655) (lf 581655)) (node (lf 8523800687) (lf 747678905762365460) (lf 8523800687) (lf 8523800687))) (node (node (lf 10551960982613777399830) (lf 1116999922454822970) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 6346436652957855711262) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 14160429104) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 6936723459416915230756) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 1071950177184972842) (lf 13356032135)) (node (lf 127554691563656) (lf 774698305845559312) (lf 127554691563656) (lf 127554691563656)) (node (lf 55530505183301) (lf 1116985074618302504) (lf 55530505183301) (lf 55530505183301)) (node (lf 16846282987) (lf 6936615359831718608908) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 954842291477176336) (lf 1062953972912341048) (lf 113810124972175)) (node (lf 104465014505614) (lf 7822176175558769311768) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644900102929432590) (lf 1144014369366573110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 936825693676175372) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241495) (lf 954870333990141982) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161174) (lf 954855485616750620) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901717) (lf 74773166424072) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 7010564470111323176980) (lf 3252619) (lf 3252619))) (node (node (lf 106113677861009) (lf 1117002671837872200) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557187757) (lf 9371720695450234617886) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315726437) (lf 630578718380752904) (lf 7315726437) (lf 7315726437)) (node (lf 3506485) (lf 882795691481890852) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 8560136017098110894116) (lf 1138821)) (node (lf 1026915284316102818) (lf 6346364587667236257808) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405471) (lf 9150449838557864919070) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399556) (lf 3424633) (lf 103358120001584) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 7379562399781945344016) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 9150422824656682041388) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648378493627318350) (lf 936836692819181580) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10035389090457605750792) (lf 900827138058944536) (lf 9003074061943710777406) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 7084387477402337886232) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 1144016568389828666) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437720) (lf 9003056020057410568204) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119307817394325) (lf 900827139401121836) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524816023577) (lf 864793387331960860) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 1098994316951322636) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 9003083046053221351444) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 91263223595046) (lf 1409359877)) (node (lf 1384489) (lf 900799095143366672) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 9372062969021915398174) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139051561) (lf 7674611221371986198536) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 42333143932939) (lf 3277185) (lf 936856480001851440) (lf 42333143932939)) (node (lf 90673421238059478307651620) (lf 9371873810140984098832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035209) (lf 1144008871808434220) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927441) (lf 765688905688498188) (lf 16040927441) (lf 16040927441))) (node (node (lf 1204243) (lf 105564055535644) (lf 1204243) (lf 1204243)) (node (lf 7852154901) (lf 9150485864056349065240) (lf 7852154901) (lf 7852154901)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 1098966279941685268) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 1117002666804314140) (lf 105016045559987) (lf 105016045559987)) (node (lf 778271) (lf 1071972720797663268) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 114359947362352) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 1098971775351783466) (lf 13221666949)) (node (lf 57727112224777) (lf 9371657637358869921808) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115624304800) (lf 9371783751342576058408) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638012073) (lf 8707709954294892953608) (lf 15638012073) (lf 15638012073))) (node (node (lf 94567664820356) (lf 819734301515366416) (lf 9002857882564526833714) (lf 94567664820356)) (node (lf 8707709974640019669132) (lf 6198817661073102192664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140365) (lf 7600923349557583544374) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852679253) (lf 1062926485121531916) (lf 7852679253) (lf 7852679253))) (node (node (lf 83572884127876) (lf 878294296917508126) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307680295) (lf 900806791724777500) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 1117005965339246668) (lf 1777863) (lf 1777863)) (node (lf 140204511772910) (lf 6936741465019331723284) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 105014166282395) (lf 105564055633984) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150619963546) (lf 756691603917439006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 134154579509296) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 765702100364902436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852209157) (lf 3228009) (lf 8560136020396645777450) (lf 40133852209157)) (node (lf 10994736873683535806474) (lf 9371720687753653223440) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681115941660810297348) (lf 9371873823335123632168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 666609713886167052) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 1116971880478433296) (lf 1099008059235991608) (lf 13892837519)) (node (lf 130854635749518) (lf 6862963498122637312024) (lf 130854635749518) (lf 130854635749518)) (node (lf 936862535504150670) (lf 9150539923744552026166) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130791) (lf 7010609501709550452748) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 837764092583575580) (lf 4362543159) (lf 4362543159)) (node (lf 8120901657) (lf 950373879711924232) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 846758097833099284) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745617040) (lf 116561319460940) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105565801365676) (lf 819741998700740638) (lf 105565801365676) (lf 105565801365676)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 1071946878650023972) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 9002866882067200196644) (lf 1138823)) (node (lf 10846928731713944436742) (lf 7379382255796850196496) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200686117047) (lf 7822320294045380313118) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577798375) (lf 7231862342004387381256) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3539321) (lf 127550328602672) (lf 2885804043)) (node (lf 59926403964941) (lf 9150449830861283524624) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 7600923344060025405484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958123) (lf 1098966279404814348) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059469) (lf 954870333587488792) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 7822257240352062128152) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942163) (lf 9150539925943575281722) (lf 942163) (lf 942163)) (node (lf 2056315) (lf 738668407435853838) (lf 2056315) (lf 2056315))) (node (node (lf 972861642219094152) (lf 927848737165393964) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 954865381221548060) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 950352989795991572) (lf 1007643) (lf 1007643)) (node (lf 3490073) (lf 90170691354660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 1044926379994841126) (lf 2483134469)) (node (lf 57727112241189) (lf 1116971880478375952) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592317) (lf 7379472340983537303592) (lf 4362592317) (lf 4362592317)) (node (lf 108807751456828358694338600) (lf 936823494652854280) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217707533) (lf 136352529055779) (lf 1062963868517138480) (lf 42334217707533)) (node (lf 130303739125925) (lf 711652306021744664) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 9150539918246993887276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130857723298000) (lf 7010528436916257636364) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3422773267) (lf 10939367452) (lf 3422773267) (lf 3422773267)) (node (lf 3825508373) (lf 1143997876692156440) (lf 3825508373) (lf 3825508373)) (node (lf 9002984002601856041108) (lf 9371900858127027437632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443613373) (lf 738671706507608084) (lf 16443613373) (lf 16443613373))) (node (node (lf 10478020865789331144716) (lf 1144021519950659638) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399648923) (lf 136347495530524) (lf 103916399648923) (lf 103916399648923)) (node (lf 1769632) (lf 116009885696042) (lf 1769632) (lf 1769632)) (node (lf 3227941) (lf 1062947379332612146) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3473751) (lf 7231925411090868355114) (lf 1006706695)) (node (lf 92919941079177) (lf 7084306408210998558736) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 7822284270745919422504) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 8560172030501967134728) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789811215) (lf 864770297587589136) (lf 9003056040948131495986) (lf 43432789811215)) (node (lf 16040419495) (lf 7084261376612771282968) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947084) (lf 900819986133090358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662549) (lf 6936777489418304241676) (lf 16443662549) (lf 16443662549))) (node (node (lf 116558434312324) (lf 864777994168983582) (lf 116558434312324) (lf 116558434312324)) (node (lf 93696104703966975552176150) (lf 1116979577059786780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 1144050653250650188) (lf 2023635) (lf 2023635)) (node (lf 8523817025) (lf 801722100888240148) (lf 8523817025) (lf 8523817025))) (node (node (lf 855771900802187406) (lf 954870336271843392) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738222026781) (lf 6715389548831227346974) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 855787288863948860) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 8560054952304818077732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 9002866885365735079978) (lf 40134926082057)) (node (lf 15772000427) (lf 819734302119346192) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 6863008545114027376684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162339885) (lf 7010429357724455305228) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 26939175854093) (lf 1143993478645309456) (lf 8707718990081450033212) (lf 26939175854093)) (node (lf 35737416572945) (lf 7600833261072361553944) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 864793388137316410) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 8707709956493916209164) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 878296496611885096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 927836086473162780) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 738667310273036300) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 1044916484390191124) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 139651063988300) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 9371765731446508404766) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 6936615357632695353352) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 7010564478907416199204) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 8707800041680603316260) (lf 1204363)) (node (lf 11342766215) (lf 9150269686876188377104) (lf 11342766215) (lf 11342766215)) (node (lf 12819325111) (lf 954849988058906654) (lf 12819325111) (lf 12819325111)) (node (lf 16040911047) (lf 9002749773083725561864) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3359103) (lf 882808885621522480) (lf 11476770955)) (node (lf 33538393350157) (lf 9150485859658302554128) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877828) (lf 900814488574951468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718415) (lf 738667308461096972) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417976457) (lf 107212987154460) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623077) (lf 864774696439644184) (lf 3825623077) (lf 3825623077)) (node (lf 1990867) (lf 7600959383852160712768) (lf 1990867) (lf 1990867)) (node (lf 2089211) (lf 8707709957593427836942) (lf 2089211) (lf 2089211))) (node (node (lf 2080612379) (lf 1144008874291871788) (lf 2080612379) (lf 2080612379)) (node (lf 67624193450027) (lf 105558217064476) (lf 67624193450027) (lf 67624193450027)) (node (lf 1663131) (lf 116009886548010) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 846770199171924010) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 801734195516145706) (lf 9463472261)) (node (lf 31338833174537) (lf 6715326490739862650896) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738222010417) (lf 9150359772062875484200) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257833) (lf 846751500763332616) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017453136196747268) (lf 79169333723152) (lf 1099008059235991600) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 837753097467166744) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 7379535399074901999670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679219) (lf 9002776796880513089548) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 116559171977244) (lf 12013756563) (lf 12013756563)) (node (lf 7852236837) (lf 9150539907251877609496) (lf 7852236837) (lf 7852236837)) (node (lf 974937) (lf 1144024264971223112) (lf 974937) (lf 974937)) (node (lf 16376496316) (lf 7674584206371291693076) (lf 16376496316) (lf 16376496316))) (node (node (lf 85837127663780156267462668) (lf 102265520750650) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911276715) (lf 1144027563506122780) (lf 105015911276715) (lf 105015911276715)) (node (lf 876645) (lf 1062965521945559082) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 1062952876890751036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 846770192461004842) (lf 9597689991)) (node (lf 92919873962120) (lf 6715389541134645952528) (lf 92919873962120) (lf 92919873962120)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 9002947931467330224136) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593097067841052682) (lf 900799095143686160) (lf 936852081955274808) (lf 9961593097067841052682)) (node (lf 12819161231) (lf 6346436649659320827928) (lf 12819161231) (lf 12819161231)) (node (lf 61028197556239) (lf 9371846809433940754486) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443547861) (lf 9002812825677532119052) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910023) (lf 107212987531294) (lf 1677910023) (lf 1677910023)) (node (lf 105015642742935) (lf 864783491727163420) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 9372062998708729348180) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 1062930883168043028) (lf 3187075) (lf 3187075))) (node (node (lf 10805829785) (lf 1144021520621748288) (lf 10805829785) (lf 10805829785)) (node (lf 4362575917) (lf 774706002426953758) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 801730896981262372) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605869320014209030) (lf 3309933) (lf 9003074050948594499626) (lf 79791760605869320014209030)) (node (lf 15772115115) (lf 9371765723749927010320) (lf 15772115115) (lf 15772115115)) (node (lf 5302198343) (lf 7600878308063751618604) (lf 5302198343) (lf 5302198343)) (node (lf 15906726061) (lf 8781316788803793485836) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 878288798956634136) (lf 8781532987974186729532) (lf 44533509398543)) (node (lf 1369129474381414416) (lf 6863008534118911098904) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388905489) (lf 9371810782835944980538) (lf 44535388905489) (lf 44535388905489)) (node (lf 2039929) (lf 8781505939988143390732) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 1144021519011135528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 837769590141796380) (lf 4362543145) (lf 4362543145)) (node (lf 16711885001) (lf 76971384438796) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 7231970434992514236436) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 1144027568137027662) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 7600896314765679738910) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 666607515399782408) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 846766893926121508) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 1098968476816965668) (lf 155659)) (node (lf 95119098552453) (lf 684626310076760080) (lf 95119098552453) (lf 95119098552453)) (node (lf 11732696719070832541726) (lf 864777994974527518) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15369543845) (lf 87970057420808) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 1062947375842476080) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 7822257235954015617040) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 7379535393577343860780) (lf 15503777927) (lf 15503777927)) (node (lf 69826438324303) (lf 87970325921804) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035244958226898321416) (lf 864774695634100248) (lf 8781713131959281877052) (lf 10035244958226898321416)) (node (lf 3959840787) (lf 7822239225953552613400) (lf 3959840787) (lf 3959840787)) (node (lf 14027448465) (lf 927843783054819386) (lf 14027448465) (lf 14027448465)) (node (lf 113643491687329514818043960) (lf 8707800028486463782924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832560971784) (lf 864785690951942188) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8120639513) (lf 954863182198259740) (lf 8120639513) (lf 8120639513)) (node (lf 761931) (lf 855760900584882188) (lf 761931) (lf 761931)) (node (lf 3440913) (lf 7674728321559367811092) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 9003083054849314373668) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 819734300642738192) (lf 15503515783) (lf 15503515783)) (node (lf 140200551866527) (lf 9371873817837565493278) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 765686706665242632) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3539327) (lf 936853181466918960) (lf 11476885643)) (node (lf 59926403915789) (lf 1143993478645645328) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 927836086473424940) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718415) (lf 8707601870102859120652) (lf 17114718415) (lf 17114718415))) (node (node (lf 936828446616682632) (lf 107214597963804) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852236851) (lf 900803493458673688) (lf 7852236851) (lf 7852236851)) (node (lf 102762089264516544363790356) (lf 954868679756578880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816747) (lf 87970862792724) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 900827140072210486) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 109956263641116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 950362886474530852) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 10737877040) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 936842186350526506) (lf 11074117765)) (node (lf 57727649128485) (lf 7600770206279531741200) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421857) (lf 837761894768394280) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835899561) (lf 7231970428395444469768) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774698310208405636) (lf 774708755769425936) (lf 1071954575231483954) (lf 774698310208405636)) (node (lf 1062952877763674276) (lf 954846689523630104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 9371783759039157452854) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 882782497342357516) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704491029) (lf 139648916504604) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950965997588) (lf 819741997224149020) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 974871) (lf 9371900862525073948744) (lf 974871) (lf 974871)) (node (lf 8523735103) (lf 765693303735009300) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777399822) (lf 1144021520219095098) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 6715371534432717832222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 6375800880) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 8560036937906308562980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1098971775351849002) (lf 1122313)) (node (lf 1400875) (lf 7600833256674315042832) (lf 1400875) (lf 1400875)) (node (lf 42336097181701) (lf 1144006672785178664) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040943819) (lf 720657313635139596) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 954852740864573456) (lf 1098982770468175928) (lf 13892722831)) (node (lf 130854635782310) (lf 9150341748868272947224) (lf 130854635782310) (lf 130854635782310)) (node (lf 131405666967695) (lf 7822347328837284118582) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800631) (lf 1044912086343680012) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 1116979577059827742) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 1116985074618007580) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385241) (lf 74772361183240) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 8707664924895688933396) (lf 3293443) (lf 3293443))) (node (node (lf 10805780625) (lf 1144024269602144328) (lf 10805780625) (lf 10805780625)) (node (lf 12953559227) (lf 6863008537417445982238) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 6936606350433440595976) (lf 7852597349) (lf 7852597349)) (node (lf 3522869) (lf 936838887815643172) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 8707709969688055742500) (lf 1204357)) (node (lf 8412490009117514285188) (lf 6715299469142098378768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117051) (lf 9371810767442782191646) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449927751) (lf 6272631650169745866760) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3449251) (lf 104457765847088) (lf 1138699)) (node (lf 59926403964965) (lf 864770298393133072) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 9371783753541599313964) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648386740300103758) (lf 1044923083876270092) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10035389090457605734408) (lf 107212584878104) (lf 9003074085033454960744) (lf 10035389090457605734408)) (node (lf 133602945163411) (lf 7379535382582227583000) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712273) (lf 7822347331036307374138) (lf 1712273) (lf 1712273)) (node (lf 1121531563521933528) (lf 9003074034455920082956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720660063086346376) (lf 94568939356204) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279021593) (lf 900822184887795740) (lf 66524279021593) (lf 66524279021593)) (node (lf 679963) (lf 738671708319547412) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 765702107344224292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 846767993437683750) (lf 2483101701)) (node (lf 26940786663461) (lf 79169937702928) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325151) (lf 6715389554328785485864) (lf 17114325151) (lf 17114325151)) (node (lf 66527500509225) (lf 74770549178376) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 15944059559941) (lf 3342721) (lf 1044942872669356080) (lf 15944059559941)) (node (lf 90673421238057828838834188) (lf 9150539902853831098384) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769540) (lf 7822347323339725979692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709713) (lf 6567806579146423091212) (lf 15906709713) (lf 15906709713))) (node (node (lf 1543675923) (lf 107215269134364) (lf 1543675923) (lf 1543675923)) (node (lf 4094107685) (lf 9371846792941266337816) (lf 4094107685) (lf 4094107685)) (node (lf 1098997070630109380) (lf 9150512907644345892928) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332141) (lf 6272631656766815633428) (lf 16846332141) (lf 16846332141))) (node (node (lf 12550627467) (lf 927848737836482614) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 1144024264971190300) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564335777) (lf 1098994318561935396) (lf 14564335777) (lf 14564335777)) (node (lf 3522847) (lf 129753110380592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 801734195918815274) (lf 13221798021)) (node (lf 31339370061833) (lf 6346436645261274316816) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953567392) (lf 7379562412976084877352) (lf 12953567392) (lf 12953567392)) (node (lf 136904835670185) (lf 8781496930589865377800) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 878301992559493136) (lf 8707718984583891894322) (lf 1171471)) (node (lf 1062952877763625100) (lf 6346391613663047041048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 7822284278442500816950) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121131093) (lf 1071933684510490636) (lf 8121131093) (lf 8121131093))) (node (node (lf 954846693886673028) (lf 774708756708950046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 86866519113756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 1144027563506122828) (lf 2023641) (lf 2023641)) (node (lf 140204511772862) (lf 7010528441314304147476) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 105014166282383) (lf 107215269232704) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 7822176178857304195102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 97862105366578) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 6936741473815424745508) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3260777) (lf 8707709972986590625834) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 6863008529720864587792) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115943859833552900) (lf 9150539916047970631720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 6567707499954620760076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 1116982327450206224) (lf 1099009158747635768) (lf 7600770206283894702214)) (node (lf 35737416605737) (lf 7084324427007554584600) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071971074416656526) (lf 9371900852629469298742) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712130743) (lf 7231970430594467725324) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 1144003926154002462) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 864785690750451740) (lf 3825655849) (lf 3825655849)) (node (lf 1777877) (lf 666609716234977292) (lf 1777877) (lf 1777877)) (node (lf 3547567) (lf 855765297222058004) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 136352529055820) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 7600878300367170224158) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8707493781512778776584) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 1098968476816900132) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 7674728330355460833316) (lf 1204359)) (node (lf 10847144912192706764834) (lf 684626313297985552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575583) (lf 9150485867354883948574) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 7674584199774221926408) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3187075) (lf 129749620293680) (lf 5033517067)) (node (lf 33538393350181) (lf 9371810759746200797200) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 7822284272944942678060) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 6272631652368769122316) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417992841) (lf 1116999920173121560) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089973376418857106) (lf 9150422813661565763608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679955) (lf 9371900854828492554298) (lf 679955) (lf 679955)) (node (lf 8523833403) (lf 78069084061710) (lf 8523833403) (lf 8523833403))) (node (node (lf 972865490711134344) (lf 954857689941966892) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064487979) (lf 1116994970222805020) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 116008409301012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 1062939682751217700) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 7231970444888118886438) (lf 4630618117)) (node (lf 31339370061863) (lf 1143993478645252112) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356228145) (lf 774711499985092648) (lf 35738356228145) (lf 35738356228145)) (node (lf 13282196222757367775272) (lf 1044909887320358920) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 42333143932933) (lf 684626312694005776) (lf 1071971067906097200) (lf 42333143932933)) (node (lf 103915460059277) (lf 756688302966538264) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443753096) (lf 9371900847131911159852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15973843152) (lf 7231889365801174908940) (lf 15973843152) (lf 15973843152))) (node (node (lf 10134659219) (lf 13086851100) (lf 10134659219) (lf 10134659219)) (node (lf 7852204069) (lf 7822347312344609701912) (lf 7852204069) (lf 7852204069)) (node (lf 1098995421161226388) (lf 9372062987713613070400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16779215084) (lf 6936714443421567451156) (lf 16779215084) (lf 16779215084))) (node (node (lf 10478164980977407000588) (lf 864793393975787578) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001394393267) (lf 139646433067036) (lf 138001394393267) (lf 138001394393267)) (node (lf 1704096) (lf 950362886877184042) (lf 1704096) (lf 1704096)) (node (lf 3309861) (lf 1098976176351641650) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 8560090984400371990570) (lf 2617319431)) (node (lf 128104447402149) (lf 756683907336044560) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 9150449844055423057960) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 8560226073697495678984) (lf 8255299691) (lf 8255299691))) (node (node (lf 43432789794827) (lf 864780748316999696) (lf 8781713126461723738162) (lf 43432789794827)) (node (lf 12819193999) (lf 7822131139562495524888) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114897932) (lf 7600959378354602573878) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712114405) (lf 7010564465713276665868) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1144001175226662940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 9150539936938691559502) (lf 1728663) (lf 1728663)) (node (lf 25770836032) (lf 81367618945044) (lf 25770836032) (lf 25770836032))) (node (node (lf 855771900802154638) (lf 1116998271643877440) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 1990891) (lf 1062965523153518652) (lf 1990891) (lf 1990891)) (node (lf 3309873) (lf 8707628904894762926116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79790579942186610048679940) (lf 3195245) (lf 7674728333653995716650) (lf 79790579942186610048679940)) (node (lf 102815948431499) (lf 7600878292670588829712) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 7084369473998944649260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639370194860933164) (lf 7231790286609372577804) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44531361898509) (lf 1143993478645571600) (lf 7674728343549600366652) (lf 44531361898509)) (node (lf 11215908654132547092496) (lf 7822194189957278826520) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523156041) (lf 7600923351756606799930) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 8781496932788888633356) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 864783498371137576) (lf 1253401) (lf 1253401)) (node (lf 66524816023607) (lf 954857684640038940) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777865) (lf 950349690724188172) (lf 1777865) (lf 1777865)) (node (lf 3293449) (lf 1062930883168108564) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 954876383787122766) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 7084387480700872769566) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443580645) (lf 7674485120582419595272) (lf 16443580645) (lf 16443580645)) (node (lf 3440955) (lf 8707664933691781955620) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335435) (lf 3375433) (lf 8707908128071660404772) (lf 1335435)) (node (lf 15503532199) (lf 9371630615761105649680) (lf 15503532199) (lf 15503532199)) (node (lf 105015911309471) (lf 1116979577060163614) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3383707) (lf 936852081955274800) (lf 13624254603)) (node (lf 59927477755949) (lf 9371846788543219826704) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135164195684672269221896) (lf 7600959372857044434988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2089199) (lf 6936714439023520940044) (lf 2089199) (lf 2089199))) (node (node (lf 114908697043081) (lf 92369915805724) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825623061) (lf 7600923333064909127704) (lf 3825623061) (lf 3825623061)) (node (lf 1728659) (lf 7822320312737077985344) (lf 1728659) (lf 1728659)) (node (lf 2056435) (lf 738678309751390228) (lf 2056435) (lf 2056435))) (node (node (lf 1946378259) (lf 1144021519279570988) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949035) (lf 927847081589604380) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056347) (lf 950352990869733412) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 882798996190953514) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 93462246850602) (lf 10000343173)) (node (lf 57728185999399) (lf 6862900443329807499280) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575929) (lf 9371720700947792756776) (lf 4362575929) (lf 4362575929)) (node (lf 136904835915977) (lf 855758700152291336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743115) (lf 107212047613968) (lf 846774590507515954) (lf 95117487743115)) (node (lf 130304812884133) (lf 864774695634042904) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 837769591349788726) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 801717702841729036) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 116561319460892) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 9371900836136794882072) (lf 7852236821) (lf 7852236821)) (node (lf 729111) (lf 7822347338732888768584) (lf 729111) (lf 729111)) (node (lf 2089087) (lf 8707601874500905631764) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038557708) (lf 107214866579514) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015911211163) (lf 1117009263874179100) (lf 105015911211163) (lf 105015911211163)) (node (lf 876647) (lf 1098994318964588586) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 6272640672762163413028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 855777391849963562) (lf 11208302727)) (node (lf 127554691580068) (lf 6862963493724590800912) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663171) (lf 9150485872852442087464) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 720654015100207116) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067841052678) (lf 900827137522073616) (lf 1062952873400696888) (lf 9961593097067841052678)) (node (lf 16040583335) (lf 6862945483724127797272) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465414) (lf 927841584031563830) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117027414004498644) (lf 846753699786588172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691192343) (lf 927831144039825438) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 900812289282998300) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004269683425430) (lf 630578720192692232) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195139) (lf 1098959680723877908) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910161) (lf 109964249628744) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362575901) (lf 7600833264370896437278) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 6272523563778688778248) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 90163711967268) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014209028) (lf 3162479) (lf 97860293378096) (lf 79791760605869320014209028)) (node (lf 8633913990596238000266) (lf 7084387473004291375120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217785703672605851654) (lf 7822239236948668891180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 9002677717688710758412) (lf 1941733) (lf 1941733))) (node (node (lf 26939175837705) (lf 774708756306296856) (lf 8560226102284798001212) (lf 26939175837705)) (node (lf 1369129474381381648) (lf 7084369463003828371480) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1513254010118275088) (lf 900822185156345914) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131113) (lf 9002866868873060663308) (lf 8121131113) (lf 8121131113))) (node (node (lf 10330573011789929414664) (lf 819749701120606252) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 864791188308672540) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 116007872430092) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 8707709960891962720276) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1117009266760155220) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 7822257243650597011486) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 6936642379230459625480) (lf 15906676933) (lf 15906676933)) (node (lf 3211583) (lf 855774093315080228) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p34238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f48b382b5057e38ec71683971c9110f610981f704d208440258e03008e37b4014827705021d947298455045217c419f8e4905620afc7168e590c12024c267826d22d61dea134c2770c0a39741348ded057a35b2134c2770502084c30082691c5a396430485e30eca394c1148093099e19e213bc2131c6a07dc106820b0c02011c72c87690ec1084e1148207072207dc13b8e41087a38ec2f68e5d0672084a2f6c1f722b9084e701804b0276084c2e48316878b07dc8ad42779c8217b471d8229040e0e440fb82771cb20afc72483310666380c72e82798276459a13bc2791c5a0a042f68e3b04ee392415e8ded0126195411483c48bdb08a41408279040e38b41cb8e49057a37b404982bf1cb217b472046798cf221d43ae87c304d917b67168655078b45e413642798562392413b8e511c7509de13b813b0bd909de1148207072207dc8c2426f912e1eea114c1f703e607d47168e3b04de39043bf82090562392419883331c06397409d91670d8609dc13c83bd078a0f0c114477f9c8207d471d81f31c5a07dc8af8e03009604ec10985c90c0a0c5c72e83b306663922137c1f31c5a07dc13782690c020ad4106426f83ea38ec0f98e2d03ee0a048b7820a84d302f43b0826f1cb9081e71a81f7040e09a4140820d041618040238e590ed30a846f64269840e07dc1348601041a084415f804b1c9217b68bd8e0284d3081c05e8e5d0ec209bc7168e590bda448c43a875d0f8609a23b2c1f7009e181c1084761817a39740fb820b009645fc7014609817a397472c8e3503ee194c32a8e5b1c5a09bc8b2820b1ca6011c6f682db099e4562137c2b11ad902f672c81f70c0a08341088029008e013c0258ded1ca6380c05e865504dd02f672c85ef099e115433c887910fa1d943b488190efe11bc0a380bd012609be8c08e2c840f38d4116826f1c76390418d831f0642182421e8e491c0639747168281040e0af415f82691bda39643e187c50caa1d743b087d110ea1ef488982f90cf20db42dd85e5042e395c12b8e228f7f1d943df476d8b861db4433443d83ee0c7c1908e03087a3972889c4cf0cce394a728ce410c1307dc18d831f064239247018e5d056210f60258605042509be71a81f70c12380c025813b04de084c2e486010c0a0c5c72c8e5d087a3944144829f22c238b2728c22d05f21f443ae87c30cbe38b41d98d6da226392232fc65504d510f63048e0303ee012c13782130b92181472e813b062e38d48898e49075a394421b8e4084df09bc72043598cbe19842d0426fa31638b413487c30eba1f441378281045a38d41ac8e49075a46321acc281045a38d421e82f884d30a041348e3484df462c71682810c12380c09d81f722ce397472083331c920af415f8ded1cb2024c32a826f0f861f143ae87610fa21ef4720813b03ee0c5c36385dd0622012c1168e351ada0d648c6ce511bef10dc17c4d6d869235b4711821500a601640138df7014a02842d0518b8c12380c09d81f7056239248c59185a2ce46128c5c2b11c9208241de83c5078609dc13c82290d8646128c4c2f9230f1eec44b87d0a30b3974889c3331c8108a60fb91130276012c6b682292307117c2d042298bc2009c11485e1004e1be40b9c17306d118263048e2d22be46061588e4922f70cc4720515f83ee457a8b7c0471bda003471a81f7053a0a847248e59076645ba304c609069245ec8be8e5d22ff0ce4720517d83ee18143618213001e0c52304c60922f745ec720426984d209ac6f68655058239628bdc2810662392415e82bf1bda3964049865504de45e63e1875d0fa208b471a844305f1182672083390c123972134c093050e09a2304c22d1c6a07dc30286c30426003c0098029008e013c18a8ded1ca6024c14382690f861f143ae87610f7a182410d8e228c13115410b85bb0c1218443bd85e11cb6133c32e8e58a2ef22643e251758e6a39628b9c1f7042545c622d804f0c0e11d28b7c66304fd45b60fb85fb041945ae44b87c28fb722643ed477d8efa45a64438818a2cf1b0c18b516583ee013c303820e8f6b221c3da51638cda02a413f515fa2be39028b0c3b31c91457e198831f0672392471d8e5d0766457630286c3062e003c109477b8ef6205405e814708dd456e1888313001e172410951599bda37dc09380f514c9455e2b785b2a2ab07cc02c8218a2a71e0c8a8c89f0f49453e2ff8736a29b1b0c36f50e98dfe1c04874514b8b5e1d342cd84eaa29322448a3c885104945162bb850b0b65450e28c856f0abd450611d822f1c311cb62bc85b4896f1cb439585e0896712dc2a684b28ccf116c296860308f1199633386650b4118e644d88468c6f18e42dd8636a27f169429381b7227b212489dc88f0f3944e61ef8381088944de25d84d2a26b1c842f0513383d22d2a898c5770a0216c2897c72304e60fa41e64481890213c2896c7290ea144ae2d6856d02b60e340e49129830a449e3d2889f0f1944963d68863114906660d183d90749063e0cc8551031d0f261dc80a704fd0f1e1e4859f078d448e32a8676a24316b40ce85828d0719f434185e0a23f06ac0e9511d86da0fc488dc30506a5160e1fb809e8a73144429c85830a51446688c837f06e2334288ccb2306da2c2204fc1650389026e04d809f0b41445e2ed85c7222b012c109511382760c52888c1ef0409) (ReplayFast.packedGroup 6 0x50c0c091130f1a1e3c365889f11361e943cd91750372470c6184849986625cc61e91f115ba0e344248a4f0b6a15dc61a808b00e23822424c6a702e225d46188c3312e630f48f88add0ada2d648a285b5186a15bc61d85110b4a050c8d6879d111e21242938463186d47ee31c888a882b1c7437b84150e9d47e60d28353074a47de3f587f591361fd28fac51108c614923f4c89f0fd147ce18290c0a3e315ec2da46a58d4a478a8f7c47d23d7227c4288548a3c71bc437a85e098731424617c5770b6120464098810907b221441e46a7985e2d648f18c3912e630f4353856103d6293c0f18bc50b5a06740b285770af615bc61a8add187601c41bd85a50286444c8f581848d4f078c5e281eb149e07a456e8973187a0dec2b68165033a16b42d891ef187e1c740a081810f1a227c3d2809f03860fbc06a86a70ea147be4b98c3d06f615b40b285ad0806027c3d28509113e30d43c691e980e2061261ccb59185e30cc61c91e9178a153c4b98c3d18661d540468c3e987330bc6198b5923de2f1489087ab110a20f42d68c38a3df30bc4b98c3d18660ddc8f181dd03c2293c56e8b590b62142461b80c9186a022c8f6c0b300e237928f5c78d0d96227c3d2809f23820ff461851e98ac205944b98c3d06ee44843d2889f0f1a15ec2b78add1876479e0a18180a2371b941b9911a889b0f9c22651e592e61d5461e51e396b225cc61e8c2f0b6a15ec2b78add1876057c1bd91e18b4a050c8efc6cf2225477628785b68837106c8edc71d23b31a7c3a851d792e630f43aa8c32a3ab0c140cc51d38136009a283c50709e14746377870ca3830f9c8e051cf8a8a05fa8c2c7a50f4e227c44d8799108a216c0db91850a4d4736038817e8353104c0d4805d03ad06a620991950352069c01351358c86178433d87210e6d396e206911e8f5f204c3d74975883e447a4b9ce5b0e1625cc4ba85790c8618ec2d8870d0d5e1ba489a8736a3971ea41a991c9911e1fb28e3c88f0f21471637686e90bc130e62d884f50a1e140c2848a4f186e30e461a84bb01aa11f427051c387a247063918738a37f02cc2b5807108fa357c0c291bd8a921e3444f88508e4f469c0e247258e4e1c942f051bb808a053400e80caa373146429951b782ca45d28dac80f1c82071a8d9c5190a5d46c637585790e1946be09d8310a35b068c1ea81b8a35706e48d4ce3b0f1d388e0ce815b1c4607128d3d12703010236217919c8117022c005808ca34b1c7439c519b8dd6466a72dce5b187e1bac4b9897523371b4c36b871d23351a9e3538c38a347050c729c5111ca5468618287ad0332218c3fd519f8dd6467638e874ea3371d348ccc6930d2e17828cbc37106a54656209817103a5457e0ee85b4a22b218c3d081b89cb72d648af8c33222a2f1436c8c3b07be396a8c7c37f231d444e2b385112225464e72e85288fe3204c3f8519190c6203a8c7c5110ace056c0a281810f1a1e3c44f889b0f4a211c0e2858b0a51457e8af8b58a31b1bbc8c5c57d0c921c428afd15f0e5946162638596913b227c44e515fa22a2f1436c8c3b0b561b2c0ce85a50a2207ac8af81e9149e2b742b3815b0a52211c424889b111e1e9c3c7879d038605fc8c0c0f3036d4456396911503c630ca88ac72d0db230ec3658b5907be44528bfc185066205fa13ec27d0bc145ee112836aa2f315cc2da4421884221b28bac5ad07e606940e2516f83c61cb28b0c0b300e2376a8afc5790b4a144409f814315ba07a40c9818f0b72157403384f5186e1c4431384ad186a158c231852522bb128c8adc84722b3226c4105155828e06e2891c88f1091396e1fd8e5aa22b051c2d2851103ba078456e8a4f0ace14a4424888f0f3a06fc0598c36a22714a40c08e5d908e226c3c74e5b8b56169428886cb033a051c0dc879b0f3a226c44787a71092071429f85289cb31ca4375840f0e9d395e423889b0f4d394e2948849111e1e740dc4e518da61b5c2f04e4190c61eb271dc89b0f3538d60ce91211c4706e470bc7a5113e1e62701c169223d35b62b9870c835306a40e942058076081243cc38d0ada061243ac07b0f771eec44b87708c47188c310855e90db1ca4433c6f70e9d206602280ca8f8b218c3ca47c38ab612c2389c7b311321f4c17d465f83f6027415b827e8a5b14b43898e3a8a5b14b443342f78afa1c3215dc663013a0aec13f421385ee084c3d9452d9c8202f470b852d0f8a38b2296c819072238d405e8e170506390412181ef066a0cdc7018e5d0a5a21b410287b1112e1f0c32f917490db02f44368e16819b029c2d040c981920034066486d8be6199c72947c587661f12433ce41017a385c19a83371c06397413cc1fd04f1206672080bd1c2e1f161978e488eff19643b7477b8a9a153c8a5476f812a09b23b4c09b01951d8613787b08cef1d1c345452d817a385c014803b0072394c701852d0276054a329c6530ced1c4e05e8e17063a3902333c04d0ccd1c2e385854f0e2506be443886c835b06bc0d680268ebf1f1c3df91548eb71d6c004475d8ebe002233cc60b0c61195633585a08c131ccc04d45e3a30e0bfa23cc1f7222910f63b7879684ef116c23c406580ca157a134c67705f2084c43b422983ee011c15e820a842722643e9420d8c0a081e0fb820c817b07dc11482070722084c13b828104d20844007843d1cba)) (q (ReplayFast.packedGroup 6 0x140c910922b06fa0324391924d07de2b7490e8ec0a45729b49159248a4431c8c17a922114d920de1b19239247a061c1fd857b0b6213d439681e7033a30e428180c9106e49241be924d833a16b4926889f0f4a44840e380d518fa329c20e80b31dc1493640383df08894926532837d07be49342d39249088920de1fd819d05ea298c5338a6507be11f42d384bb249a06e43cc889f106d493609f814712e629a241bc5ad0f4a20dc42c81c509be150c3a08596a49306e4923ce3b101148f62bd85b10b6a079c92384f5030e48e42d683631872140c9248a6b194632c465582f501aa11f425d923d187d492661c818724720d8c924924f05ea01cc925889f0f4a448492680d524a330f40868823111e1e1a927d22919494936659842118f9492e039881f0f0630f408780b3194d49269148a6ca48f061c91c836307f616c40ce85ad0a061d54922ca6b196232ac921c2f501aa071c8a98c3ea36b0bd406a91b5088948e60c381c10e460d8c91c85331932483639685790f2b07b428785b08a672bbc0ad819d0b5a07042b68d630f1a1e3c3c98795113e226c44288630f4a1e6c4128893038a0fbc577838f0ada14cc921854f0ade1d3c64b8c9b0b4a050c90683d10371490e57785b50b6207b427a850b0a0a324464a8075248311f42505239830e0d8c91c872d03ce29842bd85b1247f13d42d68c390a06324464a8c9300e6035423e84bb0166042491ec4e1247738fc3c1523999320d8c9078186a3ff169c8ff520f8af616d42d881e714c213d42d68c390a0648dc6488c951926207c06a847d0976227c90752379872140c6488c3d19291e5e2d28796a46b15cc4b952338b5a31e457580750712056c61b81849ca7169472952318b021c32917c1471ca548b6375870ca4570fbc56e4767801221843b352298e464882913c5f50bc148960ad8180a44702ac0935221884a476290fc6a90e794876536921b816632b290cca5d016631ea90bc13f0371027e2d68403013d485634f874ca4130fbc8ec4d6382b60e3c52747978a22051c6b1418786c6061c5ec87970af216c41ef850f14760bd490484f518722f6c5ee80730b4e02cc08781bf242738ec3c25209827e051c904511fa28e1e4a61dc5a718751e5e0c38be317b20d8c436911f03da28ec3cb85b6a23f061c5f1886d159e2f641b1838b223d2136431884ca23f15b461c850f17b616c403a856f17c214442d2814302fa1e3c44d88471ac71b3c294486d97c62f641b1857b0b6a16c40f38a3b0f2f0bd427a8c390a062f6c5ef8bdd00e630f40598827021e1e2e409878a830f0d8c0c3837d223e1cb40f081dd030e06ac3918797083e48140b8886d1ac548460be9193a38e1e1a6b1c3630af21bbc8c982f5019e16c427a8c390a06022c29780c9021a1e0c44f88371ac535960a0817c9ac735946b18de10b42157c05984b908f613846535193819e16c41b18a0d14da16ac0a09192a41f20dc270519389ea30e42818a6314ce299403a847d097605f4270878d1c7f227c41b4797a23e1cb40f081dd030e1c8c1b1842315ba1e5c1b18a0d14ba29b41fc8c390116298c03a8e3ea23f061c1b1837d030e1c8c9058423223e07848c983630f2f0bd43cb519394d647643aa8a6c8f2f30e43cb511fa23e15442da479786c6022c717852f80de01cc578418786c614bc64c872d03ba2bbc1c1852f19321cb40ee8aef06c60784530806f0af226144c481ab0e461e5c8c9873682fb061c29f817ca3271c3438585550dda1ba42fa85a10cc217823cbc6cb0db2325c0a085110b4a159c8c981868a5f06ac391836324162bbc2b6838f084614bc64d874f0ea221b42a7855d0aaa1a1463b85b103b216840af84f509ce033c25c8a4f192a1e5c2d484e3102620fa297d20b15de1c8c0a0838f0ada14bc4498c3910c632443ca8075030d14ce3178c39192114be37189891872324431787070d961b3c39b8c970cfe14642b785330a5e013423a520d8dc61ce43658c390e0e18bc648520b83ba47c2904c97317c1479e2ca8589037147963a39098a3af471c40549738a3225ca89dc5110aca051c36785a50a5130fe05984f9021530f6317856900e611f427d84a0987702cc0df4c338aa215743864c318166051c73a4bc58dda18ec3844b598abe1c24324848895bb1bac3a74a4f828206024bac141222525ce36c85328e4f159c8f346a78cfe17821b1cc3318620d8c5278b5903c62f140ce85ad03d22b740ad8973187a15b44ba84470d4e47f461f8387028210043934c37a24e0712619ca4f07ce25d2527cc330d4e479461f842b8dee1c74215874e92eb1a9c5278c3f082a2d6489d8add18661a9c5278c3f0dee1c7461b874f0ade10b461d8975178944ee2bd8c378d4e293c61f86f70e3a16c43a686ab0e7530d68d48180949f0d8c8eb8b5903c62f140ce81e915ba056c4b98c3d0ada07ac5278c39028230d40388c3702fe169c0598791227606da903c6cb0e7148160b8920383560762900c1a307b205040dc45598ab615641b251ff816606da226c6d50bc10d8e1b183d116b2113461881a312e630f42da85610ade30ec424c1470b4a1b3c72943639092112c353841110910d861b0855d06c5113642486a7081211328fec6f72339212661991f115ba2d644248bc512ea30ec8e1c56f0b6925d60ad819d12e630f41c6856d0b4a) (ReplayFast.packedGroup 6 0x207423f40098ed600223b1c7630011491e0b281c58b5a0712922c01d062d160e2d6858290a31604428524383d647728d7c1fd235d1dfe0f9877ea47f18148a6516783fa459a108c1f7042111c622d847088ef116c23b46c98a3a1b221e4c1fb0791083e0fb820e841707dc105422b83f208aa29bc5190a6d14c628c85308a6b146429a44c188be1302239c45b08e511d622d847489131174244427f83f609fa18bc1fd062d0c660fe8318862b07f418a431183fa0c42189c1fd0625481620f9204857707ec15d516383f6458a89ac70d0e162f143749134a46f05c421481d8a4670fbc4c2522b8906157a90fc1c30b26138290ec1230115466636e86d52331485638e842ca3bf05148ef520f8cf6478a904c33906823ff28fdc7f50f4d475e375808ca36f1bac388483390c620ca8dac6270d961c2a8acc47d226e127c8ac882ca34305ac0ca48478e52211a8c8d15b0939452e8fd87069c0746ac0be498983ba380a4c2c5ad02b607124b9c5a5028646b21c5c7210e3e17820c3c38b0af2061a411c88f1045149e2888143235a44f4293486da43e1c2a3f6c075071235a20c3c38b030e1e9638e86eb2429061e61c81868f3711148eb81848f2319fc3f641878a660d8c3d2837d10da061c6528afb00ea1e54928808b019248746f241878a660fd43ca853307aa068c1b1838b06fa061c2d8925109ea022c3c883ed0f36492429784291c891e6e17a8a0d14c610a403a8e448f230f543cd82f50a5e1114405880d111e22143c88789021e02cc90c8af3193a057c2b581848f3728345318a6514ba15ac03a85a702be35a40c28a690f1e25cc44d813f0f3646b2436c5330f4a0d8c0c38aed190e01d43ca92510116297c64480c905ea02cc6f047a58a660d8c1be8363030e14cc1c5898507aa1e942d8920b09ea143c5f283f310d91e961b181870a660e2c4c283d5034616ac38b83f5241616c428785030f4a1bbc388870d07da18ec32186af0da6423439d82f50e42231c46485e08f4b0324218898905ea1114403889f0f4a3b8405992190b062f724c4ca6714ba28ec53285830b4e12ec3d38e35113604fc42d89730b2e144453447ad8f5a46442224985991e26142d5872d0b6206741fd81e70a06297c645924319110e2e299818706c60e2c2a78d63131138269238444931315dc4c447a390261e8a4c4c57b131215bc927914b0eaa2be46518e091969452e57d8ca5196e382603a8d698b4a050c0be91a923590e2e61c838a986f0f4439c438b87161e546428c3698ef01d45314c3786c614cc1c5924f24a2022c0648c3714d632ac57c806f0166379261bc0c90eaa2bec6528a6d243a01d417a8de090db29b417a8a6d088a2034442878924551fb633d85e0871730e4299818706c61fb46518c870b6a16c4905838b03460f540f3850317b6298c64f85ad07e646d23f6cc770a66061c1b185b50b62482c0f3850310da16b40ce87ed191a29ac6588cab07e6490a3f6c19d0b5a13d41c5862f0ad2358c37086f71ad21fb461b85830f4a227c403924b088a0f5452f4c3798fa30dc52e47ed85ea297c5338a5d08fa46dc0b287a50f52227c447881f0fda128411c83569ad31c749044d638e3a485264dc88f0fda4472642c71d10f531de2998c7719461d546524c7786c6061c2998989034616c490584f50a1e140c43685ad07e649143aa8a6d19660bd461bc0d5247126266468755191d26169058bd690f71a7c91947dd910e1f72316c79d238e05f2299c5330af216c427a8c3715de1bf40c38c85034626144c483631872143c2818c9114c2022c64a8c93019215ac03a85a90b4e02cc25d8d5f0eb222b4441887b0c5a165c38a871719361bac8cd874d0d5a1c22316c4bb08fa16a442d88591136227c41088391056128426f84d50c5a194a61bc5330b020d8c39685b12416079c5ec923f14c1293e38b81a32342027a428c6ef0e21209638b83ff23a914ce1b18c99241e2bbc1c7856d1872324403a8c3719361c742998bd9085a494463b8a6101161b940af8d691ace293c704878d0f26227c4428851104a152491b8c3d08f616c464a854f0d3a452a61bc363030e32649078aef0ada32140d185ab0e2e49549288bd91ac6056c2008c36a4ab2bbc1b18c39192201d41c78a610116495491b8503103e325464980c9113e169c25d80b310b2357c2cb52558b6215bc64b85a5028605f43c7889b0f3606dc0598c92a4a307848ee523d91361e6c900520fa4162f6464c920f06c548e6039925090cf189c383442d885a219a919c42f0ea12b7671f881e890303b424048378a22149a3cbc0b30375061e0c381c1106e48343cb4847884a1d3a3cbc363247220dc0c381c118721e542a785610ade48f4919924f0e46495456e819d0b5a44e44038809113e226c3d28847038a1e5c0ad8af6a467493c391923324ab0fbc3a78afb197232dc0ad91e0a467493c56e819d0b5a4954919842115f632dc367918ea4ab06742d6858302ca1b943d287a9113e223c3c688450fda1e5c1ab8af7047221e291ec187038220dc91e879495bb0f7c56e47958f2a16d2929c50f03d9493e1c5838915f148f62b78837030e48f491c524d8b4a25d291ec3fb07be1d5456ec5ad15f232d40a085a51c4520de91c818706c648f441b8adca457329490e922180e6043a56ec72d03ce15ec2d8819d0e46))) (q (q (ReplayFast.packedGroup 6 0x67464985a7016630e464884fd192e487c2818c95097611f406a84e1107238ec41681b7253244da64bc53303ce29846498c3919222dbc05981dd17b2067464b92e38ac64b8a972d1b923661cdc0a592c6a40f1b941b9870689471c742d3819d08c6219409f92070f4e208424e84a30a8a019c0e2819507de15743a752079c7618e40dd852507a2481a971c463028e21928a4d1490e0d4b863a6874f0d0a0fbc96784e4a5bf067404f52dd9c7e138296dc19d03894b66244855ea4c3035493052d781aa388a26bc52524ba135a96ac5a3226e497429252d38166118c74552d1900a20aa967c83f0f5e071a966c79922a238fc956d2ad03854b2e8a881c6a593180c23852c78cfe11d2962c38b0e6d4b0e2c884d4a41f19fc90752c18976201295fc0d5038d4af623e913ea577160495cc64b0e214ade0ec80eb81d203ac01352b58d0e09a2959c71d25631bac3a646c98ce21cda186c30d0d91191e32385e0a55f181c13b52ad8a8a138264cc3fd034a491a577c6e9062522662c981c28a672bbc44c8a610a662dbc64c8c39192216d42db80710ade13d42818c97192632542d292ab8166118c8ac52a99c7606da953c7230e754a1e0599286a54b057c1bd8726993314cc577856d0e5a3262951c46109a5457623185a322ba20da950c40113094a7e0248474a52b056c06a817f2527471c93b52398132031a73cc64b0e15260e23e80d5130649da4c3d2390a51260e41184a08b5f15dc2da453391322984299822d15de261c4c18e7909ea4a5464880710ad62dbc2d785031926325405985a722b211842318467192e05048d986d919320e1c0be878f0f2638ec3c481b7033e4a4a94ec49f104649da94dc15f06f61b949358d7d23794a66230813f0a614a5e2a28184a52b142473c52938212043c06980d105f21d9c3eb529189aa4a3e418879ea41348240be488582b60354442528b884e4a2a946c085002e0532945c7290e9d4a2641e87aa9cf322645308aef1872487c64b8c9316de03240a180b31cf130de61b81b8a50f169c71d882d036e4a162c984d2a507011406152819cba05f2110c429044149fe04d80c68a9315248a384a09cf3325c649889914c22bbc648807109fa118c6f68e791e0200fc239527d807e021293dc01d029949e6251915ba2b6149293bc7a91076221293ac75b0f6149ce2b992350db204fc8d9817f08c249c62a2849e89d3199427484c0a4df2f141c58738a4db057c1b88184a4d7057c1bd81849c4711f4270489b808611ca387c5fd0e1d226644c84f50b6e324c44c84f515de07845ec8b6f02b6169c61c9269192232642d8856b0ade325c0a1889b1c4549a62bc85b0a4cf15342d8526582b606740e152638e661682930c1b71c2e070a92fc463106e134492ec831109546462d191909133143c44c519188c6464441b4899913216da92dc6270e1d49663018474a4af118c7c352558af216e2109c2132221493e25d84e0a497164c27048998a1e2262911c5a702861c9c23188ae90fb21f42f245c38ece170a44ccaef113232641c38b6f2496226464c922303c22f64577815b0ada06143c786392275492e5b78899193207845ec922311372bbc0ad80670b4a050c44d83870e4d226e0ce878d0f1e454471d889aa49317e423a52399cba05fa917c21b05d9488e90f8c968443086c1b44173844205ca90fc56f0b6148263808528a39f013c3039172a3471c743a6518fa3321d3289fc4bb09bd22662998899227e22642b985b0a27f142c36c913ea28338fc26f513f8ae61c2c8d991b90c8e44ce0268474913f038c902489996de2bbc64b85670b4a050c44f8899192607842858bd91922056c711c46302fe22be72e88369133227c5b78aef192e050c2d285670a66324c44c80811922118c41b884b109e451c21e91cf093d22b610d8360913f325c0338c930a1e22665b78aef028616942b38533113220dc422884f22a21e8c0f08bd9033a056c44dc1c3036e033c911489988c2118c648864f0965225e33886b2911f17e423845338a662dba446c03f008614c2443c4d109be38fc41548858b52487a441c4fb247121fe2d2922e835305c40d448778b5a388a439c5a523452196288913e90c716b48c746778c1619da329c33f241108162f982048bcb1794329476f83e21dba430c2392281204e0ee9132838f16b40e3421583e20852184c1f5061108660f88218842f07c410b426d83e609b2135c1f304d509c60f9827088d71154235446d88aa11b2237c45508dd14ae288852a89c316a427045298a2214a2292c5110a49072e2d681ca838716b40e141c98b5a07223a4c5ab0e9113962d484e489bf16a426f44e38b52138a3fec8130ff91f9e40987e68f43218c3d04763910e1d8a3bac8870ee91d7644c875c902f226440b47b391321eca42fc89910ed20c644288308f9f22143e74789910a1e223b5c88f0ed5214e447888c8fc7223c3f14829913620a2416c89b10591f8644d87e0900b227c42947f3913e1fca25ec805097911fe402847e90bb2014457485b900a21ca421c8051085206e402881a90832184420477790c21dda42cc8831159200644188008eb7225c3ad4857912e21fa3c0c8970f01170e43285c28b2f217c2cb485590ba165a429c8590b2d20a642d85968a9321542a4481d90ae15223b5c8530a9112f641484bc88ff) (ReplayFast.packedGroup 6 0x1d3c352c6a50ea14cf632686b883ab06ac0ea533b85363f42987c081261d069e8fd83a482db069c0b681d2881b10340ea484da276051c1ec830510994ce614c82a71eb94cde319807b10e31ddc4384c35986a480299ac03d01894cce25d84e2a66302cc2318e76a62f1a0439d47efa62e1fbc64c43cb8e460f2a919c15f2465325639c8c950e754cbe038817ca65b02cc96a532b8a0a16da994c15f02b62d1a993c6e50dc62e2a992c41701c6075a991c5ab0b522ab28f7c5a923dd4c8641186ff093915262d4847d0a91452e2b2914b0a5125d62d2815f12e94c7e0ce8984a63b1a0439e531b8ada01c4935531782ca4c5a98cc4c10b411fbe72087ee89af168c23184d6a62f0ff488d531588fa4a52989c529109b21341a15311912a3b44146904ca61f193428684b2a61b1a0416751a7a34e4c3c986904105463ab2987c28305320a5c759530d85160a3476151a7a34e3f8474c82911f91469e8d38e97053a3f3a985c28305360a5c837530185160a3c85151a7850e0a1474f489585060a6475e48898ba21b7a3f8d0a51da20a448264491809612363029172830714442468845109e18e48f5843d1116060c24887068a731a04163452b82b6469c4c2448f8fe22072246c5110a7214ac24781830f1a10f48f588950919123e247849723d62224383529580e24a5230bc5a30a51185630b86150abd4bd627682e309d51db62fb876ca5e31a0406342c18c020b048b952c58dc61b9453e52ab82be060294ec463106d1f1606a87c4a467056c5f951f788c64b528c5c5030b6d461620582730799213642687e4a2bb057c789c30507fe1b9c41291f706a537ce8bb87d28f8b397c6f980ff1e25102629987c508122bdc0f581e314d22f840ce815b187232842b58071028205fc3c691510386033c06a8caf0a062bb6350852fa4ce13c223dc14125e910263e285330b4a07ac0f18409141a2b3c0ce847b15f62bb4575852f15f2051c89d884f0f4606dc0598af295db30e457885630b5a14440b292df0dce1e9c3d486390ed611f457a850324d244ec57c447b83c62b3c48088ff082a21b45758af90d9e11ea297c579260a1bbc365918b0e222bcc57886270c96118c27e856306c614bc93c447b8dca15940b285ad0a222bb43d387a90c72214c3b5852508f6118463b8af10aee142425786270c9a1c1c1bc836298ef118c5794aed82ca071464c83ef25e22bb2452ce3b0375102629981e303d61f142d281430ace30e44528c7708122f8c51d8bdb00e21b3c294884f087a0e1c0be4c818d0a1aca204cc770ace32049198408991b056c53087a90e02471c3934c81882a29b465c86cf2301229661c856703c607ac4528c8d1902056c98586cb2382457438087270f1a454453092df18e945762b39184991b30e42b381e303d6169493484f50a06323451d8bdb17ba2f7c03892aa991b15e493488a50ace050c0f585a5033a056c98586cb191a1c2c32586af06c61cf403783d1235605fa646c8c7119244d2452cc390ace078c0f5915d114a32065ea8be317b6057c1bd922317b922960a185a5033a056c45291810d9647043678c811972323438e83fd0e720f4443b515d83c61bf42bc9269253a4c048c086cb178a1c2c91686430d5e26744cf92c498ef159c0a18579260a1bbc365918b0e22189c325836318ee28ec5ee8bdb00de13f48ae4c778ace050c2d2815b230231dc4c3530b828616942b38529108a45448c092df14b905561c7806f02f905460aa800f02a146162d581430b4a14445f18c8d1956067438b918514c14c260378c76a60f454496f52338d9e48ca94ecbe5129e254443646498afa19242575233833a050c2d2852910e621141e8915124661122930c00d010910262b381430b4a056c20491810d9647049828c8d24c22984651929d0f5110260ce856714d64c14365887307b20f442048a5ea60b15e48e8518182b606742b381430b4a261c2948845109e45443d1918103854a768e391cca4bf20143cc51138ac6497a452c1430b4a229494e8a6d222630de3c7871d0d9638ec61b5261833a15dc2d88cab0a0202cc9308cb0a607071472b8528a60307ac46388c914d621b453652ffa24e4b7a97ec0a3004d4a7652e92a514d5229652e837b14d51db62fa873c80d31db403480088f8b14cc0f581e3144a2d1455c8b7702b614442b38c3916e201c494e8b790f8a2dac20a8b7b0dc622945b691c10d962dcc0a285a3130d22962b3851102b616b438b8a61034a10043d387a91c821dac452847b08fa1d245ba86850a0613ac25c88290b462dca3e2cc3916e201c40ad85ad0dca1f1493586270f1a47ac23e8b7525f7140c35086b8a53b30e45b8926909ea140c5b98b7508c6035423e929ca5f30f9c204c409089121b638e919b0dd6467c3a6844710d94bde2088448a2ff1fd48e3817f22fe061418f83a4a5eb0dc40c052f38fd21e32978c69f225912362468706a5df01cc0864893881611223e2c37b0dca49ac3c687c522a2224c64c870716da4bb636591c0a5d7118c87b52e98aba076204fc15b028a0dc40c091130f1a162c8a8809ea5cf011c8b952a18436097a64bc06704b932562fe86de992745445304c918436098a44cc0d51132138a5ecc0d502112dbe06a81c294c3069495047b990361ee2299c5330af616d4299857b03ce07745308bd916de)) (q (ReplayFast.packedGroup 6 0x70c94484e08b13162496151278b46477a43cc3f302b626148938878872f3fac8c2904a872b1b943718cd287270e4c83990cf072e43d21c9c39520de0e4c82c439587320e54865536d84fe171c8b9510f88ba146c2af40c1817e0304013507ba6da41ec14d828320f941ee85e828f20991f9e85d910f051241ea30bc7e70c2d50c676885231cd950be8498f1709b64262a16c5c70b9e1942a15c58b040e181439b54299cf639a414d8e6ca84f07f40fc8366a84b155428e831706cd429684e90a50a463d62992c3f32649508e28885a31051456e49e893f004d01fe4938925004d01f68ad849c800301f4000807e83ab108c0ea53cd8e3a1d3c99f854f229d16ce1fa83f1171516760b8842903ad14160a2919083a314142d9854d0aa213b42ce81d0a53b168c94e532587e20fd45fa4a5fa71a297a3cbc5a70f2d11ee0af847aa323158c8c8422783f2089a980c3f9279902ee12580ba86a30ce41a8518585064c021f2c3e5230949ae2b6926a897b116425e447f88ae11fa102c1df264907be0f78204a83b05a4a0e54218ade14c29c7c57b271d21b6436872ca83f07a48e1541d83b6396a274c5a1014a13a2443c4bb110d4096812941d06660cf4801541da1be442419b900ea04b43b4812832f2211506e2b791b2a83302e44705417917e24fc49b8933016a135a9ffc5630ad22802712d0d51ef60c747a14e1f8b3e1cea430ce1f27fe21847e382451c4950560a18e729927324c422541383fe4e1c152939ca8230efc2d0540f89fa135aa06c31d28175024831829b207d5026141828f212d06f63d181bca80f158c43f53038b4a4c0aa02c0b31ced4fe637b93f8a8071c8c2d052bf88024afa975c4f725d550067608ee905123ac29ffce1f1c6e3fa411990308c93116c22e8648a7fb068c43953fb8b02146c22e86ef27f305ac2af53f787b2068c0dc5303828e067498153f387be4fca9fac45b0d314fce0a385a51c69112e1f3840b08954fc620c91daa7df273c23189d4a7db27d44f3846314054fae1c693528b2b1a1431386b2874702c40598bdc87430e8c2ca83a08c8f190432348738ace21ca9f4c04927cf17fc13b53e58d361a542f053e384360d9a9dac2df04c5016602c93b4a7c3017c04153df8bf64f76023820e930b06944c253db8bf6096c020820ea7a709649e947b780f61ddc3db4df3850e37ca9ecc4ad010d4f5e1688448844f174c1138026a7934f2460753d5880232ea9e9c61900be08aa9e8c82324814f3e1fd83f907ea2f9a9e6c40307fe2fda9e5c05727754f261fe8cfca78f0d2c10b53c58cb209b29e1c60b0c654f0607880c4a77f01649dd53bd80b208629ddc61104314ee602c860d04311df63ba87d486a30cc419a9010869f0d442a3834e8177091c1268e2e806f00dc235877d01754ede01791109be7024c6f94035806a44426f9c65905f637cc13653b585f6461c10c53b390361de29d8d3b11ec20cec7f853b1864a0c8c79a515d86e245729d7c9ed13d6009a9d6c0ed24094eae3618314a6b700f4088935aa7530cd418f8fdca74f4e9c19a831f1fed4e9e801832921891a662b986d92365121634c848509d52f6627c8bd8a74b14a489e91fe89af158c26b470f8bea1c3a050c1390142009a9d1cec31fc20a9c85144ab808617e42558474856b0ad42c553a18022007c06551158bfe180c39e4e1f9c3e091c11d82531c19387e88a824d046a387a88ad1151c214e7e9cf900d1de60a64850539fa73e3b2c14b8ea4a73f0a8c14e8fe88d4b467438e86a4a70f4e7c9c38eb3051e3a7a9c3c295270d4e7e77a900f051a41ba9ced39d05220a8c7eb539d9d760a2c753539b801a00740a753998016005c0a74c898042004c0654a5f94be2db40598c88a72f1c1476f5219a4322daa9cac70520b94e4e1ec887ea72302cc087538f83d216d29c6d38d017202c4541536f8d9e4dba9c6ca29016a2e429c5d00b1de20a6484f5389817202c453a5387854e3f3a9c2c0470415229645287a6a7072e5c0588a88a70319a432f537f9ffe43941608ee0a6fb0a6c7e6537b85060a241438ff1218a0b04769537981364a0a8a7c6dd229e46ca9bbd0ab0732422a9bad07f211e0e6481f5373870e15b40a0922501621e3c71d81b4a6e3068c43f536fa276051c3f3c84f0fce0d1a9b6cfdb204a0a247f7536b9d5640941508feea6d3458c33483c90b4144561208fc08fcb0d0c88a87e49f973f2c9b4908705063fda9b4c289051e3f727e5d059207a0a6c7e5536781364d0c06150d5a1aa4d9c7fd83391e654d9e19b83351ed543568648f6106823fc2861d36721aa1c0486153678e0a1bfc8644ed99da61c1476c5363a6c63a6c1418ebea6cb15944245363851a0a1c7ee536185323f2a2c5c601040d06fe2d380b9037906d60da858b037d4d7e33f86dd0e6d1c9624b91368deb1d443a986f50e494d76024935b813203129acc09d01894d5e0258536a6ab012c027853086ab1cec8c7873883e307c40fa83548b1b1eac41e87a90b5a035423e876b0b1a1382954c7a70166169c95453538ada06029a8c56f269746cc9a591b8a69f1a0c39d534da37246cc09d934b809a05329a4c0b309fa04222adc4f109de156c2ce81d8a68f198426053458ae212d29a1c045009214c28c7c71d241e463a9a0c69b05d1195613f91630ca90b0602382c0a67f) (q (ReplayFast.packedGroup 6 0x558e1fd8876a5570dd49554c2f8a1630baab0c1e723e147a62b591e8aabf3c9c8d78fb2a5034a0494e555d9c7e45440ce9502a51f169ca4a941b027e118494781b48c07180c94f41bd837a213a9d9c1390361065e2f4849700024ecc2354193832e064c02e803f0141084602085fb0421556e20b81db089d556620b844ea87b147c28c8152832315d40a58190a78f1b0c18953a3834a05941fe81ca889b4d7c2268736a5d344ec0a3884f21c31e8c0da4e9fa7463a7a866c4e925d1432629f85450941324ea1e827e991b159c2d28c8d192653ea808c237278d19ae335827e86470c8c7fd90cd065e4322191c32320220c74870432386360c8c803555781660c1476955178dda1ba42f08e512a2d555634e92b2aaa73f7c800823b1f85554679a832d200d4e8eaa893a3052e0a6477a53a3aaa23b3415193a2aaa30a94153829b1d853a7eaa88e9f1d320aa49d14e9f853e3a7aaa8cfeb1d4e0a7480746238c464b62aa7c6e706ad55369f286b2aa97050443b55499c7e45449565547a47630faa27d44f1669074609c814c81cb03940e855458bea1942aa1c58f039555060b481dd03ad54fe007800d07660ac413f85d7062d54f67b68f7b067a3cd2a9dc14707c639ca9c9c1a3272554e6342947aaa6f143c92a5535828614aaa99c14310ed54c60d283f3038d54be1f781c6a84f05ac3779426a64b0db422252efa5de10041f98d30a5df33dc1fd8d12913338fc8a88898a5870bd497751d9a64a4b0a0e8c1e103a1106620c91d8a53b158c94e44a38ac6128a5accbc516b1060e2b58182a53715b494d53a58b4a4e929b3c51926cd163627d858ca4f3158c93c52238ace488a04fc567013d261e2b38986a2b313dc8ac552d84365132a95c64b0115549e2b99526aa5310449508c9102e6010404255278db24742a66c0d5299a138a74fc2a11d3d5496376871098bb29640388c5caa4717ec23c5521843e098aa8fc63f0e2154761d68368aa3701c46305519a7ca1adaa8bc6430e15492e71f915101aa07260e481c70a8a492aa8ac38706e62bfaa89c55106d5460e28d9182aa230bcc085550f8b96177436f550d82b64faaa85c2f305ea0d8a257c64d095d542611282ec90d7205c435489981aa22642a284e4a67f109499f55078d9e52b2a82c7ef0e9a1bdc538550389764ab606a92aca24f056c1c39126aa030f8c0df54ff87d214ca892d125039553f60d89318a2f710748bd54fb828614a28f0c15b23c104960558124a3c30e1c8f054f98022008c0a654f787b652f2263c4c7284553d68dc85370ae245c2a79d1c7244953c61c3838515c153be2e48316a9db012c0a954eb854e3ebaa74c21b28e5461e0ad8b34842b0bec8c38214a9cf012c1055469a8d22c42364c6cb0d9153960b283f70391538e0fe81f906d5538614f84d4824b049409580cf09ea1382992c3fb2649537e2da854f233953760ce81410a550c3636a830ca9b708e49e554d987c252f2a6bc0e70d42141aa6ac7a3037d534e23e84f7093d534688f9240a99f01140a754cd907e1ebc0e154cba3524892a64c5150a2e531e23385c2a54712ec95154c58cc60f22a61c67128020a54150903ea253056c89481c2a3f747ec1d354c18166118c43254bf8b0e06eaa5ec5a7017206ea8a9d153038d4afe0d292bea97702c40dd547b88c651ec95e54b9a686031295ec4f725794a3e25d928f09a552de1c6852aa5974b2c40354b58b421994260548d88c25232286c50d0d754b3606a84bb259a06eaa59c7a3107d52be2b286cf295d52c605992910f2d52be0ce814707be394aa53c47d29394f5620193d4a8f751eca5354ad88c6529aa55c37314e152a625d9496a94f15942d18524a94b1074917522b8df248aaa4ec0d509765272a51c88d032952862ff847089df1a8428184eea93f140c90f52cf834a0fcc06a92cf25ad52760e49289292d526e1e6866d8cda1302a4cc4f9226d525e27c84e0a5af13f425d92d6a92b15bc8dc54938a0632caa48c4fd021d523e3c1810ca91b04fca10548b8ade4d0ca2d547d871651f2a44c21b04b9454e8a9810a8ef71a74281918b0ef616c2a42c5ad2909521e37b874ca90b12ec06a84f923be070c2a088290f4d520e25d9422843b087413054358e3a50d46b154818dba46e2a3fc71d262d51f639d87390daa1a0aa3dc83d109551e625d8e3f100a150489f418580ea0612a3bc04728850cee870833b200d4ec69d88ffd217e0ca47b6422b8c4608aaa3ac5d30bba1bec887547386d20d843798316a8e33e1419a9014a8df2b940398a1aa55f013c957546d88e611c48b880430bf20992a35c6ab0e9951a62318b1490ab1dac42a5467a22a11c21d5c04b042107d60f981f5075551960259444a8c70a84770546182760c5aa2fc2991dd1517664c8c42a8b715bc92cd1b924b25082a2cd1630b41515e331827ea8ab07dc0fd82c4864b4234192907ea493129c92454538a9e15441b2545181aa13828c9d1930211513e59f8463165d51361b0836902de0c5aa25c15b16dd512618e8f66a88f17f42ff8536a88b18048b954438c0a0842a20c201068d50fe38e873a89e31a84278543d81460bb2a1dc627112d50e622e845f09d627f2a1bc73b0ce21622a1ad20f0e7550ce2618804a79f017c0434191911a0642992c3f707e6331a961d3cf264a300a8efc4bb01aa) (ReplayFast.packedGroup 6 0x379a40ac0b32aba1e0c5ec475b83c6396c2a8956e88df1d6c40a846eaaef00f40429575802a03120dbc5a5028606da2dcc57903c616e2ab9c3e90e7155c690981b4aadf078c2da55698b4e02cca4c525f8b56169428881a312e61c5c92f55478af616c436c8699246a052c924870aaa87454496d553d83ce1cb2a94c1e72ad1540e2bd85b0a9e713e4a81522185e24882966c19d016613e49665437aaba1e62981c37f256b051429541d581c6075293cc5f90e11064e0b48192875718141d5525b83fa07e41b042198c22196410c5129833a035489450778976551c2704e2da0ee125c71651858d0223a28aac427233d43661c4814300ea4a025ead1e31ac5103e5678b450866470c20790d903d605045f28bd51476549c5f18387243e13d42b68c39293e2f6c5ef8bdd074601c425d85a722b205f4232878d0f1e1e4c71f882d228e1e2495e84d5187a4ad49c840cda2c6198c066827ea1b32d142078be5159e43645a2840f17ca2b3c8ae889317ad103e2198409159e476c20a871d081e111c5ea873917ae452636a83d9060a0dc418990bea1b345741f38bd69f9f0fdc1f98cc49c0f0c7486c4dfd83fa07ec1e74dd38a3a0c5a0e5c58d0395366674280f31c0d206e40d877900f130d661a8f9098bb0a547e44c359f360a347424ab183f207ec1744aaf8ad64aaa4c3c47d0b5215ac28881430b4a261c0bf86cb0f1a1e4c8f591470dc2496c9204aa982be11ec0a083df0f1a1e3c8f58e3b0b1e16140dc487980e221e2551c7a310392a6e54d930b230a410254dcfe1201e0a247e74a938ace056c0ce81472a9614ac19993028ca7092411e8fc4867754f4329833a867b0cf47f84327864e0c8a53cca7906420cdc7f94a799ffa0cac85f4a6989fa118c93c486b8b4a455231ac1dd2ad100b601685e7092e148c236886b0c6929661d98316881b078c206454988fa15b42a4881d0e0a10f48f44a338dde0d92207c40f23b5286e1f194bc91d700cc549822311cf0f9c449463f80662a4c11188eb11ce15e4519872d03d2286c0a8814107ce1c8c8e0873b0da629e41f18a690cfa1a0c37687110c8e18fc52c4a79844600cc54983e714661cb40f48a1b0282054454d8a7906e23db254dc22300664be45494a49a2924902472c54f1ac5088e0198a9311ca29248c6841115361bbc0b5858124624aec1b4836522ce09e4111800f010e065254dca3300662a4c8c68a1b02a2050454d8a5994b2317404583831bf92a6e8c686ef0c9654a2543c3eb089129264728aaf00662a4c9c78a1b0ada104497b8c35089d23960198a93271e29e45438033152623ac4738a1b11ca2924519915d0fde2ac44368aae91cb29e450d8a87146600cc549915d08362ac23bfc1ab1b3100cea1b8ab129e628cc1ea88e5149230e43bf877b153647c45518aa909ee00cc6e954f3950e48a45589437a86e1cb4ab8543791ca1dfc52441d383a649a2897c5ad107620fc3b587af2a8523964729575155d3666211912e832707742bd81932a8123964728a87241628cc50d83df0e5a55e455183e92ade29a2472c391241628cc1ea8a1b086655e455188e507d9074e38e86eb28d6466c39b41938326074a0c0c15f06f6060261ac1e3149228ccabb87a902820e1ca7948e594661a044748a870346239455485030ef649a4ab948e98e460fa439d48e5897630e454d85a90d0228cc2d38a1b0ad605440a083df06fe06e470188e50f321e74a378e3f100a214c8e392bd0e2a060434287370a8e1acc36586270c961c1c55748e587be05042a187fd1b320fa454347fd82820dfc61a477f886628cc61c8a9b11d6239447488e7038216b40ce81ed0af616c455184f50a062aa425d83df006650dc5348681262e51fc39e87150e461c845588a8707f61d540978aaf1baa3944218863b10a100ce51983df154612ec61c8a9b08fa169c0ce88e511d255ec53483e90d022a1c1f987fd025e150c28b92db0f4e1eac71d87f5107a06ec8d683a7257a138401980ad0efd1ff647588e70e2a1c5c39b8ab123362abc3f7842b14f104be1f984bb0b4e06742d688050b2e20a43cc87af0ffa20e40dd91ad2a6245d41d392bd006602b4097877f81b21dfc3b387caaaf72a8c25d8c39153628cc2d3819d0b5a10cc14080b929b203241f687990f46454471f9121257a29e42108ab1083a0fec6c387410b2d50de14080b9286e03246c04dd398722a6c50d856b02b616b447588e722ea1eac3d7883d2af62abc934850315462aa41bf92bd08fa50d455887451ba62072abdc8eb11ce1d54a1a8ab0aaf349a45518a330b4e140c55484bb0b5205dcabc8a69262e1c543918151150e050490081a31b32497aabcca33154605dc14080b9019205440a08e72a86f02e42d394bd0f321e7c40288310e2a50daabac755190a2ac2ab7c17702a228cc0a080b92ade1e648a88281019255d4abbc1e307ce111c5248a8723b62984558557595260dfc7385573956255c63aa8aaeaadf0f44ab6c141036955ae1b687ad248d2236446945a8f7f17d4385476f85f21f543df93be8817102c13f475f8ebe1dbaa23d4470a6e46e42b8929ea8df51bc62ecc5d00ea01bc54d546fa8de2caa264c4c9092a11aaab4c57b0b71559e00a800d010d4e7600a800d01054e1e9c3939d05520a4c74b47cd8f821f3410cc219000609b2ab2c59f03b1))))) (q (q (q (ReplayFast.packedGroup 6 0x32b44ce899f0a6615e48d886eb0d961c442fb872d030e467c95986d90da619041f7862305c654f40f08af31952218c5ee46238d46263c4c885e085c7267c95986850af21bac38881870c9e49a427a91b10db21b2c299862305c6298c31f847d0b4a158c0a383df0a52394c42285932281188e0c385331326265464f8caf245a158c0a383df07da394c8aa819d17bd0b8e37588470dd6267c959919f0a660fb4046842b1f3a0b8c4bf80d507be0db478d406580ca188a03ec56308c613dc23e807c933b267c2bc8187133a192c8db499da4d213d44cf8187187239e44ce85030a1e3294365932c94bb28ec47593f314b956de1ba8974a65b32cc53684630ac64cb2adac19d10e556ce00894f928b556c60128013029a516aad7d21f292a506c0269248933f10cc396938f1ada10224cec99f133a569465b55ad82d22f92ad5c30507b242fa34ad2bb0c96545c33d86950d6556a6208844e9f1f1bb431d871082ff46a40bf427d84fa0baa6b6c5190d321b6491a870b1ada116c2fc804d29f21bb437481d10bc20e2c7c7528d807e4a32ad3c4012a9556962b986d92269213636783731099568e2908fa2ab430dec4ba559f86ea567a990d3211075567e0af959d92e646a4393559b907e1ebca985599a7e214ca81ac6eb108d40b60a6853082eb006c0128175221d091e81a8247205938863298e20ab2f118c8ac5595834a14aa239c04d08e5564e0a29280aa6b06742b39534aa671a6436c911524dd06c601080250362460a424c3d910914cae41281a307b21fec3d0886aa5971b2c8d24fab8ba21942534c0730b4629a27d4c58b041a1cf2776c06f1c05103e219840903c6103a643d2cb088931d60f5932a98631694a994aeb8b4e4b32247c48f18622bac5b5814124d21c8c61c850f18f231ec52e80712b0a4a0463f4c318a660fe46188ab916e648343918c3924a256145b88fab144930c62bc92690e4630e427a850f019256140a88c3115e63e6c6548a65193a057c4c3c071130d30c663a8a0d18622bda63ac15f028239d40598fa8891f14cc1f692691872140c28780c918ea0fe42478ab9141a2bcc1ef80b31dd931d60648b6b18ea48641ef83f51dd9123e2d586e707f2321c0af8b6d16e22dd41e9911d0ad611f46ea848e8f73159c3dc51f98dce05941fb83d30e2e0c148fc559180e22052aa4c19d0a55494e8e19253243d4d5e2b4858c86ab1c741aa4fb18a12487a7d7c15f0ad61ff27d5cfa316ee01c49404fa994c6488c31f4fa3828a05045bb4fa18282169c7014c8ba5e647a2643c15f0dce16ac7898c8b190e3e7e2b58aa988fa2aa27cdc503194d26060b2949c92ff2604641897f084a3e6a7cec94f12a23e6e8cd83ed23493e3e1ac8736903701243b444c98bf24a7a07dc055006217bc24a84c901f6206a790c57523653a5619c8f989d270a048e74e8f8082082a746c7230e6d201e7d088069d133a2405a80b9140d3a2650b80b11585381674680b1016a2ed2016c2811f5e44e47cd8e891d0618047d48479009e010401682871e423e7c70280ff0e6a3e8c291935711d53a3655280b9146900b689c8f9b1d123ebc01687351d2900b689c8f9b1d063ea40208ddb009e3a2c1408faf0c0211e473385230b1608b47c788eb020a3a3435586af1d263a3c30586ff00593e3e36593569d073e3c74182831d013e3e14c82871f1d3a26744829d050e3e72744ce89050a3a0a7d4c281288a3eba7cdd1391f5e3e6c742828d1f220a447d487350502180423c8f23288a3ec49ab804f1f56148c47580b1016a2eca89cc28101913ebe1408fa10192201a1dbc3b70d8e0c5a7d0cfa105420a547cd4fa19f420a1c7d748079d0a3a441448e8289cb2edc96e8c21033a564459a857b2ac216c461c9593154e13d42818d3d1a9e15a406a847d297e32b434088e91a1a0fcca98924b0f56201c40f8799107a138427285870d0a06ec3598627248203fc89c54bf81aa067405882f302161e0c3c295491c7652faac9c3e107aa32b48c28d0cab234b746108177295e354c2b792dd260710cc3ca52ddab224b74656920b166a2edc0a09593071a02c40da879d238e4c0a96ed20b166a2edc0a092dd2b2615b41c6877f1a1a068c1f88ce50b3a2a9c61c86811a7a01c40be8d691c061e343c98d530b0e38fc8a3949f243e353c27a847d09be1654920459d83c21672ac9c3e107aa32b43bf8d0ca5bb4b74ac8d251154d4b769058b35176e05041c68c391a7a01c40be878f1c76564496e8441020606d296ecb35187234f40388bb72b2211041798cad0efe34344b98d53293e353c23e956d01ea05040be91ad0f1a161c96e5591966a34f403880f1176e5644686877f084632b406480b11dc156461ea84451016471c6b2530382fa01c461c8d3c8f730fcc0d29302839320e43d381c880d717cc23687b903dd01a60358068ab07560c94e5357809e4d5aac7c3eb262d1676071859c90ef16940a183f307aa21daac6c07109f60422916c6eb245a1c7495986d30e221cec32e86468f5b0fcc1bb87ad1931049623e84bb024a44da0e5c1650dce100c0e5558b8f16042aac4c4231311561e0a18836ab0b48d436c86990e6e01349635583908a560671f92bcaaff07ac396557d8b4a53eaabdc1412af318b40da53a58286159c9d24e5b816615bc3cb879d238e05fc09f888d2916) (ReplayFast.packedGroup 6 0x2f94ac88afa919306cc90f850f14da02cc2d3818f07020f7c96681b517ca1e7490591c7265e2bea292c46102f2508409f921f238606cc656843f835213d423e818f0ad21d5429981e303d62bcc5ee929514c905e621f817916ee118c5b9443f831e06cc2bd81a908c632dc3aa85248353063c0d991f103d2231c299417982f231dc57b417988fa16a40c781b3087e32dc4cc89970eaa1b8c2998409248616dc0648ca911d613d40598071253635cc74388151bb6152463f8be1035205e401f8e66887f118c21f80711192102447fd1dd14c923260c781b3118d10fe0c781b3087e13d42db8409118f1d54272443f831e0b8e0a185a50ad20b8c92087050dfe05f472e94fa85c720844138639087a48220c7c18f05c632ac0c782e3087e077457c81e114d630e465180710ad62de405985a709fa032446391591962140ca4f8ded11363c02463c18f087e078406482e314d62de405981dd15f2078c2998c39194601c42308463196a5084946837f1bc910fe0c7920b031e0b8c8e18cb515f2159c928918b0b5e29ac6588ca3195601c42d1846313190e260f0953685c715e4928920b2ade10fc1718389091f1b64ad7870a871314cc934850309ea30e42478363030e0e245b98b7116ee4c24ad19280891f15e461c8e790c961b2c38886ef18f231f463d921918fe15ac8fb443fa4d2140c27a857918722bcc7ce8af1120223fc57a8ab90166569489a8af70d96118c2b192d485c715e4ab7853324a230e41ba815f05c6299446488c7144a298c91195a511d50b8e2bc956f0a660dd41a4925101921cb490582e3087e1b640a8848f039e3e8c7388f1101ea3d5a21fcc391cf20d8c045950b00de38ba110c1710dde08820c7c18f087d149629985b5271e10220c7c18f0af230e45ed8bdd12a2253c93491352b4a13d428785030d962f8451d8bdf0b46118c2b184bb08fa149496a8845109638fc8a3949701e6534a0c7c579031e3e3c61c8991131e327489a95a50dae39441c586cb195219ec2b1873b07a22dcc0ce887e90c703540e5458f80e203544c192770c4e1c44370858d8b1a1dac2c78b6e831f063c17185791ca60fec52e8f9d1e36232446391352b4a1b2c43180329f3b283478dc50f24d12976219953d144a551c0c3864b10a22972729c5331ca63c6c9c784092a6e283278dc5331ca605dc204872c9ca7470c0f588c9118e569265cc37f2b25264e1bf81452449063e0c7817701e21cb46b68992993f30e42818c9e8a83169c0ce85ab097613e48ef8b6f299a15043d387411051063e61c818e933f06744cad43723fd264e0f684330811063e0c78af116e2169c93484f50a06327c06a955d259a1e0c61f938f088214ca0c7c0f1133e032465c80b3031e1cb465381ed132a264c34a8186831f10cc72981e9283e49540c78e8b0a06118c6574e5395ea140c90f840924a932e65ba8ca78a0649a24cfc4fd25ae20fc3d7878b194e267c2994ca781aa0b8c2bc83fb29ca4b0c0e38363033a2dac5f1c6ef257110fe0d98cb917c610fc65a91c3243e13d461c850f0a06328c5358cb119564b5c06a883f0f5e329c57c81e916f214cc0ce83fb038d329e038881516f12f5e2b591cc887f06cc65c8bd714d6329c1fd8c3919462de42d2843f15f215ec2d88cab09ea140c059846319625264925882a994f2de42998bd714d60674653938f15f1329e2b381431872328ca608caa97af14840d98cb90a1e54a45bc8af9087e14cc204844f08a20fbc1e88c30887f16940a183fb2ac610fca9a4ab1888241da4cec0b3036a1e743cf91c70f1205f42219390931b45640598b78931747ac42294ac92ff035427d847d02b64a4c8f4418f88e6226c0c7492382b6488a490c0b31cbd06ce0d99598908f4d5424647ada43e10242db46238ad601c44c144a3908e53920d9c73f05c6188c0d98c390ef62dc45ba84a3144a1eb49058b4501aa2dcc96b883f0f5e5394a988b6b08422db23d6c77b16ea30e45b88a25157201c46428ab9144a10cc0f68b4529be03541f7912a894710cc92889228367321439f82e30c4624844c6897f131606cc251873f05c6188c490898b12fe263461c8433030e28ec5f080c917ba0e8c231946d1d8d06ce61c84330e3a0f4421f873b28ce03240d981ed0f2a16dc2a7946a83671c741e8873b0af647c42d886af212a3b048488497036638bc0c58f56894726343118921131625fc21988e5019248a46b186f709463b0452f87ad2431128e2bd85b109ea0ddc3828c7f18f64864251498d8866061c90f92290e3a06c41f6873b06aa1abc0fc81f704bd262e4bf877b187226344c58c9f14c62f6c06a819d133a0d549e683d107de0e04643499d98722f6ca578ca092ff10cc491492188662484491d56111cb23943ca49219242231c46484332452248a490c4330e3a48a434f89210362033c558892387da50d2490c42b088210ec61c877b1ac648a42a786e10b6213d44908ca717be31f4452c5a7016606744528582924324845ed8bd717ba11f40d184bb0f2e52cca4b4921833a492c0e387990f2e327463d8569108f05942c6462396f21dec6588c8517c6188c2d884f50a1e32ac53585a72aba03549668783088230fa311c54f0ade15ec8ce8cb515f20fbca9a843f18610b8e17186232362248c490919a8d47006400f80ef1561188e5bd82e3933a)) (q (ReplayFast.packedGroup 6 0x2f0c51b8acb070e086c8b6899516d1046e00286850e8e04d435986f7023609c46078ba50436316428785090a0634ac54b8d231a6201cc0d4430981aa1e0c61f427186b61bdc37986ef06be153c21a843908764234138872307d20c24092440584ae539a184d0970a1e032439b8ec10bee1b7c42382a71fbd09c621c843b086a42341848c0326ea086c1384309886a0fcc5cc850f0a0634345458aeb25dd09c65ab850f0a123084526942d0166197c760411b800a1a143a386b306b61bdc37986ef06be18842ae81f90236281469b8435087210ec846840504e234640ec93750b3e1cdc2fb85e104ea0fb208dc0050d0a1d1c09a86b306b61bdc377835f0c42157418484050436046c16981d90b3e1cdc2fb85090ca1046e21d84391f4e0bac9ba80cf023603b462685091516344c4418d04880b0d6c1af92050e4606ac16983ce86131d1c0e08349080a200c42e875684e334dc68c843908760b4c9ba426ba99606d209ac00502671a1435b4131870a0e1c574409382b6188a002c7470dee1bbc1af86210a9e07e40028449012628142d886af00261a0439a81251912511400340938de61e42047c0b901622a9a03cc1210191001e00386ff0e02425480082991dcd001e00380790e0a401c14c8eea80f3408414c8f0c800f42ec382909a800b00143a386f70de618840fc89dd0f21001637b86f30dde1884002843b087210d43a3868503f2423481f82b90cc604941698079212a001c50285e10c023f7c10d820118e501e62fa86af0bc250bca1c40078dfe1cd484d400584ce1a141af82eb087610e43538fa7086a19dc84a86af21260d6c83f8dc31b8e19643a386f70dde0d2437080cf00c609ac345868f0b82183c26c800701e2044c08b8ec11c5e024c01582710f8e1f2c3e487dd0eea21044008309080e001409881350266070c3d387a91c761dac24c84ff00f213342b681b91785001e00382710f8e1f243ee88010612101c096813103823d5c077800d243e054a003c08f000e03bc18481c10fb61ffc203426b910245dc138826b01260a0452e46778cb219dc440917704e209ac04a809305023c5c52ecec102260322353c43b087210d43a383f306b61bdc379835f0c4215740fc9375211a0ae4a62866305a607644b886a69477418c1cc90c485630ac41d9936c944b3b0474e82831d61283623e84630976534c56e84e0933320c42694997834615ac23180b3028621924c6d3f513192656100899185e23f7a4c7c64b0d6526362b995329307448c2944951a74e3dda451c8a3107a4af2480ca6d24362dea47fc7990f3a38fc8e384e10a8a4faa464c071197122161189094902b158c9c947ad8dde103a292c15f060a465a207c579257106ce0679204835313e440a418f90561352092c12518722dc4092818f03521d54299938f187206cc8e18ca115e2490c5318c9d028602cc06481511ccd06ce0c781a90eaa14cc9c7812518722bc49218a630f5a327464f840f16e2056c2a041a9824a06cc61c8ca4824b063c0d985250eaa2dec0c781b30a4a04943aa8cb3293e32dc0d4838d110a29b407294af17c922160a18071250232b2292c1a902ee149429987ad03d6103c0d4815b024a140c5ba8a67033a05047cd91ff23522f5a0d4c125031e06cc4428afb03521d543d64885831e06cc2bd938f0b6214cc3aa94928a4b049429291f1035216da292d1c3024a122c2db850f231603247cd8b7514ce32bc059846300e2376c44d8e8a8353140c57a417980e215a40ad89830e0a25fa092c47d031e15a40bc81a902ee049427d8071093e207c41091511c7e20b444285250a66103caac8b452ad22f72292c12509f605e423e818f0ad206a4038849f104e10f40d98755071a35945bd4125836614945368b7b035205e40c785690a1e487c65b85a50286561c427843d024a54349288be4824b063c2b48179036614945bd8a6d0a1e487c65b85a50352561c4258831228e211471f8177081223fc27b94d300ce0492292c18f0eaa06a40bb87ad09ea14cc2d485690a1e299451285a70a4a23ac8e1840f033a050448045258b4e12ec23e81432b064644889843f8d0a50ea0d4c18f036606a421f8afb141a1d549218532887f063c4a881b32ac229b20d4c1a902f2063c2b481b3087e04fc292857b131a2dec2d380b32ad2456441580671c7e065496b95ac8a4b03c40d480c9097605e423e818f0ad206cc57d8ab90eaa169c05995690a66456441580671c7e4b5ca4b840f01f2366221fc18f036610fc29291c311922bec567875503c614ca464d1c3031e06cca0f81dd0a661d545f2452589f606a40bc847d031e15a40d988c9131a2dec2928cb6931b063c4a8c755271e14ca4a7c83724ba55a2464c4fb035205e423e818f0ad22bdc55c8525a32202cc37f92d4887f05e421f8525035306a45794525a5ae20e441686392ad24a745bb443f89f606cc21f8b7b15f606744ca81a8887f470c90f84fb02f2063c3aa843f0a664b5c9c78839250e2ae20bcc18f08c205e48e1921f284213d409f852511921d5429981eb271e103c4a78ab9133e28324a7c1792386063c46487550a664e3c20781eb0a4a1184a10813f243e13d42d48569262a28942d3819d12030e1c912852b0f1a1d1c3a19478919314942308179284204fc90f84f5238606cc5bd850f14da232429981e3271e) (q (ReplayFast.packedGroup 6 0x10ac4ee49f992b2056c0d2847d0ada16a422d86e506f60ff464c852b0f5204fc3b58511284227524fbd4210922506a4f0c71d241606c2459c1cd12c2277449781a30e2e12bc4e5847d125e03c445985a908b6114c0098021139e031425d84f90166169c4f09421027e47fc3cc8e3f28f2201427086890d0e145428b8d8913d303440698465298d27864e785a7097616a44ea93ef0a22274e9689568932b116c90f93ef1e0112be22d845d095d25861c88960895f15dc28484ae92c31c7464281b092470dc418290c48d231a4486a832106565542490c12528264e1a441c44723b509c61388fe31fa20a1c750433d8646220c19e8a7891070c8c1998a7890030cd47d947dd88b6248a0bacff120fe0a0c827407f80fe07340ba87dd100254f446d4801900225844ac4801a7f6268c1c885a908b607040d280d527461ebc34c892f0362275438a85110b4a165c25d89ce8fbb4e3c0ba431981aa24820bac57900fe05d418c860f0fba55bc4b247dd839a05d403f83190fba220c25d83910b5214442d1872d03c607ac48e88c50346050c8ff87991002201249dc6e70e91220e2bc956f11f91f760ba807f063215e4ab7895c863325644e783910c1e2754485892f028615e431089a3004a177418c8013029e00841c488db018a02cc1828e6e82eb01fc0e6817524d213d43ee890b1106143c46d488388b61a644ea85a302b612ec0d28583299a1c5438b8685256227723eec72d08b61a640d281c1072207ac0d887150e3a1a2c37587dd0c7e169c2c146eb897606942d485a32846160c3d38a6111f11a2e25d81a50b52245445c891928461e9c95f458382b652120bac07f0e5a05d40e5c9cf03d623820bac45b0d3206940e68013004a008400d890f275e056c5b789370f4e169491e407f88b6220c4ca893b034a05d403f89030d321a2c48a815722ea0f4c3d38e3b10d623ea03fc175132a24ec0e6845b00260094010801b27f61a64a9e807f1362233c1ea85a5259a26aa0bac1cd1106265449d8175034a0e4422d8013004a008400d85830d3206c438e89c101aa19249d789f513be158c0e54583834a0e442c186eb10031c540d846ebaa7a192425d81a50b521e9c3d59423100220f43ee92d707aa169c4e988ea82eb0d242bc81a50b52116c0ba86990dd6245448c8c990e2e1e9ca41890e93a7116ca10813f2ac238d445f4995910607344b08994938354f447049af81e216a425d85a70f2e02cc06287991ae620124cac3890c92183c47d88b9121e243448a83d503461e5c231879f106255a24b0c1dd0e5924ee44181cd11fa116c324953d12ba256c462891d0b4e02cc1ea81a303761e7c418956908c6248e34c8964910707344418840922338eca6c488382ee183c2bc86210712192442e888311c7278cacf89a69107238c0af83751105238e4d888cf132e26aa441c1a307aa004c01280210036567447593af0f2e22068d491e890bb004c0128021003601fc8ad88bf126e24cc0af83750ace47a403884630f26451ca6946498a121922420c177100710cc90648018b52116c4ef86990976508c4f147ff88b61a6450147dd88b6004c012802100361a648ad47db80ea390a3e4c071141918b61ba959c8c470c141f890c08c1f116c0098025029a508224cc19d2356489220ac7230931073649d841513a6188c488845f0a36183c61c89e10f9227e41c6875513fa1c742d0819b13d2073428788e300e218b48ff41cd88be146c38e85a10c4624442d885b7243e153c4fb919d124607344b047c9987227843118911082a116c0098021003615e439686990f2a07844fb89e9018a238c04280b308c601c46f54623882a274c22d862313fa1f244b0893b0eaa27e49fd8699135e4fcc4fb47c98c4627f42bd8169221e1f244d786ef13f210543aa89d28f93188c0ee857b02d20d2439694748c4715ec8af845d0a3615ec9fc89af127610544e9845b12c2188c4fb9421027e0f7c71a85a713d1188e20a89d308ba146c2bd93f9135e24ec9f98960893306ac8c144158932105431181770f8f0f9c391845b0026177401285cb0e720534a1086de8d4f106c347c71d0361188e22d8013004a1a3c31189f68d1f00942ee83170d1e2702348d0d51c4a0c7c19490068d1f1054290950f13f21b3c00980250b9624ec0a9814707b23dac7bd8f81063a0fac8b98f42882b4fd44fb8415135e1a3c0b58c3312221b2c2b386a70d222702353c41525f226ba348d39312751a3e20a89af0d171bbc2bc910e8cef05c4519421184b6084220ac41509334e3c4884415a7ea27dc49d85a50af20d242b3847b0f1a55bc8a88961082a126454946218dde1882311d421283e0532310c171221d105672c8415138232644d7460f88b604fc0a1942113ed17060ce92a925b512664fe8403135d09c61388299051a410a138cec505063ad209ace9d1d620a3c774411b87b652ea002c0050d0a1d1c09a86b309ea1bdc377835f0dc2046c2198449089e4be454383d1024a143c284850303c607a43ab80c904e222a442b808f09322acc5268a1f154e2a7c5569323033a15b40ad8387297a11f46be8aa28933101c24c85a7166a308469e81791a9d126624c8c0318322b6c0d18071028216fe1c38e02893306740dd879922a21264266c68f0b7e1a4224cc19d259a461c5b74407985a35545758d5a84e3) (ReplayFast.packedGroup 6 0x55fc0d888d30e2a160c4df41a980fe06a401993fb100523ce0f6872c9083117c28d9402835301fc0198069039a06a442089a090bb40d403f4841908248a44da4841935619244d3884110ba233a420d53d1082240a42ec3fb01aa4b5c41f87af124e18860ce81c6835301fc03481cd02ca0fdc0d492690c92143c4df89bb294e234a0d4c03300fe07340d491210f4e38ec0ce84330c422174a6c88b5a30a049242ec57913821e52310d269230a13d409285b987c252fa0d4c3f700fe073422f851b03521c8ca9e85a1117e066c92387ab107a192449b92d7126506a61fb845b0026117c28d80250042006c34c872322b6168447d856703360dd495a4033835222d403f8069039a004c01285790c4223cc0ee860f029e00cc2dc890b0af218840e6801300421924062885d23ae116c4fa93ed02825012485c91922aa24122dcc1dd0b72105448245b98c1e15e431085b90af218840198013004a183c0a7845b0042242c4d88649028603144d59331134d242e2bc86210066057c1ba86e70c1e16a40098021003619240628085121627b48df89e29217057c1ba86e70b5214442b387270f1a47ac23e8415137500ce30788cf006622e445f88e106ea057c324922311bd23ce396807e8b73192442e41a9916a01fc22d80130042006c32480c50352236c4e789cb125e02cc2dc81dd1216183c042807127de37aa2dcc8db139e02cc22d91c327de3a2a0d4c64900d2073400980250042006c0f185b922f213d447988bf125624dc499915b035250742b180cf0f9223ea479c1e322f2004c01080c50c9201a422d875b137e234c4dd92d3138522d61c4807e8f8b033ca5246eb8c4e4902353c3ef25b50c660a192aa80ff0c64ab0807e8633073403f894313de0c6427b86a68633103428783190d4f30e44f2440d8a1e487a18cc91708b6004c0128a01029e050c92b407f80d2271403f831911e6245c4a180130042006c45a89ef018a279404280b300e2376c20a81ec85c7031417143198036008418c80ef00d21d6c4e24319839a01a44e288f3063201fc48b8943035225b40ad819d03861eac41e88f3116a27bc96b89e48633033c06a896d035306ac206407f839a01fc4b6801b004203bc0d4894311e6004c010831913dd06a6479807f12da073403489c503d227644a189ef0b4e4b341f09185133501fe0349589138901a60d4806900fe0734375938f122e1a9c502871714c21eac41e860f1872490c3e289ee8d4f0e4435346eb80d206a403f896d2ab606a403f80690836281438b81cd0b52004c01289171286068c37589b303c646540a6859f0282563c4cd8c8913de12ec2d3950101721e646b788048dd701fc0d480691286106c8ae8a048633031418c468b83d6470a102c5510409088e530923d0f4d06a6034938f00d2490c0d48069039a16a445a822311f623f4487890d1172068c2d3841b03c612ec48c91c30e2e2454288846313a5088e45a8013004203140d48069039a088c17181e3123a23144ad89970c1e2592171c0130036021422d80250042470c0a782e31266456c45f846300e2382a171c2e311d645844f142e388b6050c7948e6708c602cc46f4223926e25744ef88e103c601c427d91c305c627b20d4c069072207340e0822303d622d430781b10e2a1c7434589610dd624fc47589e300e206a24b0c93713ea32344f647c58dd623ac96b89e28447258400980252386053c2d781c10722073422d80210036477407780850f8a22fc45c88e111be088c23181431e512586009802123ba0312345c68b121d238e8359047052e3f4a45ac45b0026117400d8577095e142452e4069987201a23edc0d5190d172e22d8013004a40b21cfc39f100901a62e5807f039a1f6c03488e3128622d41c8871d13c206c421688fb2b622172471c39112c2250c45ac755129501a603489af0a1e54a490f93ff13f222d447187551231238e3aa88e3140527e64fa875513dd26be1c88961a4a21a3a471c5a7116522d62d393ff122e2804459c4630a4d01a64b088b300d227e447185a703460f5422d8797259a1e7c41887552ad225c49f694210ade04fc2f7915f123117be1c6845380e2380a034c013004203140d183d508fa16a422d8453003622d44f788f3140a12ec27b85a701661e5c96687170f3225b44d78e3f100a51e40ee84e10a2a145c6c58d890d121a1c042891701a217bc0348d5e9167068c1ea8671116613d453289ef11e612ec2d394b094cb27e433881a307aa25e4531c681024927e63aa89f4916719c40d183d50d0216c409285b70af607b44bc88b313dd25e625d84f70b4e52f405c929091c71d5447c48b38eaa4b723edc5cb00fe07344f287db0eaa279a3edc9330fb6237c1ea89df0b4e4b344ad920b121a24cc90a95b111c51f6e2879529243e24344f1887724a2256a2e5c07f039a116c00985d30b96006c4ec88b312f21f6c46d89f91872272c04386510c5e01cc61e8e55104e10f422d93ef238650840ee813f12160e3c0be4a5d810612c24fcc959116625e43ed88db039a24bc4e781a900e630e44e547db916625e403f89d90026174c2e5801b2ac2242c1c78c3913961944044862f0fb522ce45988db13f2558448549f99166236c92889f893fb143c0f0915693f322cc46d807f039a256422d930f139627644fc89a30a1e487c49789d5191a)))) (q (q (ReplayFast.packedGroup 6 0x181438886de829f0af46ce814f1b2a0ce46da42bd857a36d20cbc4cf032d0af64a989371b3e25646ca895d1af2011c15e848d067236fa4aec9371b3e14649578db11ac203fc4ae8dbb126e367c4a989591b2a05ec1278db9032e133c6de83390e6a36fa4aecd61126e367c4ac8d9502f6152c2ab81951b62093c4ae896104ae35e44a989371b3e45b43b282bf1b7236f42678ae292c3254c4b0831f1b65258628e851f0aaa155c18b951d0629257649b8d9f0bf6254c02382bd22e5256e13794da92a724dc6cf85190a3e53b46db89531b69256628c851f29d9254e1988d94846b17ac11a860d0c6524de49b8db4929b015407c807a85870b0c03c4937865e0cd419b831d1b6e36546df8db3127e35e428e893728c124fe022943c926f0fa439a8125054e36f20a7c5190a3e00fc0c5814e9267152c2d0491d892a132c52b864d1531245e1428ef4921f243c48b8ead05263b0a48bc2a9052a4102487cecd20960a44851490da986500414390629217530c84b4905920a0a6415082871fad24164818ea705063aea481c28905363a5a47ec299054236aa1d5d171075646ca47dc3371c0d0cee19d8d2a86a3158c8fa433d9192342a19dc4e51aa90c9e19d88fb06a23cdc19b8f8086470c9c53c8322864f0c9c19e48fb86760d4419783331e850f061e0941091f350c476348f3944a23cc7ef82871f9923ce14c828d207d23a67418c3488e311c4964927891c3062caba927c91bf1ca499f48db8b4a2a4a0cbc031032d06062b6818080fb168c03e40218ad60082469c36d23f101ae01d806a919f159cac348bf8ade22323eec51f0fb90ac6a9f82b0917304549ae472b8ace55f2186c72b06190ae615c94c48cdb02a4336488580262d6242ec56b24e521062b694b6900316a4a3c47ff8aea4b923eec55728491f262d19112861b1bcc18647c78df245ea347c38129e119261fd93d48c7f385c3cb44b19d3e0b3c09244af807a027408f80c2856f0adc06443b580924fa49a292c6827b0ed409e9166882b400437f900687cb0a6c1508e80877f420c7fa82991dad0ee6801824785423a7211fc2470772554c11b823f1fd1091e1df82470486092c81843bf9f863f041288fc6877308bc11a88848763080409242e39e6239a479f82a102490736103820b0b8e003413f41cb9ce239fc1908e6e83870ca4400408386520d0419a907f278e426a03fc17128e501a679191af1f4900ce2b285110b5211f44c5402189f64c5200dc3e70e461a0470f83e48027004c03481cd187246140928c890036490c287892f139e272c05c84f71329006e03f81c100d246140928c390e46004c01981cd0042006c0778083125e24dc1f3938f238218fc39d860f0d9619c4a0b4083a30a32240928c390762020c06a81c31cbe273c4ef81cb271e05e448741c381aa12ec2d3863f2aba4b343c1882b29c230fa041c6fd0106236a009c0690e4601fc0e08033039a004c0108433108230e40cd81c305c603141bb84f5230a04941f083b10b72238446f89790ce21cec39b83b9091a0e0409a43b1816250621bbc5b70b6215ec0f642e3806601fc03481c31872143cab0921f05c61d5427289e71232280c0ad838d24450b8e28785b10a9e5584019806903861c8c4208421233a0ddc1d883bf262e049464483e1211a3b7c143905c83871d54914894a81074e3c3e3406980fe07040198069010626e43aa868f138d020e921808300fe00cc03481cd271e26ec46984fb02f2241203fc06900fe070c20a84af1372078c2d78013120a00848ee82e3137d12be0e18069082a00cc03f84af1256241420d89b9071a117c28d860f0e3a10b44e185a1134216940a1819b254a30dc4ba44af8eaa271a20ac41500fd0dde1c683771205070e905807e83531b940af91ea80ff01a44a9807f12b200cc3aa922912e101fe03f8965271e183a03fc95d123a073403f81a90106256a0d4d58302864e3c47e40838aee116c009845d0036020a03fc45b0026117400d807f12b615dc041c5af095e142425881eb03d2020a03fc4f708fa1a1425d85a5028e444ca1d9190806701a403f80330352254c0e1895d123a1cb49c7884123821f740f588fd03361b2c9d288c4838700cc03481a912a601fc78d891d12b219244ae88c50166004c01080c50386256c73c86cb0fba21048c281250ac6066c1f0887e838723144ad845b0026006c4a6808700e637ac23187dc835306a448581c30f9221744ee47c98386242c03f8e5912961cb49c791c10ffe07ac48c86cb230223e23a1c1eb2289072e31f81cb09f6277a31fc4f909ee237a0e1c07f0af216c428781a90c7e01fc2bc85b109ea1d0c4ea890b0066073446d80d5108223cc0cd93fb134605940e189ce8e874fd403f463f80fe0734abf938f0c1e1d0c31f891502b624fc2a089ec8e8701fc2bc85b109ea4e3cabf81cd0e8623ec45f856701aa24dc32487c912651d0e03f957f1216073447488e12afe4e3c45c81430ace056c2d2819d0a2216a425d890d0f4e4b7c96d88cf260a1b2ca7d88450e862012486c63925da14a20e1c4bb0b52070c3d387ab284620f43a0933291d3169403f938f0af216c427a890b039a035448684bb2aba02cc96687831056042c26a8671053e23a4092490d921e4bb48c0490b835201fc0198069039a26e4495819d271e241430789c30b4a) (ReplayFast.packedGroup 6 0x4744577870c94b32564362494b91060fac5bd80050572081c4a58af717820f9c52c8b9895ef48d45e18537237215d42b88acb070e4a7c479494b840e0ae444183eb16f60f9c2e49461062e0074007894b178248d4a408bc30aea2b2c065838711e5252e5b883e70b9251842e382b9000a220c4a583eb16f6251c57b8bc30e1648c432385f515962da40a2838315e52bde2e485c5040e0ae4002888312960fac5bd894715ed2dc61f385c9062651842e2820705720014441894b07d62dec4a3854f0dde52045e18bc115ef1b3c3c8907a840f0014441894b07ce2e641f58947088e473c1e2820728c20c5c007816f22e6082c2e3864704362f0c1b4854f0a6a2f0452cd38f0fed081e1f583e7078a473c0028883088e17243798479040e086c1b4855114b214d45e04a59800a220c1f38af717310ae61f583e7057225748b1800515ba029c93183e707d60ae40028add003a296457cc6c70e6d2bde0b58c330fee2f0a56ec66b28ae1cda491c3130622175c00e827e8573001444183e7088e0fac57b82b9124619ac39b492397322dec006809d1246082c8b985fb0e162f0c861830515f1248e34889d916e226bc5c581e5031a062c8e88361146e29e45e18add01fe3a7215cc3e707d6458c00282b928ae0034a2289230d212bde1f383eb22c600144418b7b03fe1a444ec829b11f60ae4a2b800d124750f493148fb91f6431419590ec800b220c1f38b9907d62dec22387310e6a00141008b6915ee0a6c1418b4516ea248c57c4b75a2c62bee4ae8afa968b07fc8318335063a2bd413c8fca95ef2dec1008b691732111c57b8b5915f322b45c54af792ba09e409e945907930f2419a8f47051e3d721e4d409207d00164418af717861cd439883eb16f60f9c00282790bda459c00e800f07922d147ef8feb22c60e1c7e48acb052a07940618e9887930fac1f3844711061cd457b8bc315f21cc4002916702de003c00e813d0bda09e44ae8b9916f60f241b4854f0b42458c482881b018614c40f287f717810f2600285ed088e2f0c57c8add16ed00162238bc315f20d840028b7515ba0f245bbcb7b20060a841448e9d1f9a0b5403c86b696eb2be45cc83c91fc63f7c6d08399070e0c7c7e48acb1e62458c0ed85a1014e4eca1e4c21b041900161b08b7b000a0f241508fdd20fe083412b870521090f268628ff70e0a083412b90d2800b0d845bd8b751f963fc46d18ff526d20f241c28ff90bae2da4002952c96eb08342468257008e3b6257ccb9916f62e2c9e38373060a248c5ac8b71054212340238ed295ef1cd444183e717320fac5bd84470db21b5c5e08af717164f1c182892316b20a8414d8b7108f24b9c7378ed7028a2be25acc30521062d6483f4923860a433c4918af896e30c147f88ff516b30dc457cc3fd1596076c5ab4af791061b645e0873107ce0fac5bd844715b62bdc5b4820d04022be48b18b4505e207ac51b4b459fbe368479893a915f704f42d04af991060fac5bd83e7088e1cc439a86d917822b6c57b8b690402083436986d715f22bec7ef8da11e623fac1c193a9052a2b2c8b38e9903ca003c93f4afb9296251c1788905146e0484a8c4af99f9a3f2412782f1120a383c08e8a3695ef1b4c377952c95eb3d447a3829b1e5d2bce7ab8f7705123d2a3fbc6cf0606220c29083eb08660f442048af115961c5c0f18c39156a2b040d28401074a1fdc89194ad15852bc61f383eb028a0e1c4d38f570e6a17b47bb829b1e692b761c2821b16d12b6e2908ab9a71e0542551cf2d0e6a3caa549c0b125d109ae1c381410ada09aa543c4bb0f9129e653c829b0542377253cce1b053237ba535cefb05363a820e8c9af03a24c62139c2730249299e1b991f294cb1b9c3d491c90a4918fe31f92de89db13ac2768685019e44943a446c586264f1c362923094bb02c49104a25920a3fac825828d1d992816479858b121520ce05987a110664a143cb43d387be0f4c5cb4a039f9e2fcc1f88c008c470db431149f9aabe3e541958fba93eb06749b243c9879251624f7c9ef13ea3f4414a8ea093eb0a9c1478eb493df3bec809828d20e5279e09a8295054e3f324f2c09b1031278e83386ff20c127866358b6718be25e463249df8aaa43324ecc9d913be422c18e8fee93bf0cdc1908fdc93bb3afc1908ed093b3426c7ef832b20fd27560b88429256d191e323870a93a7506c8999494939f0f7c4e5c147138f21ac4e2d13d2539270e2b58823238e4a5c24f47bb80ee1eec9e5424d8bd6093488842bf8c020afc23c49c18fe60ea24dfc32728c20c8a4ddc7990a7e550a4dccedd1dfe0e6475e49b59f0a3d4c1cc8f6a936705041c18eec9363051c0a08b20935f003493d49a3828201c4abc45738ae6268c36d8708926f0dc449b49ab828a2e824d3c387028a1b3c7bd49a38bf217dc8d9499b866a3fd24cac1a30b4e20043cc920093170e1c9a94849834621224b8c1dd185121060a08840858b0b144b6d1a70249258623d853d0a49257628f8dd292b316048e849538852064a49bc305217d226e2aa855706c91c0e254889a8a3703d417d44cf83f6147428d8663244d12d611d93b8847f097c11f8362808714642a9854b27ce528402184b485f3182c2f382510e0618c210bc611042d0af612882f8829f24dc6cf82bd042224dc6cf851d0a3215542a5814f1b7e)) (q (ReplayFast.packedGroup 6 0x105620a86470e0251c220acbdd06c61d1c37f84150e0a31e481390210d5231ee83d938126d531e619a8f891f1a3d7c354829b1f15105620a909b17cb0a6414d82831dd643b415d90668dff1c0437f841506823dd47bc8f570d520a6c7bb4bdd870a04943a38c7896d7111c1f383eb129604945b58bdd0c8e10043a38be518f3080420ac4151fbe4014354900305420a2474e8c65a7023f325f2c1e316852f761c38385271e2ada5b5cb67132208042008f39202a0ce432345c78b8e1724577d24504fd252e98284f382ea0f9c9e38aef07ce05d4188800f003a0fac49183c5235e4f1c002844709e6252c1b98371172e2de456483ff04e20794061494b8c8e0ffc2018b6d169223cc0ef80c28c8f439c7b783411ffd13ce1f381750622003c00e83eb12460f14002844716fa2dac5c480cb04e223cc2008387168e076c55d4175800a05d4279864708020ffc4a546478c8e1cd4398844707ce0fac44d812517ba2b6e6e58adb09222f925eec3eb088e191c39a889b0e620f9c5ee8c65053631de6d48ada98cb0f9c22383eb0c8e1cd444d8bdd077e0c748094bdd8922278c5ee8c5fa19e0c7c7c14bdd85423b5c18f8e749137423c87281250542266c4f18ee08c8f00142798175088e0f9c1f5889b0c8e0ffc4924927834a47ec64c43bf9fea0efc14d8283219e0aec8294925888e0c1486090d1024a0cdc19c8ff51eca445c15f90cf05420a2476b865f20a5191e1f583e7088e00140ba84f311362dac5ee864721ce2dc4860832d0656417c7b78fff222e0afc32f946321c9191e2238927124a317c868833706721c047fa8f651712445c23c94e70b92191a62fc927124a111c190831d063e40547c2911708f2539c2e485fb0c8e442c3828b889137226c4958bdd8802252e0f18b469257252c847489b87fe0c1484144f382ea0f9c5be889b06e213ca44dc3eb07ce2db4223889b211e43044958735133643944f194629257111c494892b21ce0cb41958f6f1ffe445ca7384790b9217ec32390e30dfe2e5a44dc3e702ea2df4002840303c62d22103c6d30dae192caa64175800a111c1f383eb040e1cc439a889b02ea2db45ee8c5f115a2db45ad820d04022ddc80193691f9a0a247ef4c5f986e266a5eec3eb040e111c5ee8c37915a083261ac31f1dad2f967ad831f21052f761f583e702ea2db449584471136081c39a873106c2496c0028adb17ba4ea45f0831d0e8e42249b48fca97c30f9c1f58feb0e8e3cc47f693690c3e3f2414a8e9901364de45ef81e50cca11340a84bdd97ba22b45ad4bdd87060bc455e81e514512b6e2ac8bdd1fc6404c1508adb14d6458c04e8bdf0b4105d622382070e6a1cc400283e707d622b41068af702ea266c5ee820d1336226c7f1901305422b6c5359163013a16842ac8bdfa6f2077c9d94bdd97ba0c748414bdd85360c748674175841a10045ee817513212f7610686d9146605ac0b8815116a62d0c55a83b1028a2f6e1c18f3493232d9c5aa820103b6077c5648a35070626420bac40102ea28ee1c283871686076c55b417586c22ddc16a817514764dd41cc937c96ef47945acc747200a0a6c8754af787d6049256dc2892675278e30292e6936b003404d848d1209266e84790e505363ffa2acc55913363d922acc31d063e3ce2103c005088e0f9c1f58b77040e2e5c5bc8559136a2d54200908f2182439c5b8832b20be0ae47ff49b583b6077c5648a35115a2de45cb8b6705e22b6c0e689d88ab3111c5bb820707ce2e5c002855908022d5445681db16ce0e0c564494ba1560c848414559888e0fac2ac90d1063a0c7c80a84051f09156622383eb06420cdc19c8f651fea101645694e6840f0fac09283e7040e10141c384f3a71e2af2202c44706c20014202907f26f6413c16a89b4880b081c2238361000a0f9c1f5840513c613cc9c781eb03c630e455e8a2916922e3c4bf86a1172513ce84c90ef20ca0cb419582891ef24014a3290ea880b111c2ac8361000a0f9c1f5916305a60b5427989e3172643bc9c781eb03c630e41968abd14522d240108b8e840f111c1b0800507d6081c4a582d5136a278c87790e9065a0cac7bc84052009278e3a390e7065a0cac37f8f6f1ffe101487149b5a1821d1c863494b888e0d84002894b0e0243443a382d521b5252e002844707ce0fac18e832106c20ae480a874705aa409a15cc8ad0399081e10382b912961c049bb494b85060a24143894b06420e6488689b9058240524a5d0c30e023fec3f3c25722d90ae615c870120b50ae618e8321063e3f6c4da847928ca1c142fd87e6840f4dd45b89067209e278c196832b1e9610147e640059106111c1f383eb16f62e6400282b9040e252c5658af717162ddc5e1838716b24dd25bbcc3314652d665bd844716b22dc6141828926f60a1c1cc937e96b3111c1b09067209e0cb41958f4b1f9a086ca734af7860a2d641b8937b209d2b6e1c182f126e9252e103800511060f9c5cc83eb16f6111c0f28a3715b62e2c1b0816b06ca153c4a58691032a086c7474adb83ca28dc0ed8b5716b21fbc1788bc31cf22da24a5c207000a220c1f58b7b088e2b6c5e091b3239e276417888ad16d1081e15c888307ce0fac5bd8207129646bc09d8adb1782549c5e18af7271e2b2a57bc177070e053402288f292970f9c002888312962f0c577c5790e1b) (q (ReplayFast.packedGroup 6 0x18543284243826e240401283eb024a076e44180050402063417881eb143d06360a08bda829b400c12382a10d0a3a7409086b6826f24040128883088e0f9c1f5814d003a147c09d813903b604dc092820116e219547e64137826e04ec28f801704860e1411b824f14da07940c5818d1c1a25f44da822a94db05446b68a6a83b7053409b813b004a0014441844707a2076c0a48a6d1ada04c463941db834631c40a8936510d6076c639879917a628cc8a8945c94db0fac1b1814d0a3e24040128005110607ac51d897b16b105360f5814c94d70e0c1c28b40829b2404012800511060fac0a6897b12fa023c536497d85e204924bdca5b01620d8a0a6c13d120229ac566814d15720094441897b07d60d8c4be89010a3256940a58c7302622d6674e83b905363ba20a6d38f02992b365668e9d048a3792566c243049e3772535c3eb01912406012800511060f9c1f5890094b33d5c19b8f5e865329645358f57065241fa535c335063a3d5252ccfdf27523cc251dc01d001e030a4daca331565266e1008fdf02620e0c5a08d6d167e054449fc1471e6124060f586c78192197c04789008cbf3a64760831d066e0cd475f8ed104f239b22b8c93f0ae1191e2b79366877f29ac762439b9f960e6c3a383bf21050e6e1cd829b21ae37449b4439b9b824da484440258e2e0f9c1f583d1004a04fc57b839b0e6a09e40ba86470cca0c747e582670cbd199622384151135197e0d183a90ff61e840da8299054e421a20aca3b082a0a6ca2f464787d60f9c2238af707361cc439a802504f219dc20083ff0c8e05d40d183d10e8e197c1238fcb120a0e6449f8fd9136a4de45ef81e503be0474332918329f22f74566467798ee266a32fd163088e191c2008747048e197c6d690230b420a840538bdf1205197e33482d504fe0d844d781db03ca19dc5e346479fc636847ee874707323fb49b48fc8873700941f386470cbe2764a3086c707361cda32fc647004a2bdc47d83e707361cdc38f872128c229641908ff71f960a8432f8e9a94b341ec32f936a8c8f009457b88fb066e191c52c8299132224fc6c64a598c8e37344c8c9910e6d191e1f3871f0c8e518414d89d893230f9c1f58733019a15c4988439b804a2bdc47d83e7073636bc4ae83211b450e6e3998af7004a111c1f383eb019a15c41388401004a15c439983eb07ce033457b88fb07a21d1c1cd8fed1d323fbc38086a90e16264470280b903be307a1cdc39b050e3f6c7ec87010d521c2c7ea89911c0a094405c81df179915c639983eb13c90e6e3388e971d563aa41cc936307361c048d7813b16b229640a89527269615c435089e096b309443548ea494b3076c52c8bd091f7111c1f388fb1ffe36943a383b9048f3f7c8018c65048d0ee639983b891f7111c1f388fb13b2371484794610d8e0ee451dc415212e0a9c76048fb85360a642ac864787ce1c7c399946111f515662ac83b90e6d156649f8d7e87730f9c1f580cd13ca23ca170c733019904f60c5803f029900961f58125004a0ee439a8731088e0f9c1f5813d0ab2226a09ec02507721cd439883e707d62d64170813d26720b8a170cb5911e6458c57d8b7712a24da41508dc4827b0fac1f383b90e621cd40128b5908020ffc1e88647027a31bc2798a3b05c2264455b9527028a2d92637c1410162282c0ed8a3896b350a4567c903066a502c6bf8ec126d22d62481c747120504f61f583e7088e1cc439a8559070a0e0c10082e30e8e04f448181db05c2051c05888eb0db2292a170c1db144202d45a7413d84021cd4398844707ce0fac567890318de05d42798991140e04f436181710dde0bc40ec944d05c23fb2637c1470162283c50e952711d5240e7538d771d323aa49b48902959f282455a80b105e23a62323c1e503be31bc1c2838304022b645688ab505c6549c0a38ad68ab315645ba8270804b0ee439a844707ce0fac32380250ab2459c00e800f03d6030a012c3eb024a2b3c1f583e707721cd43238025063a0cd463c8af5013a4e04061800f22ce1d1c7b44c7984ce0a0c1e44acf88020fac1f383b90e6a191c1e881e503be31bc1c18acf04020092637cb4303462b32012c3eb07ce0ee439a86470e8e0094637831f1f964e047fc4c6f9e663d041cc938115e919de1c2838305e231bc0ed8a1d0cee283a637ca09149628f40b58a32959b1b2c5668873070e2f3c36c8bd0804b1cd4398844707ce0fac0fe895d027a1b0c8b3801d001e00940618121022616848b182eb0d7617dc9f24bdd870a0e0c128824f15b2386431d8e508c8f111c44d8647024a2dae3a38c648c8f049420ad40b27022dda1dcc717088e0f9c1f583d10d220c0c5b58125082a2f741dc80ab1382191c3a38c6506822b949c08f7898cb3f7c8029003051231924e0c1a3066e0ce47988f3f036a0a244e0879887730ee419b833905c50ee663783b91fbd31be1a08f57053250a25eecb6b082a0fac09283e70d2225743998bdd17ca03344794be5866e0ce47988e69019a0a1c7974bdd87d607ac0644ae586823d5c1418f4a882b0fac09283e7082a426c5f29006882b0fac1f38447082a049434886ff202a3d0c3a381470282409c63d8fef07ce25741f58733019a3f6c1438eab288e2b9412782f11c3a04744754ae598de296457246ff866a3d7c14c829b050639fc7c582bb1ea5) (ReplayFast.packedGroup 6 0x2841f5813f048623cc5f2825d9d560a1c7ed424381f60f9c09b895d03fa009422383eb0c1209e418883170bba1bcc0b98027007a522207dc3e7026e02841f580fb120a090c171825d04e20ce483d9167061f007413cc00f0195097613c825c85c73f34144900284e32bd41448f3e84bb2be4a3042438506502c14d8337168a41f207dc13701420f9c07d940b07920cdc13c907a81f704dc18180a1034e053422383e707a23f8c7ef8feb1f920a541ce865f01f61cc438f907b28c2270207dcfeb07ce04dc4ae81a707d61cdc13c91671e6228ec40d8141023a044c0908fe51c223c5407d8fe6826f02840a6844707ce0fac57b8137048609741388731281a19dc1cc814f1f9a0c7c4f28af484e3276483d832106562dc47e6425d888e05340508af7026e090c39a85710d21090e4798271063a0c841cc8fc91fb61cd4482413795ee02847e587350d2227642b8936326c23aba050c3e707d6458c9c782e312460c3c39887350142027405389af0652049409b88fd0b4104de121942881430fac1f3938f05c6248c18787350e6207ec0d3814d004a220c223827f0bb219a40508329024a04dc14d93a72892254209bc1250cee04dc7998f351e820c143a38b0b040e0e1c6784137824a051c0a081371fe23fe43a38b3f161635b41b98b40826f0c1418f8b77161502861f383eb04fe17649c782e312460c3c3989163004a111c09f81510a32028412e85a127662f7c0ef812507ce0fac169938f05c6248c187873503f6069c4418363026e023c363829b1db60c7477443638e6a1cc40d3814d1106111c1f383eb0cee0e141b18ea71fee0c149c443858e6a1cc40d3888307ce0fac5f086c686c70a8453c8e9b1cc2240c18280f914f909768b1813d02721682050c6690bb207ec12e82ed007e017405085a0861f1a444d78adc85c7009422383e707d622b4950821b05c60c3c38f92450cd50c3e39b86630d52324a171c3e707d61cc45ba41a7a71e13cc012821b07a20534002817506060c3c0c681a7088e0f9c1b182e316a90d8e2798175088e0f9c377894b0d865132187c1a709e605d4012844707ce2b24377894b0d8654b20d3c17506060534002871709e6009422383d10dc6069c0f18ab5034a10041d287fb0fea390445081c70e92033c342922e834f13cc012844707ce069c171c1df2542086c326825d00fe005c0078084834f0f440a6800502ea0c0c0c684f3004a07ac61c821b04ba4a343fb88bf16a5063638b81a50802069c530414d83d60fac1f3814d16da05d4514938f157a06345cb838703c62d2461c8b8f12fe2e4ca4f8b9502a22bc20c6c14d07ce2af41f58b6d000a35b45ca8151028a0632170c21b192d090e32f890516ea4e9c14d8e9d063e3a6a0a6c243028204fc57b814d1106111c1f383eb271e07aca4a8b1914221cc439a80b10c8e2b3c1df424383c62bdc0a680251106111c1f383eb07a2090c9c781eb0ade2b4c58c8a11016206d43cc915125be2bf4456934d0e621cd413c86472851091e0c5888c8487078c57b814d07ce0f440bb8d6d048630040f5819d02b64e0c54481b50f321e748a891c716de2f5c68891311a05090e0f5838703c62bdc44183e707a2090c60193731515090e57b814d0a32111c1f383eb061e23ec1dc873104f2199433b8747048d05361f5812507ce090c0a6814706c5053655c82e1029a090c1f382e306c74e3c58a42e38aca0d8a170c243271e0e6a0a6c243004a220c22383e707d60f4479c814d05c60b840558f410e8e345c1c292e91a3105366c88f3507ce0fac39a87331e861c045f2814d0737220c1f38b19031a2c5a121c02511060f9c1f58177028205441878d170ace0d8c79a83871a32090c1c2c2e1131d0d8e1f383eb07a2076c63c8af522c60d8c1948a590e622bea1b1c5a505320a6c0da8f770f3a0cdc4c1430f861e076c63c8af5026e296414d8f77066e3e2a0edc3e707d6076a187c18d004a111c1f383eb1e6a3ce41b883870e8e33147a082e10d524a82170c30f1e61063622383e707d606347988f390e8e3d04170830f85c63cfc9c082891e5d0b8601282438e6a39e20c6c3e707d606340edc7350e661a444ae80cd03b60a0c52c41db9e960cdc7a9418d804a111c1f383eb18f22bd409b869118661c3449194e90a9e0c3ca964137888e0f9c1f587310cca2dd418e839a804b04dc01283e707a22d6c1f58363271e2b7c0c68d6d189607ac0f18a5326e62f220c6c3e7004a04dc5ad83d107d60d8c4418c4d271e2b7c0a0844702a231240ed8c41031a312c4d383870e6a3dbc20a8f3483b704dc01283e718922d6c1f58363110631349c7815115be0504223837112ea3dbc79a8d9715ca0b8420a418d831a07ac529418d816206d43ce91230e561b2c9824137804a0f9c1f5938f026e04941008fdf07060e1455e8b171ada054449f8b14826f07ac9c78137004a0fac1d881db07d6049422383e705e228a45088383031a3ffc74e857116d5076e1f583e714bd05360f280c8826f009444183e707d62e64647813703ca2a2c17886c6826f0f9c441802507d6323c1008b991336076c178815114da2a2c28c83b90299009601280050346220c1f583d1026e090c9c781eb15d2050452d897b0caa04c41b88c73188635b48c68c7118c2022c4398071066e37e232ac0c91ce1090e9c782428ca3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28439b4131910600141f58025239e0f9c06185ed05ca14dc0a68271088e04dc0988c910bf64b9c050824282eb0e1c59f856502e90286223821b014232420cacaf31eae0b041438e7082eb2cfc4248b18818700140128883088e0fac1b080c3032e072c0ba9453032a1cd44f18847029a090a0cac00507d600948e788830a6a05340b982871eaa3d7c1908f56829b051c0a08b3e8263162c114814d048629ac098814115cd05d60b581750329072e02082550415065e1f58447080a00920bac54f06c905be1f5817481870fac1f38447004a0ae40b789e3018605d606481e5237505be1f583e7088e009415c83610fce05bc12a8175027e124415f81cb04ba0a541909059054240f20bac3eb004a05bc11691cf02ea030c39a825d0556050418f905720b23abc82a81971c51030e0618f4b20ce0cb482740c381863d4c18f905a82df0834a73858b029a0a54061c33906423d2200ec025088e0f9c1f580c3003a17b461b401d803a05ba0bac17501623ac4735831f1d5d05be13c816f01e20fac1f38447004a0ac40ba80b1055e0ae417141cb880a072a171ceaf04ba0c8414a42b184e20b940d3825d052a0ce4155cf511e8e0a847354295a09a3af4150907c84f305bc01283e707d6099c13c82ab015602c4143829502ea17b400e825d067242f2155c27902de007413380f1004a0f9c1f582ab0bda069c12e83391da20a2478742ab888e009415582af915a08a2155c26704ba0c7c76d82891d7d09e6133816f01e200941f5827902ea02c40b98491057e032412e89dd05123b6c1908f0e82e700941f582ab05120abc7bb8f671cf60c844f18172855f1cd416081ca84f303c41f583e7004a0b940d3801d0487090c14382951eb9090e73682891cf5007601283eb003a162a0d3d2e7147653ba0b9cf5f1cfe0a241608f8a82df009422383e707d6069c0b78173048617b413890750672417a121c173115a162c11481cd029a0c7c829417382e622b4a7381cd1e9d05ce13882e51e9d05be012844707ce0fac0b782e305620b94121416f804a111c1f383eb02e617b4157844704f20ce40b780c91dc105ce1338025088e0fac45681730b1608a461a814c85cb11e42e4946085c70a1c14a8f5b057e42a2157c287211e0ce48554279a1563bfc14482c12219069e13c81e303d60fac1f38447004a04dc8e783d11452069c544819d26ca27dc475427983c610040f581a682df05bc22388ad043609c417282e70226045c12e86a9192109c62e3953f22e50976486890a834f0fac1f38025088e04dc9c78a4b141200741c3816f8b1608a40e6814c818705bc06181e3034e100412e41a787ce069a061c16f07ce030c13c8401271e078c56840c389e602c4078802507ce0fac0bb8271055e1244a91804b057e26bc38580c326da33141c39400855f0f9c13889a109e60504058816f07d600941e281f705560bc462080fb05863314133838715e60b0473842ab9eae3d54736832113c63d7a138c4f301620f440a081b50f3e1f3c0bb80f102de0fac1f38025078a07fc2238271055e3d541cc82aa855f0fac1f38447004a0f1407884f3016205dc138814102de0b0c1cc82af058239ba161c3e707d60b0c0e58d711cd61d1c39893691cf90b0e07880c8855f0e641448f6684e3124402582bf135e030c9b689b928020c844ee8eaf05123b6a0b7c4f307d60f9c01283c5088e0f440b780b104e21c5c0d182af028206d43cc87f3074e0ac4121c491057e24ac144824285633d6c73a828905823e0a157c4f302de0fac0128447016203c48e7938f13ee05445838147019239d2156c847236509c61388279a71e2bf2138c141036a1e648a8931f03c62f9a0b7c3e7034e05bc9c781eb141d05be279816f07a205040da879922a229840f1825d83d628f20b7c1e307ce05bc0d3c1eb14dd05be22383eb07ce00941e2817309e6473c1e8871703460e9c3fc87fb0f9e1e8443581a70542076c12194650a6e2fc4475816f03ca2c1a121d0cf21ca0c8488641db804a111c1f587351136124462f41a7804a07fc22383e707d60f4484782ad125619c43988ada82e70a1c14a892b0e6a42a20b7c1a30e2e050453087a70fea0e9c1438f5b092224aa09bc16f0fce0d842f6813682df1bbc38587110bda1544519414d921a281209bc6ef18660da200ec3eb07ce009422388ad0bda086c3ee81eb03c600741db94730e6e154406685b10d560b9a00ec8ad0436005c00e816f05620da417382e50a9e03bc27385b081f739e439a820681431aa41734029944a00a41538c5c80533a641478eac804b0fac09280a101f600a40a6802511e63f7c2b88ae4804b05340148137004a0f9c19b833904e23cc20a6c02901f61ccc39a83e7026e257484d8fef13221bfa014c0fb0e6a02841f380290506053483386ff0ae222520a6c029053203ec399873506820cdc2ac81da805303ec39a867107ce04dc4ae830303fa05340d381a3004a08b422383eb08660f44121825d01560b0c0da87990f3a1e7c3f187cf068a0abc1718d931b1e3ce4a238f3d0c120e749f482791e760c4418b85f10bba1bcc0b98027005200f46fc8105092a0bfc3ea916908d6169ca1942e3826e00941f3827084bb03ec399873507ce04dc4ae80a1004a0fac479825d17ca09c609d91af027a5222121c0fb0e661cd41f3813712ba) (ReplayFast.packedGroup 6 0x32d2204c0b103690f9605883e303750f2639484468043102459883c9183a0f946938c39248634e4475844b1aa249a42818bb31a960504010444b879230741f28d27248623ac61c8d3908122cc42258d4b02f313ec0bc444b88122cc41e48c1d07ca349c92188eb187234e45d9815b0a0616c42a6844b08bb1ea48e3838723d1112e93280cf09e1101697f926a879310146a9844b1aa215e4ab78d2707923384373840916622ecc93485ab1872140c69c8f9f1a95112e2028d5308961d54693444b881249440f1844b19c21d6c6848b31080a354c8ae8bb2889723ac59891950b3e05445d9958f028232a406480b11ccd1026905938f183a0f946934405880a30741f293f11a4d101638e841b085a349c5d98ce107ca30749058b31028210246848723088e354c202875511d635449349185187213d46548d3905e602c41dc44478356109c94589df225910261f28c1d24162cc40a0815f07e210246a984471aa2446c979898a888f0f948eb8c1c88130f9460e915d24162cc2202c3e5183a0e2420443e5880a0f946a8857903824c0a202c3e51aa227b44f5953d176623ac2028d530792338489087ab0f1249a461c84f50a0634e46a580d525861a54631440587ca10146a843e58eaa354c1f2842b19c10f9622388eb07ca5584598444787ee05945d992db080a3544372877b1872352c9ab8d38880b27b44f581d287cb07040bb84330eaa23946a943c987ca23ac1e4956116621d546a88389185e30745d98d39033a0dfc0a0856b0a550f962238c1d080a0bd41798c63024a30e43d683e5230a34e46a88b3110f23422223c0f124162cc43aa8d510e5a49a45d98151028230e43d68c63243a51bc20ac2f51bf5101620284098eaa3542202c3fb24d213d461c87ad0a0634e46318d4b00e60354925948e87cb482c60e83fb23e22ecc0ce81e711d61d546a8926907be1eb42818c631a960df417a87da87930fd41fd8d09113e30721e2c3c5079240341548ea487930a941538ef2878b3c2c80f82a322090d7e33683c086bb0d741af8064877f19b42d043aba6aa0eaca2194f4877301c41bf9211021d0ede4d889ab157d0ec6728873c851b108c350855a826b279c8318135051a400a195c295045e08cc1cb432991c60cac145832886570cac80543a98e961afc37d43a58a72049217bc5c91f55013633f8699238a013417b92c6873b08ec2f193b88737002c00a80ca8733015c3069336872f38c41458e26870b15342a7862486df39b46f0817b1d810d8e8248ecb052242821b0d09d1d8e0a448224351850e0a74836434d84ba0b9a1a2c5bb0b7a1a32195c8e3050a3f9a194d06b0506427a192c45d08be13ac0094317824a0a4e54d831705260a1414f8fd685273fac1498fc8862f2a6c98582a5072d06f60de81248623174431d86de84ff112c13f40fb813a03ea172c09d04fd0b8e73c8b4285870f9c95342bf82b61cac422844922a21a9a15cc5a306a10ac6a348b0e855f0abc7fe905d05064232157c2af207e0a5c7e642af85160a147ef42ad8e3e1b5439c42ab9f7e3f041428fc4852b0a548158283205d0a5614b828b2051085e2f1821684f32b2c8938bc084e30f8c6ae8d53167e02e4135425d8d42004c9f242438d964e4a114c4bb03461c5c402420d966635445da8c1f0e56395c98f42078fe2081c77c828720e1081e14e82851d790016ad48349000a4bda0edc20703b63d5a103c32503b7081c19881da840f3d6418d8f5483cb0b6c35b41df8b3612141c541db863e42020dec90f037a076c143891683b706f4837829d1d7506f614f82a105123aca0d3c5190b41065e0a3913b227a54020cac8a30e9105d62c08f8f1ca2545c9184173828e16940de913a82df051c0a08b1480ff086c03f41378aea007207dc03d0195030e06183e51f2e0a6474840c39f2253ac74240a1804a113a014c905005100969c780c3014205441f58433081200141a484f307ce00941e281f7088e03ec09b932b07fe0c1448a8a6721062cf44928735040e083209bc3eb088e009400283e706920f142798433014210240a880c301f62c540a381371ede3d6c7b283211f0a278c0ed82a11ce904de002834909e602841f383eb088e00941e284330812054406180fb162a051c2018ad303be28440588173058503ee1b881411ede3d843a3834d1ef23d1416a81951e95030e050815107d600141a484f307ce00941e281ff1106111c1e8814d01862c6468b837112ea4dbc7b78f610d9634641a6870b0fce3d12061c883000a0d2427980a107ce0fac0a68151004a0f140fb83051ec20dbc0ba837115d22d0448c80fa81430fac0988024803b473c156400587d604941f58025239e220c1f383d1003a00140508cc70346030c248952300960afc0b7870b19e24d9467791b30aea26bc585936d070e0972061c1a3018604c4677936510d633c43ce9123026e1b2c439938f161504de385916d0c9e337494e8ce48263473c4fb40c3a39e051c0a08cef161615d4423853681434e3c441800507d600948e783e7018617b41728537029a09c41818447026e0f440508041288a2bcc39b81750e2a34646ae81a310d61e643f983a9048604740d340a1910600141f58025239e0f9c06185ed05ca14dc0a682710606111c09b83d102623d2c535817518e634646ae81a310d61e643f983a90e2a)) (q (ReplayFast.packedGroup 6 0x195654f90d914b5184e05c92188633471c8918319253a33722f8ca7d0b7e2a7a2abc1430b4a155c04781b50f3a471c89183190caa233a2abcc83194a16fc656447f87aa38249fb446998ce1fb469e41f19cda10ec73a405b8ace050c2d585a50a2256dc0af831906ea1b9c1fc85bf0aae1e343c7843d103a11542f884690fd2227471d83532a9e07c40dc91e70d7a016c30981a1033e1d2400485c30d0e11fa323c7232b6e191c36595728ccb0f7c092840905e638ec404865f87f24c9232acce508c63372280c4f517ea0674a5f8ceb0a0218ea327cd6900de546a323c143063246a4204463b99ca273c66e462d824a182648887a68bdf0fcc22345ed94fa4fcc52645dda7a21e1a204c4ed081204922ecca7d224229322c7c19d0ace0f7c2c743198ace0c622dfc15f06ea488a2c1c7a524520f4c2c1857b0e3a55843bd85b1241613d42df819d27e621ac3cc85d90dee47f4a3583ef0e6e1b2c22345d99f9e29ec9258ce88b7f16fc52545c988fa13dc71f924e8a1b193428645c79a222bac68545bf8b4a300460f877b1872068c0598797184a305c3cf84bb08c626622dec563298116ee23e84f72321166e4e78b328b1f264c8d4886a8b0710ac3d2858f190a48a43d292331406166c61885828b371e941e883d5198a0dd496589748b1f2c249f98c8515b1160e5f9862d1801156634f86b68aaf16943938e5d119d15463a987510aba55920c7c4f9031d14de01e95670189061e0fd81f7030e4e840144017802e059c96c4535858e51dc1654317858e0c5a278ce3b27ed13ae0d189ce85df0bbc2224447833a21ac4dd887e87c31c3c36b873684e304fc8d0426b939e2c02086c5a515fa32f423188ce820f01c427d810c811b02340eb8c8511c9023604681d7020e09ac59e8c291aba0fec3ca856106fe5372135c08d09d6041c046826b18560f8468b918504e204921f0cc2b033a0fcc420426b8eaa0232083c08d020e2cf46ae8c3924a23514475856b00e209ac68a844707c202c4179828d19da4eb46ab84fb089705041dc428d82be0dd41fc879a84d749444758b3d1872351403881a307aa09ac2218fa1004109ae4758b3d1a8a01c401084fd2722484c3cb4107811a13ac046925111d630e43aa8d4700e209ac22583e101620bcc08387851c7655b2083c107021e033c27a84fb051a3562135cc39011a1d546a3925111d6345c0d183d5004205042d385ee81271e343f48524811b075c5908d33012623942158ccf085e21ec046859f0a9e157461c925103b216c468f88eb019e008427a8071263602cc8c9409383ae34cc5908d350dc613c4605809319f2461429983e304d602e4010409383ae302c61c8d1f0e2e298420087a70f5e38ec45387490d0a008427981250d021adc35984f50a06143c3138d2d012623aa278c1d71872347c590925111d613c429a93ad240a1dfc69680cf0a6602c41db83e32ae2563229ac1d71872347c590925111d601c46998cf9034600842d383b707b216fa278c1d71a6630e468f8b2124a223ac0388ccf06f64c6c3c78793105a1e242788cf9084606ac3bf87230a6602c401080c90b4e13f49a480cf240615442ab85b10b42140c25c866d29861352278d15d1a6913be0d183d5037513b61f0812489d71d5459f41d583c20752242d359058d075e9c781d6880b4b5c94492be83af077c0eb840511ce2e52202c1d716a6490c475802118722eac27e8ac700e24fc42028bc1177e29843d491c7000a49ac5c3440591d62b1c5d580710af213ac5dc850325f654ac29641d791ce075a0c7c0b30b4e12ecaae818e86af1e0c08441d783ae077e0f1955883af008429b8c39248623ac05981d71226245458a8ad7165613f42c18b370a06077c8c541d7a48623ac61c81d706ae2ffc6878d010a0615ac03892691a2a12140028cc286af075c010924311d602cc61c835712c625946118c150a06462c27e81df804a101498b868103be1db435d4405824a032429a435783ae490c4758c3927e20d5c93484f50a0613c469f4357a486075c9f8815b11d630e401085a706ae34fc6a38d450a06298437185b10f4e153471d84ed0236166c2ac4357a486075c9f888eb004202cc61c85370b4e13f4038835714c21e9c3d58e3b0f121e5c08d810907a2049406793170b364bdc2778d57080a339a1abc4331ab21d5c28188a910ae0d5a2b8c7ab0f1204221abc6a10a5a1334abb8f0883af490c61c85370042075c5ff85831a01075e010924311d602cc61c85370ae2305403893f11856075c614872d004a163a0ebc6e30e2e01c427c84bb0b4e10cc00281d717e2057c1bd926b0f1a1e3c3c987e91c7e14e471d91470f120d5c711811b187a1dbc9c8458f82a20f640a08dff2aee39ca2c1c8eb01aa2bac96b83d1107e11243d7952e8ae3169c2c18aeb0e2a0f6c2acd58f024914e627c88008a6f06740d18bfe8a6b0f6c778452b8b361ce2279c1a329ed13b60d28717080213b2278c5790ad601c40ad84eb1772343c6ac819d0e2e100453087a722fe1ea2275c15b0ad616b423e858e89cf035423e84fb25c112161bd84052252345c3bd8d0e874306d4909810e83af0ffc2008bf081d705b407581d6869f0dcc18291d522360e841a785910e3615143af84e08237068c08d4479882e1122235c825167d117e076801288971dfc65b44478efe) (ReplayFast.packedGroup 6 0x55c00495610b4a144421981f518720ddc281812f04da0f5438b82ef0f2e1e6420a89cf1a810bbe0fa826d07aa04bc2198097001255841bb850309ea016c0f8830b02ae307c6a6924b0f3221aa136c12f0866025c004956106ee140c27a8c3903e2016c6008d031a1634442e380d508fa2ac2097c433012e0024ab083770a0630e40fa805b03e2055c54e88ed11e22a245558aa514961c5c09741f580b607c404b80090af655842c184331a3230b4559833b07aa2bac6ad85030b61025e905800988620bbc0f8805b1872002450e8b17165a2ccc05981a325c500261ef814703e2016c2d2856706fe0cf40d1871707ea25cc3fe925f0a4e4e4c6b4847f0f32151c0ae815908b21b4436680310fe622740fa83a70e92196c04b85c30ece002434487cb097a09b44e782f315390cf6544833d1a0510c617781f100b6160c2198d1916822acc19d899708d10bbe1ef805b24a207c4177830b0862051c0ab85a510d61e643ce91512246163c0e2853f187220dc5968463166510c60f8925100b6169456c8c011872159c2938c1708c6307a097c3d50b4a144420a812f0f3213ca177c05b0b0634645a08877185907c602d8501028e0f7c0f8857b2b1255843919185187216c409284f50a06381421881b5033a0fec9f987991c76111c8a888090d96071c1778737019e19c435589e1294a29ec2dc8ce883e3051c02d8521086605448c281250a7a07c40f680c91c0a399a0f8c53d230a04942908151028e016c21180c91c0a07c229ed185024a30e41ef814700b60754218819d0b1e166c5964431982e10c460f450180b6160c21985012b1230b40ce833b2ac22acc05983df25c62bac6a491311ab5140602d858308662d040a1858f185a0754559833b016614043bf84ec8a0319dc23444eb8ac613dc50644dd85e622d2234cc391a9110562d492c085df0df417743a387f20fec5f9430b87ea0fec6004157833a068c600405b80b60c2c2c084152a7a0e8c0ce83fb028e0f7c9f9844710d61b2c3cc8959178a454471f92db02ae30e4934850300260064374846909ba273c53994f319ad137665f8a75257e337a234cc390e46461439b81250f224e244d2867713510e8ea9e85ab0b4a14440a383df187249a428183a312b21b2c1b2846903461c5c1fa91ad27261e6429d853d0ac638fc44e88051822290c60994a909ba1d221b2d26910a21abca138503002605d4390873b0f5a54f48c28365076604940648471a85600a21d1cc3907be051c1d1918508d2068c9958bed139e2faa234ca3f17f609ac5fc43a387be051c09284390cca0e8c5f6867717d510e65228a43086302e433b436582d61bbc20e8364882b0c2c02d8583082a0f7c218953d18721eb44ac88510d96189c21c81a30bde30844e78c188863105461c86c508624fcc0ce863a886310cc2188c030c462fd221ccc4d1a0a34345348a8a883f331c68688a51515105639185a52a7a30e4934918501920494276808f082a06740dd879922a2448420f86ef02d621443d686af22da1cec01483af875e0ecc1b2441f8a0217b220acc190d1a30821d0c6af09610c6637686e90d050c2e401805ba416016a135c0b30ced08a621c89ee821b0bd4348405b8b0616942888579071230e4934850300b6043413586ef02e20f7c00c86cb06160c6405984150b56051c0da86770f322c3c1148b28863328442758a1486172c4440a8b2684d749a42818c3906160c6405983df082a09ac0a3932b0cee2c3a135cafd034609aa18cca1f141e4cac508430b966a2c449958b02821b49a428184f518720e248c284ed024a3a2408692050f5a033c185831905e6042c3c28e3b028e1022185ce89164e285c571814705e601cc1d0410d824a3a24276830b06321054346810d160110562d28521165e513c59d81470ac6253a18cc5a5142a28642b18463028e44dc92e883686172cd45818a17021b051c332405ba4d2140c2bc8c390712160c29081430616016c37781710f5a054404580190d961cac42787a312e6043418c80b308e10c6654090d914a504360a18319021900660098bc50e12190c35787370b320e2c00c8884863333fc62380710829043654c8a830fda295a02dc5830632050c93485031872107c23480b300b6043442787a308e104360a1810d253a497c25d8cd680b70f7c02d446988d2567c2df8a8088d3159c2d28a73116629ba20fc14324d2140c27a85791872169420f8469197e33540d183d509d301c41bf8e0288d3057cacf8cff130e341a20fca752b3e2a0a18ccc3906321eb4234865506fe23243278d048633050c61c841f0be202cc18c879d08e30f7c0da431982860c6220fcd0d2b3e3392185c14324d2140c27a8c39071214843919185035613b4064812502a20c2c238841f240a1eb4045942b0c2602e46b88e7509d21d1c73e46138c26542c05883a100e201bc62d46139532295c10080751bf111c609280c909da1c8c0a185a508e2016c30981b51ae21e743cf85a1224620c425c85578e561b2426a44718ace050c238864701620bcc1d0807119a911c62d58a7515322a841b5c6e715510c2e29081510712461409280c909da06ac391814324d2140c0098c390af2155c04786ef02e2107c3d68d7108e2538c045942b00ca01441b5830b13a91a4627e8073272111a62348d0c8d1b051c33bc9c50369))) (q (q (ReplayFast.packedGroup 6 0xf4c19e8365243e143c0ab83f70746112c4698406874715bc61c843324a61c743ff86cb015e043c6b186e1229e0434a4f921f0a1e0f4c1fb8a0302ae470c19e836500260c141b683a312d2307c1aa920f23c6169c1f682750fca0eb409f945a874705948e5912086cb33146718cdb06ca068c2d381dd16124464229433da43e143c08791c3021a2a9454485a71872043454e80af14f60cf40ee8faf14390cf608680af14f6292c0b2912111a61ea4559833d1ac50df63788d62845310bc352410fa43e13d48e1856f015e0434914810f04520774a4f83d3230a101c09283a305e60d941be836d03b10df60868c1f0b7235321b2cce317e62bac67442298e46043c07891c30ade1464057810d086607b488c81ab0b42527c8c2866d024a4d9c00e88f283b302cc2d384470889043e08691c3015e043c0f3958914f6292c8c2819d224218b4552410f821a487c9148723238615bc05784332232143c53d8ab303da46141fc8423024a4d9c7028ee081d301c427d810e815f002408680af08563574046843301d207040ce83fb2ac223ac0108377016613d42818d5715d60354220915281d3002408680af011a27fc5008953185102be1b2859d085215bc28c837d015e06ac90280e9297246143918125003a168433684c10cf608a2057c56f0b6213d461c810d06ca067c214837d085616740b883d3015e2ccc6858d55154a353469d81a307ea01c41bf81411c0605f42c3878d0f1e471c71f8e3b1016388c0da80f5088902be1be83d30ade16c427a8c39021a00242d3846903b22d040578d4883b302cc2d395b307a613d41be8013021a076458b8b2d1672068c38b83f509de4a3c3cc86dd0daa1fcc71f93e5074e09b413380cf05d50766059837d021a10c40cd81a303b20fc468844318166169c1e9856f021a00243cb879d0f3e1f8c4188431251e44dc36584610a6204fc4d794b906fe26cc701834700e201ac68182f307ea3b12218c10d086213a46a044698b4e04345448ab31556287454e81a30e2e48042b587990ffa116e2a1841488a7050422943f19a06033c136923b2b190df607686a10a06156a1b2c40d08560fc420e836506fa0f4c2b785b10a06043420383fb230a03240928e0505e63b121bec19d083a15bc2d88503002610ac0868aa511de2acc55585a707f60f4c8c28723061a0324092935f1c0a52f49f28d870f323bf43a0841486cb0fc42b785b10a06004c61c840d09ea043460f896914960f7c1b28c2501664a3c36a86dd230a13749f280c9024a007483b80cf294a2f441be82011d390fc62b785b10a0630e42158433081a470c0f6810d02ae0f4c1fb844b08d2101c2358d3b1a9a116c1f8446b8e2e0fcc0868aeb0f2e35043cc879f22a21fcc44e87892a6245d41d380cf0a8e099c3a4868508de1a44235446f85ea11ae174821b18d511a62b785b10a0630e4215810d154a2acc55585a70e2e0f3c3cc81b908b704fc22cc88d2341112e60f896712d6292c6168c17184a169c3cb85ab0e2e12ec3cc879f0a72201471f88310d121a1c28a851704da27a4ab444479012203c71d8833253206d21fbc3f7151110c60a08b3887a70434276918507a50fde2e38c0087e34afc06a84fb08fa1e9c3d58e3b107a46b42c384e087c304fc92c43cfa2a210542a19174875b4d0c9aa82c8845308a409a426d897609b21bac3e902490d96612847d182d0cf63708c9a829b10bc9e6410d80120534247810c83e30fdcab5410d900654f42bc88eb03e22f8ca1393fb10a230e47c78643067a04341e884ed06b30e2c98b410d833a00843cb8aeb0f3e1e24934850318d2043469f433d900607c461c857917c60084a9e88eb0166169c5e78c1505ea1a443c28e3b09de0d945ff41f1867a200c0f883df2a7a23ac0ce80210c7e2bac6538ce683e30cf4401896512c62fc40f88695179d07c61fc88032a7a23ac01082f5187230540f88690867b200ca9e88eb00420f7c19e87a518550cf64528aeb19de1dec673430b8d32116cad242e78b4e008215bc3ad235d09f612e827c84db13dc711422187de552a0a6c009071205349058d6c83eb2a2c50f8a7d154e057c88e85a709e21faa026d2352416183c026414d91d649a427a920b0af2475c0a68c390a0600842d380b304da1bbc0b8822108520f7c00c946f0116538c36b86d304ba07d418583f51bd239146b582b700ca0b9a185cb151a0231240b782f5077109b647580210166169c934850318720c2c1ef826d07ea1c5c27787990fe60cf42358b06867b068c8ea8cd9028213a2136c5ab162a330c680826d1a1d0c2e6778b3f1a2e351c1ba815f110213ba0a6d1d711d649a427a920b0af206ac39184230efe37f409282f301620c2c3778171275a08841f08c39003203240a6946f01161b4c762825d0e8e37c2185c8eb0efe049405882f30846475c93484f5241630e4064814d1d8a0fe4583844b19b1053659f8d47029a0ee2177c0b31bcd07d659f8d1703ea31c2136c6e71f3d07c63c483df03e1067e0ee91c2815f0504038899d0ad601c44f989f11a9e0dfc23e817d1c061e343c787930b2606840cf8e3f1c76451c71181b5093e128406980af0bd211ba0fac1a313650136a7c804c83e32034992412fa7560f3a026d2350db214640d587230e6e0d64026409787e2258202dc7232b09002602d81f1012e) (ReplayFast.packedGroup 6 0x29605c88b4811f00243aa83df0012023c05280bb0aca1b3c97493930166482c5fd40bb8af6008c00480210b4e02cc61c920b0b6230545ff8c2b09ea140c2b484ef0e3a308c3cc879d0f3e12ec71f88531062135495e86710d0a10ac39b8bf10d961acc3139206814b023c1ef8009014a4ba405888b4814b008c90592291855023e00483df004604340468565028e1b3c89d92e92726213c059843d0f461394204918516222fec23d9215197d01b60b480ea804700243aa8c3900da008c0e080a5029a02ec036871d0ffe1b2c04781c103620024219956107020f7c086949f1ac6042c3f78a77119604ba085d49f11a204bc54240bb80da07040a6806d0e3a1ffc365856f0b62023c0e081b1001210ccab0819d07020f7c086949f1ac61b8405d83a9021e1fbc09e8cd719be26b42b48797231e1e7408586b2827b002408787ef011e07042198d6300da558438e81b10ffe1b2c1c083df021a2bac4d4812e821f023c0e084331ac601b400495610e3a06c4a4f87ff0d960e041ef810d021e22944de812f1a0d02ee38e93cd0ea207e400f81f703f61aac356825f29720b240c340a5801201b40119561033a0e041ef808f0ade029427285a703162a7c54585b5293e15a4556819f027e052409e93f70f321e748a883cf0fc6214c8ba87150a8e1ffc36583470e0e07fc31380bb04ca296a0cfc56f08b1062e00484e5014a008c0ce83df0f2e1e648a8879d10462bac0048381011e01b42b784330b6a527c2d892ef1a8613d40ec862125b615a417a80f90a8a31b4864849f0436189c2308263031614c2052c00900da008cab083df011e527c20f84e50fde33ac5758a7c804730e4011800907020f7c047806d021a10cc0529561149a2314460949f0e3a291c3ff8d630d9604ba011cc39293e00241c083df011e01b42b7819f0b6213d4011814d1806309c4b784e51832068c2d380b3097615a43cb928f0f321e743cf86d50dba38fc411883104ba09b461e956909aa033c5e984610ce214c491786b3027e0fbc313847f01f249020a6c71d0299008e036819f002600241c083df011e008c6138bfd17de257c60d8c130e3a358c0d186e5241e15a49af87ff0de21e5c365879d2a9a042e4298866804701b4078819f002600241c083df011e15bc28c810d086616c427a810b0e3a358c3ff86cb025e007c01185db29f904be37886e10e3a4d7c34f856f0b6213d41aa91e3241e0fb413a866f2a9a12e425f83ad0c4e50b4a5c945b059204fc0ff8257068e0ba43ef87e1019e38fc44584e10a761c1a085c00907020f7c047856f23b22fd460184e51832068c059879703b215a494787990f3a0bd417986cb0fd21fcc71f8853069e4af4305920681d710a4075408f80121d542b785b109ea1c8c8a7806d2ac202940048c39293e46143ff812509da1b2c36a812f0842139404785a702162a7c5268aad033a0e04a6c87990f3a1e7c71f87e310624af413691370d0a033c23094a50a62296c09f9440821713d417981cf033a16e4a6c89fb1a861e7c12e87892442042c3e28c6c839f0bcc00984f5001225bc60c8c27070211f40ec836b07de033c13e412fa30a0494052812f039e06749148aa70c1217620e7c0a52452293209ad2a3284104be8c284ed024a527c179812f033a16e40f8922919d504be8c2949f245200240528381024a02c417986cb09da1c8c2b7851909ca2fd460c8c2703b20fbc09a840929b204fc0cd945b0b42003c336812e826b15a42d3879d0f3e214c3c48831240e1c949c840a5833e01b600483810866494c0e792150ade16c427a949f13fa30e4004846f026a029425083df0b4e11ac2b684bd034602bc47a88f7153e2ab425d814124021ff470187990f3a1e7c47f85430a8e05640ae806d1c7e1f8c4298831082a4af438a87190cae4d7c4e986cb068e1c1c2f58629092e170c0489136897b00243aa8a8a88d702bc50f41358866494c0e7921513fa30e4237813483eb52344e14135826a02cc2148ee108763b0209ac009015e1392052d49f0ade14640d58723230a48142d08125003a029433684c10cc204d20e7c009070210cc9298c85086611ac92989fd039e00249628755143e05040fa44a1815e2a9a0e7c4330ade16d492989fd18720024237875509ca02cc760843b1dc2073c73180f91bca122694688be88df15bc9a180c5135e522a235c56f0b62527c2da92530a3206ac39191850b4201e4092801d0cda23ca234c4f9133d114e01e88e0889701240624447870252aa1d4c61b07510c462e28310886313e4aae424d805e0932203c5a5119d0fdea57800887e3075c5d043d580924922086c6fd02190f4e95986930d2e55540098e50874716a42a4436b89f241da0d4c56d03510b1e2b782cf058e0274a5c4365813652e213ec25d2a1209f219ed12f04d905367d8877b0ade146421093f9290e1a5c244800b002a516c9d994b4821f2f9c6608aeb197d02be3aa8008812f0d7c17640098012043404b808d0af616d405783d509da461468a40af812e002408680af004233b4046897103ce22944754097867a527c00983d31872043c8e180af021a10cc1b283a303ba56cc0a6836b034604341f887970f321e743f487f3238e209404b8b4087e335548ae8b3286d7043458b8d191a0634442b585ab06d50e8e219810d015e470c0878c39293e)) (q (ReplayFast.packedGroup 6 0x1a04a4f8bbd07721b2c36e86d5077611842329421027e05f43c6878f0f2638fc3f0914704da119c1a383430b52034c0689111060e49d21ddc94700e215b4a698827228e10f444891e90a8e219caa643b9a8365254230813f0cca534a0e8c51926a2525439b800f0cfa0742147c0091872195446486a483eb07d41478b231a522e8c1e883b9187234821dcc0b3028206d43cf87890f3a471c2b5807117ae4d2423d957b02b6033c66892050be10a3e0fa80f107a20a3c58e8abf016630e439183e90a6603241dd428f83ea0f441f48533077202d407880c90e4630e414783bba5d216cc2b7914f293e494c4e981ab0e6a00a2147cc3917360e1c038828f173e527c2d983b725010a3e5cd807107d214cc05a80f101921c8c2b684d902f216fc5a585b3035614642b7914f003a12241dd89d30e6a0a3a1dcc0f1173a186c0f8957b00e230e468d41f583ea00241dc8ac91776140c90f869700122ed461c88c917590ee60fa80090eaa13945658bbd2262527c5d788c9178107d600480f10b8e13ec1f4812505e612dc5648bb51c0a01c41bf88c901d20ee45df81f50f0d12de17984fb091600241c0875509ca2b2c25b86cd016a23243c383b903ea2f02366c2f30012139456580b501d1041e3c49205019e041a2e3c0091872171a364c8bb03a628d2363cbbb1272074a362c42b14e11af60d28b8c8b1b11f42b485ad02ca1b942c692768d4f28a43f78a268d4b1d545e046578cae56d234bc08d177d1a4e8de926c877f47641df469191321d1c925468d9992347c0af8371249919be0d18563272621ac365879d0e12208c3754665a23e05f2330c0252385196e1f58a930249195e38085a48b8f171c5d646558012171a329c755159505fe0af817e8053146409883bb0051193e05a85be82ff159c0a1817f0369192690b92588c8f273400489348c87302c0048b528c7700245a4462d94fe00245144629948200245104623980a00245a64621951a0024516461b870e34a2309c3871a5d18263048a128c17545488c4609870e2a522f8c387181917be0ce8bf68bdb0dcc5a345e397862e5c2008b54877f0efc9e48cd28bb72a5436788ea8b7316e452045d99816100467c43bf8c920efa2d2c15b033a16940a191ab0e4d0efe9808be887770eec1df45c78eaa2eba2dfc5a32b2d16e62008a7e8b6702341f845a9977a30f45d7459d952a348427e8d28851f37746f7828f1bbd166e24d87b704991306260859a8a5714ac97a459ba1fe392424b90f68b1f02ccabd4583850e3bc22c0c1fb05ae1bd22adc01524c10ad632582b487830f0417645519b4e372414c8d828a9302e452b4539a48614e22a2c37100ed14fe7398eef0a463be205ec0bd1c623b0c080909e8a7b483c8d1453b8bfa1efa29cc681019112b612b84ad00824f3a293c24b21bd0b2e16c86b2821f0b2c0874507823a4cd2280c5e329b513ce0bd8f7e89e3462425a44ef823a3ef2250c057094113b6302873c89d308f486f423384663884819423389d208cc3298ffc89d3384c1188e3c89bb295c62d807115c5130626090f90936391a260c493092a392a25fc4bd1fe60c7c79b44bd863a0cd47b142cd859a24821d5c56f0755043e0878ec2896f2b2c0388bae811300540068088817b12dc05e44b9946e1d5451544b7820a03fc77844a780824f82250c02b00f511fe5178b9d05ea2d82235cb9d17362e7c03e83f088bf4abc253921e88b3110c52a40bd9bce040c05e42cb88b2379c07a8df4837b0b2c0de445981f203fc7324219a2d6086221cc29b220910be709824f1ff91086169903a87ff125c1ff441f83f612dc335441782423ef2204c7b30fa603da043c05d010d096602f825907ed0ffe01885e9129a21c49e143f7807a047c9ec43f38c1a18cc42d87cc81ef03e417d4037812203dc01b40878232021a01bc493099617a401b43df8bfe4a7a1e7ca23156e01c45af43b3885e1a7c2a840c78502031a1d4c3a90b662e641fc8b7c87532e345d283ff16fd0e8e07386a10a0e15343ca436b976e118c5d7435386a62e342008ba486cb28ac06a8b9e86a70fec1f98b98869f12ec13e42e786760b9c5fd83f5180d0cb6552846315390b9e1fd840119e905a6038856b1046471c0b4427d8b5a20a43d38839255909960048a410166301a12ecaeb1a590826807831d219507c600480b101722a3a0ecc0250e59073e1d988ac836314fc0e2419f865a0ce41a941938a320d920c8caeb1a5d062e0d189c6830f01c40378c4e82d349c45eb407f882e01fa036c169032201b20a6c0b318a104f684682991ff904be1048124821f38c40798f18821b4e5c779410ba8f64c8495e40eb8b4a0b9a05dc50306ed02be5758020811f10a492d954108be064a011c4fb074500260118009021a0f7c04783f7011a15ecab088eb0b62008428188a515d6339c21587551ab1023e057808f07be008c00480bb0216043c07595610aca1b3c9b88a3e821f482c05d410b817615ec04783df0046482c07595610b62051c284918508720492075d56111d502ee05d800900460434046913b109e10f43678565011e0e04219939301d6239460140eb811a051c0a880eb242a3c9c0f08a1108f629ba075d251151502ee0048023021a02342b285a5028e1b3c1ef838126260c0c9b781ff02a24ba47b68f7b07d21cd409282a712a1) (q (ReplayFast.packedGroup 6 0x2a3c2d386e307a2284c304814102b207c429983e90c5a068c38b92010f321e7420a91c70a86262a0acc1410ad2169c0da957b251e1e743cf86cb10a620c43928706806b1b8c2d583d1006a482c4fa8628806b00245478c390c4214842b485a711aa23641e88a13028618242ed914b0306185c315862f02ba05644398677034207c405b92750069071e0d1816c837f13dc20a882b226d05b62318143080e44f40df4029804600a40b6417388fa221a0b6ca35176a490cab08ac9185e2eb42b58ba324a22d549298bbf0b46051423188af132500a60148023271e00948e1815123ba00948e181d70d9e16dc27a85b50ac216bc1f58125271e0f4451780c9140e28b403f8145070e185c8c582a7150e28c2014c023005212e4ab0925302da1d5419d827916ad05b65ce83f11696449c55f40298046494425c40238046198401441699aaa2ccc60f95a71a15034e2b68141070e5522014c023271e008c01480d303ae03c40a883eb004a03240928e05028e399a069d38f176a03c41f580250b6e03245bc81d7159205442d78e05028a2eb403884631bb21c0c73b402980464e3c01180f107a200a41f383eb004a16d42db8151019204940eb85af0ac213d405a85a30d9e01fc069913b02e6212c2c981a310620ac426940d39582118c96a918b158901fe1c381451ce100a601183d10042196c010802301e20f9c1f58025024a05442d786cf15862edc5d38387028a16ac37180710306057c0ad8b83169e104c8ca816d0b3e01fc5b0942b011608046fc402381e20f44011802901a634a45d1920b181a2bac05d8d2e81a700a401180091786034c5df920b16aa0fec2bd85b109ea2ed44a08c39293e2eb45dd847d25ae0354925949d107e1e0c0b287af25862e2495f8b67039e2e5a069c00924162d541fd857b0b6213d45da8b550af603c461c80bb175a2eec23e80d524965274275884502ca019c94e8271171100a601180f107a205a40148d2b174a482c6078aeb017634c2014c169004615ec1e886e324160a3c17081c9187200a4575819d0f2e18fc3cc879f22a21fcc44e878901a61464a4f8cf725de333438b83a7038e1d2413380cf0d0a0ba41ae82ea81a70fa4299857b0b6213d4a4f8d1d13a2333452e81cf18a500a61e885b1187202cc2d3851909ea03c4602949f181212ec947847d0e62064c06887f31c7e138489f80cf0d0a1d1c3a0802917ee068c4128415074e2fa46c3826706ba0ba2014c3d1293e302406880b30b6213d49478735187230141f4801d005103460598799105606d4a469568805314cc604847d097625544ab80b307a238fc270913f01a603443a086890d0e080c0cd80288407169c20a89790a2a145c6ba86750406170a0e4c02302d20a3c170857b0b6213d490583d1139a301c0ce8c39293e346c69285690d2211f406a8863103e1e646658c3d18a2073c1f68cf505ce1a0438b92bf03921eac3fa883d074e51441338587075a19220e7c21b0e460c3420e914f039e0d32170c57b0b6213d42da80f1173a204c1dd949f173e0d9434892d70b1a207c3c1883f16fe30f43d78b5d257e2e341f48533003a02d41708bd8851f008c2bd85b109ea16d4905816901e20f44147836b01660f84575819d0f2e1e74891913b017634b21f0d2e90c850dae01089f5180d0a3e0788b9d07e2204c1dd86cf057202ec4228691173d07d60ce863e82d3008c0048169243e470c0ee875509ca2d5c2848baf051e2e64a4f81f4851f002490f91c303ba2d5c2848baf09ca13d41f48b7b05e602d4a4f8bbd25ae0354ac5883e82d3002401180f118721d542728bc1175e0dac9058b5702d22e6405d81f5a59e2ef20b4c4fd0aca03c41f48b7b016a1b3c96a80bb1779008e14780231a6e07d467d87170b562c8c69480f107a22e8c2d380b303461e5c3cc879d0f460f842ce8d21132e01c42d9848908de05046af81690b2e1184262941b0e6a37ba1f0cba307c23ec42d943e18b4e144420a91311a5d008e14781f500462c9455f8b0d0e2e068c58e8c39163613f455f80b30b4e241c48483d10f2e1e643cf8e3f10620f842d9949f163e44dc400826d01a6034420a86870d121194a6443e1957e0f44974402380460a3c0fa80f107a20f84140844d0166119c2d9921f09ea30e4244846f096e068c3cb879f10621e2405985a7293e116c2c887170e3616242698d2308ca26cc134834288b71e5c3ce91c70f3202cc2d3845b00e2357c20a86132af5116e2d38d1d0282116c4c544b799e60e1c4d1446781664ba2226c56d174a24bc49683bb0dc60e1c340807109fa564c2d9949f173e0ee436586dd0daa55343138a4887c307d41f643bb98722e6a1c6c1a30829008e14781f507a22e7419d8cf503461b8c61c8d1b00e20e3490f949f09ea349423e83ed0d02186c0a08e0302fa16142c3878d0f26008c71f91472192165426f438d8b6603ac0a188730e02380a1a1c07129210a3e147800903ea0f445cb8ac9128625045e18bb507ea30e45d6856b00e213f41f6868106fe23245df856f293e2eec1dc86dd0daa1cc41a182f516ce5534313863d248211344138275087a0eb41f0817c868713f4038856b001225044a18307888a202c41192410c4e5532147c28f0012194a147c00903ea0f441c6856d118e0fb4140828f0ade172c61c865500e21d544a489451732) (ReplayFast.packedGroup 6 0x3620c1c00902ba19dc0da8b1b1a3a1e743cf84bb224620c42ab417f82a200245478b1d1a3601c4014802124d213d4396857907a2140c692817f07d233d48ae866f0dde332a0bfc009151e2c7468d8071019214cc0f8817f1bb21eb490e417f80122a3c58e80211a36332c038817e82d3002461d8a96820f223ca5086ba80df0974475406b81ca00243108b1b19923474059814106e206d4947957b0f3a1e7c365806f0fc620c41a3806b2ad103960048ccf164223ac68f837100e2163a06cc009164223aca378c5501660e0cabd40d780122fa40c18cc880ff002432188eb004207d4667407d8e5656d40a1884f04ca438200cc0230af20064a9e83890f2901362b185be805304fc91a83b68033008c93480290a06006451b8ba5177a0134565920b00fe2d5a026c02324d2140c00c8bbd18722ebc5d28a37005201c42b5837f11922f0436c83b88033008c9348503187213d401483d10b5600640268a2b140e1884518920b091e12ec23e862911d614442d184630ac601f451388d30dce0594316881d0ed60fa4408882f024a197c89b82a109a1013600c802324d2140c61c872d0052013455f881317362e7c24792d707e220e441d807d0c7247245bf82b9253a1b9c2018165033d013600c802324d2140c27a802907a2035c026920b091e03945a88bb907f6036409283e91726234c5c2885112b21eb431386cb14d22d8a06cc939002602d417980d92442041a06cc7850f1218e440680d881cb0f440ca812507d203945a984051729039623e84630ac603940b480f304da20e441d863910460ae48da849c832b02d40b48b5307f6024e06a924b0f06024a0b4c5a308c6158c2df949925aa01cc41586cb0d220b8a083c69516c5039627580d516920fd4072404d81ae49a4281872d07a207b4562804d157a0fb41fa87170d02041c55b807301ca35b456341078af22f8c3258abb0d661b9c342819481cb158c23185bf09d6534c07a8821104e18e440880d985724a7419c8444809b035c9348503158a13d42bc83d107d201340928ac71d120bcc2d184630ac616fc89b8073106a2adc4088be30cbe2aea06bd2690a0630e427a8ac11752482caa384bb169a2eac1fd80d50a22168c9258783012604941f48b8f0e2e069413e4093816a544200cc02324d2140c61c84f50e5a00a40bb81ed003228ac310809311d61b6491a804d13a604fc316857307ea1b843778a270a4a4bcc5574093946211f425d81450a0a560c21f87c8806b1a1444b401980461cb40bb81ed24d2140c61c84f500521bf400c875917362e7c455856b00e2217c01a83ed050235b423e84bb02ee0fc41db85052b0617943e4403587d20134092864f07e10066011872d02ee07b401483d101ae00d41f68d6d00e215ac00c83a911922e545c386e70a4a4bcc93640198d0201c42b592690a06004c27a85790dde05c43d680190dae1b4c464893d17722e545b2837f07ea0bd41834035804600a4396817703da035c61c8b8f006a35b45d5403586fe0fd461c85670b46051401a8b810dce024c95540358ace49a42818c390af21bbc0b887ad003200d4365817d1cba14a206bd2690a060f441f4804d0192049405a82f301ae15ac0388343051a1e0c71f80d911922ee206cc5bf04da06cc5c340d782ee054461c8bab028a39b203fc4f901aa30e403f407d90a2256431386cb00f901fe5d792d7107e1ebc3c594e525862e2c3d68b6880b713f427c8ba8806b05dc03783ce8053008c014926909ea15e45ce8a2f176e2b0caa3920b00422d3c61c8503174e2ec42b180d50d221e0c9618b6117c64aec5c186e1094500a60bb802324d213d4396857907a22e745178bb703da30e42818ba7176215ac038837f00520fb45c8868107ea1c5c01a817d027e051491a8020806b2e743c68793238e22748a3880b24821114313847f0d662f8c342893b170500a61bf8ba700e215ac1e883e900b62dcc01082f3028a0a340be8b83020e1e4a011c3d1005200d403f80230e8607ac34581d701d6144406b83e707d616dc63a812509ea02e40a380e508c64a74425884f10621e8c89b80d92a0103966a48d411a0616ac25d81a30e2e53542cb40d98346055c0728d1081af00a403f80230d1603ac0f5803507a20f9c9c785b5040a05a2011c07f0046035c33088ea81af00d40118aa500fe00a41e883e707d64e3c01285af1512049450e81c7153901fe01a80290012008c1e88a9500fe1034699407f801230bc6909561164634a40a1800924a2271c0ce8c0c806b00d49218029006a4e3c01291c302a2075c1f5812507ce008c06480d70172065c03f81a31421035e01a8029004a470c0eb938f07ce008c5538a83142e3234aac8a44806b00a401a956101ae103404640d7806a558401483d101b2035a0c1c19d138d0366617956100120f4492880d902ba271c33b819d034602e4a7f8bf682bb148400483b682b313dc23185212b063e1c342888f29421ac206cc0091636478431140d780122c749288657180d00d6014800900460f4454b88d911aa2a3c2d38c390c4200d447591c30ade527c54881592416091c314819d01ae14cc1f4862d0b721c5c3f78a7101b204fc0dc879922a210542a192da81b315bc8d040d7833a0a0405c94bd12f2032400e87990ce638fc95e826d0e821a2406c80d704050566004921f09ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5942a085c11626527c0b74241980609045fa41d383a6282451f82411479074e0698a0f0fde284204fc3eb08a2078c9c793f10036027c5cb8ac903a64bdc5c4409f87d64bdc00d93f107d611241f7845103c609d43658279264e30e49c7809f156a2d1c5a485ed169a4ca46458524813f30e49c7809f16fa2aec5c089852652117204fcc39271e1fbc5cc8abd171e027c0bc81d7293e2e4a13cc6a7144109d61f5931c84e33e3c281801302e509ae2cc86150715099651f9393144109761c5934e848f4d549a182ce84830f6449b42218c825492102c6ed0afa547a101c01908a107fea9c8b6283eb0f6400c856d03ea28f461c848917d611bc5f6807105dd07d60a083d9093253742d3840119c907665078ad1293e2c145758b0283a72d542f18bc314ca32620e8cc390d020eac16341cf803e00440629454839303542c641c79f260c7c7ca41c58542427a0dcc3371e3d06d6ac185950b7506ce31e954c83631214167410b89ee042a049c4f90125069611d84f081cb13dc07241a1865e12f20cfc25307fd066622f9170832f0474229419583ae190a0c9c255094d064600c9316831700648d241858032396a0c1c101123905ce00c8358802f147c00b416984820e620aec295055503468d394571d3d01f62b6838f030901be5ab8009181d01ae14088e928ae030a02dc61f0d71008e1fe89268033060c57b805b00320f44035920b004601bcab0877b00fa1e940c5407d80121e94606406f804600643bd801300b600243238194804701ac90580192ac215ec02d80090e3a1dec00983d102ba01f403791c31f62091c0c9802324521ffc0688aeb11ae18b48cc950481a3004c67b89d10fde4664a438ccc80473ec438e877b0012302413286290c4603440118e3f0d0a09b4a43874d17d21bc4914831317ee0c146f180f91d7d01f638e877b001234945478c0700fa03540ce921f1f6213d468d84e70b1a1bdc665415d80d6482cab0805b07a2051c89d884f0f4627d413281b480fb00241b5406b80b6002400c83d10322169c035807d24a6057434b8b210c8608848cf415d80b601f4035801907a248340048c0d1646236c2d283ef23fa446203ec06b0322016c00481830a66006438e842d00fa2c8c0cb860b0d2e15bc7d889fd0326348454a8159891247b203ec05b0012060c29980190e3a0e240b4406b8322016c00481830a66006438e877b07a21bf403e85b3243e15bc7d8925302e627f40c984f5085a1224035860b03a24f1c0ac8b0d1426555c57f41598ad2169c004815923da29c490086e5060a057c3cc8dcf23de2a420acc0090c5a02cc25b407d80b60f444fa801900b600240c1853303221bf40cb852102a205743bd83d118122b54367807d0a1e30e40ac8622832f14840a8815d0e3a0024216860b18721a0439b86cb25923dc4231868d1635064600c877b0026016c0048647032206560e98d288323016c0048b1d00321c740c8802110f6494a0c8c05b00120e1c00c871d03060f442d28c07085a332c426837519e9062e0048191152901be321800900dd05ce1e4925280b700649f8805a81b31714444405b80b6558400c925111c9016e0c18af700321c7402d818306ea04946428c39032a065c0c580d902d22eb406a8ba3172e566c96b41698d021cdc1e9801f002207dc0fd80c5059103663bd8013126a05a202dc18315ee00640b9805b1452321451087ef0856289a02dc3d1003205cc1f686fd0e3a1dec61c8199190a016c5a58b8d173e2e6c0d280d90dee139a02dc199190a30e43bd805b08560e040d084bb03421c746b186f10aaa15742a786810e6e1b2c00986fd23b61a7c1f786a30d6617dc5ea86510dbe09d40c983ad059249640ff8257027e0ba4067819e83432d445c987ef1709067e1a387df1c7e492c7118622833330e43bd871d17222ec45d38c85169e06943f784e70dee2e0a0cbc77b00261b220cac77b00261b1a0c5c77b0026246c0e98b5483070a0400c871d02e610641f6417f80824ed20b9d229003105a60e98bb48217118c2b1847d0215039623185a302e503661b28ba314562dfc5cd8b9f00b6163206bc5c91055008eac080d0803300640ec802280ff487c0eb40299096164c4cc4019804649a42878019001201fc0148c0f033a34ac011872d07a22a5c0f680b315d6551c6988d3522624b8c69140298032002403f8d2b004649a427a83d124160e245928a97005205a43ce8823238e30e4691807104d6217469a407f804649a428780d900461cb40f695470046006406c8c3901ca0f4403f862911d618840ce89ca80ff008c00c80d91872039439681ed24d213d400483d100fe1bbc428895902d605fc31386cb01ae190c68f8cf90bb2067438b87970f321e748a887f3104607140cc90c9060601cc9f18c5481af02cc0048147036a09ac3cc8c0519e645440ce840103624e4a03fc07f028e02cc00481b504d6035c3cc9307180905fe00483e90a660324391872d03da1bbc4ac816b0e6a0ebc207847081cb1cb40f6800907a2301c68d9547033a008443594070f321b2c8a8895925be332a06cc0230032482c61c8d6d0712482c0bf920b071203ac93484f507a2140c06c815d01ca060c316818b0c41060e0ae8511001202cc1358183036a34746798715071a1e62072c00907a21c8c1f4818303e214ca06cc0e50f5a) (ReplayFast.packedGroup 6 0x1a841c5852e854b0a9485a439b874e0ea41cd8e1087530a6c14f8e12874f38e470d82971c990a961528fe6874b313c27e8c5087370a947184399852e40621c7c2971c290e3614b90168717039c07682d70032112405d43899e0e0a7c764436b84ce0c341b5438380ae21d4a6d437f8c7a54821b6c00906da2e221bac54f2a250dce004838106fe2b22094c2db0251052e4758a8d08c62a3a032c6bf00c901460a5805086e3002456540e58d0a039212fc33905a20034186825e836b12ec3e4867103690dbe0d5842307950dae2fd86b485cb189411f42818bd2125c0b4424785020b920e9c28103a5034614080d0824b091c09242e385c604920d8c1b10249006e00d812481f70a0407d436985024f721b3c28125050b2614082c882630a04098417382e60492163c2c702490ac6158812486cb14d4092435d85021da21acc28127410d56140839a84ff0a0413f434d850227921a3c28113ed0d0e14089e283970a040e5401d85020072187c281061d033614080cc86730a04a2b432f850212ba03cc28100f10c9614092e686430a042054319850219aa189c281091906460c88124861b0a04a22430785025192060c0c102490c1614093da86070a049ef42f5850248e2177c28109210b9e9868124856f0a0440c42b385024592145c28122f90906120812484cf0a048b9424b85660492107c281041d032e14080ca817f02fc09241d180320742124c5ab0dce057c8de8bd6847b006488a86dd283508c600c86d90d3244544e941df8862063c57580d50f060a7c61f414f829e077c14282831b4d077e6e4828b1b41068614f8f0a8047068400d812500460a8c14e80c3271e490c61c82e703be38420d0c01b024a030c03480ab234e4f5c00d812500460a8c061829d1f824e3c9218c390116384411e8fde8047006c0928069018602ac15b8023034242347f08249049608c4718939f27a640ba0d0c06925ed008e03492f72486068401141df879e02e426e40238036049403480c30156469c06880a31d3e1544133938f03be4e74066810f0e2a294451c802314a50ade00d8125053201a4061938f24860bbc15b842e85df006c092924305de02c42a442efa71e006c0928299018601a451180ff056e384a173d243271e0ade61c808a839b073475f82851d5d073614e82912079070e0e181b383660a741428dde8387073414e8291038507361b782851d6205ec73541c3a07e05ec7a341b79d960a4482441b39bc20a4471341a180d2224a061c06900363ea2041c2070106429429f82871e9a148c8344083834206cc47c406987ce00940e6924305ce009400d812507ce113c03481b7038604fc0418f9513f20a6c39a8fb88107006c09283e7004a113c0db80690106030a0dbc2b7278e06da061c0251b36006c09281c31f260c847cc87350e624de4061408385360cd419b831d154646bc7da87351f6d01a67d38f9101060c7403441cd803604942c59385039a201a173c0252b510866137821884d74404805829b213d004e009826a85c7004ca3e42e180261602167c0130a790b26009841e80db004c0364229802608a20b9c01302e50ac60098318855f004c1d84175802605d2155c01323890a9e0098790852b004c1aa42938026237a147c0132a990a3600994348183004c060427980264f3213ac01310d906b600981ac84e3004c1c542658026394212ec01323c509060098682847f004c2f040278026009a112c60109d90836106900d08724282106c20d052e0a9485c420da03e0a7c7f4420b850a383a0e3d0b921420aa476541b7836e071c19a8e94838f3eec1a08f948387082c0e181c684173c94793831d1e3d06de0db8f2c81a7040c6f940c980321ce2008c01113b600244a3406b8032007c069820b29f2558403580c8841707dc0fe815782ae12fa069c01903ee07ec15783a480d7004c2ef85d50b9a5584069401f83f607dca2a896c8023004401283e7003604940fb801f274201aa008c01b024a07ec0fb8011003e490c8d392f1052507d606a85712895076600981fb25f9074e2c5820b008e06f20e8c0130e7a14ec2bc926e8027004c28181d082b305643d341d18d420c920e7c009176106e667d8009172d05be4bb8009123d05ae1f183d707ba2e320a4cbcb00122d0a09bc0190df217442e7816f02d615d428c81b9026e08941b48367245618542af823f090e05241de8aee829317542e985750a32469c14983df1e4214c4397814923a506e634085750a3205ac37c86150abe1874359416f82d605ba0dbc1b91e4d06ce1428e6b0a463ada0d0c29d05223d1c291904482df15d40a594a28037490c00d41598c7238ec0db84c7080d006e00d83eb0d021cf436b81cf0af209c49344157a7620684198831b1e65034e0e7825c813f423438290a080374e3c13a86cb07d6114422481e307de027c069801b036605640ab816e8367006c9f880d3013e0fac22483ef08a2078c9c78b4115b22c5c52792f7161105be0eb820d057e159c9d2826481a7027c1f5844907de11440f18275003651fc00280d282b3064438f81cf0d02183c36e81d1036605ca069cc39271e1b2c9e381d301a605bc2b68387048205649c9915d03ea075a0accbfb17ce2fe44ba81d708de05620b7cad115a60dccad540d3a71e0674069816f07b21fbc9b281d903ad05be57e8b191622)) (q (ReplayFast.packedGroup 6 0x29e061938f1ada0544475801900360f8c0a3916f1eda3cdc1618201063a282c529818d1471021633486b2805b00b446c8009117900b645e802d119a021400388f0810b02149c788b7260a45bca9386cb118656d4475408587c6006a016c8bd005a23dc2d586e7271e22dc04285610ad616c428488dc810b057c2898457103a10f423d402d805a4e3c45b402d917a0214478856d005902164588274805b106c46185ad0a26115c0d4878d08f500960eb8cf88047075c5908009158d00560538550801f00b401292430046005429c801b058a0c9c3008267001e0214086813d1d1205140eb82ad000a0c540ed828720a20c7c82e4085853a0a4404283311e8d04f60f4802c821b3d341438f58817b0d84143829d20d1021614e8291207d008e016801b010a008c3548025018611240bf830c804700b401292f7004501fe020830c8047006c29c801500fe0214011801b017a0ccc10340bd85160c6c0e640a986c20a1475b407f8a72005400d802d015208b404284331dee07ac003807f0d5e142407591711dde17a433c886f10b21d6203fc00700361ae499e807f0c960c140cc80bd065a3bba075ceb905963bca054c0c3010b14e40168015004a0b1200ac02d002a009423c4015800e00b40f5801b002a38142bc86630109005633180150af202160fd81d11f1e099200ac007005a07a40f580190cc607ec00d80eb23821ce405483390e3e18040618015001a08fc61c808506fd03ae9f8802d03d207ac338872f18720e2c33680eb021a2b2451a8b55176a2eec5d680d509f21a440388356821b006c0868a4b154a2aac54e819d07c625e2086c6cb003604346128c1f182e0ec425d85a709ae13540eb8835034e1e8c0cd83e4821b06740868b331a76353403884fb03e904360ce86cb0032006c0c78b391a82056c15f856b00e2075c1f1818481d7356c5e18ab31aaa063c61640a98032470439c871f003226fa053cd7b052e35da050c0a1027a0a8c14e8fde81433b0476f82971d3901a684f82a31fcd00b6016866304fe029c054801b08a201a41f380a104be18f42679262813f41ac2c1909e805b006c921802c81070e5c14b820b1c21001e0038202809718bc71b400783d6006c89c81e303d21bf400c8449058e19c44498411000e0b1404f83050d5e066490f807f00961b2c177923f010604340758183036e070ca0a41b794222c44a078c39161d060e28882c507b6068c0dd80bd1d6636147778ef11daa4ff43cc8a1709860e7a086d13900460b14182810d144e2aec0e180bc821b0dec1bc8a0715862adca07864d1581020e89c82c5060a3a249c681c327fa02f40868a2706f64232025c0192272027c357921f058a0664354860101064e649cd804b041e095c17480ef24ce14aa011ceb11d820a1476f40078032112416381eb003644e40f4838b0cda0ee416c81830d5e008c30085fd000d008e00c8449058e0ee40f481eb00360e2c33682d9030614242ad82d10d5e098c00688932272083c011939f000e1c143978d7f0199060e053800d03061cbc1b58322830724cc2d8410d850e4174834906b1c56093c0c1409f813e0c8414e8291036e1c1481f409f813e0434143939520d90c861908ec1050a3ac2190c3c90e0a0b2e1428eca858f006422481eb003644e40de82cb03d6006c89c8019037a12c422485fb06420b1c00682668643006400f832087931c1475c43b98cc60b1a1d7c50302ea0dda1d5c28f0c7a0eaa1b6c69d059d05660ce8159263d0c862e78320869f1ce41e4873c8643175c1de41c989f6072213fc27f00350a060188280858f0c8400d41fd83fa1b0c11f424989f20d3a118c23b07e507b600c82c681af13e423183b901fe03e406b913682eb140c0768aec8127066c91b402198721d541e880f1001210cc00c80210a3215bc90f91c30a06024c0ba894117760ab411e83bd046204dc37c8ac903da12241b9807102e218548a1861d07d20f44038823d00320ab4004921f128213d41b6817d027e508423089c304910db60048941238e092640583cb07d508c623e8009176a16ac5c483f90dce08c4905898116a908c6004836d171203c456484890ad601c40af8d670d2505d61188020812708c45d640218eaa002400c8021175a24c42bc83d280431d541e880f1001210cc00c8093176a0084934872d0af214442b18503176211f40ba8ac303da0544038814504922e0c5f1808b1bfe10a421a8e0082eb00640048755176a10cc32381d10dae1b4c1de85cf02e9024e3aa83d101e2002421983e1177e0fb456483af24162d5405d8bbb080a024c45a81b887db23241e843eb94c60a3a1f4c4350e8e393a1f0c06b0af200641e940f3909620c44228e3f08c6168ca4c80f304d90f460048019079e15e41e888bb07a7074436986d71f1e0ef21e8cf1b079f0f3c1e8800924a21d545aa43d180121d5451a43cf8eaa002451a83cf18722eb21e7c0092ac2143c90f8697038210cc00c83cf07462eea1e7c009176a118c24584f7020e4bac22090ac87970bcc1ee844487931c7c15343bd854e0eee138873a877313ac07a804c8763305c27b8c24875f002421983fb07ea2d54ac481b8875b34740048ba8872f0e5c708438f871e38ca1d4cd2100122eb2193c1bd060e469a191c019064e0c8c0a8813b26a1016e30c805a874f140c297438b8a06) (q (ReplayFast.packedGroup 6 0x12c401b91050c961914326850f253e440487d85f30076018472684950102044c78e894d0ee6205c23685210197006486f9025229a0822040c0191f79018600c800100c100de00c8001096213bc00c8627006e3c7400084b1062e02748518e4d04c2020416a9107033e43ec05fc0490195020600c80371e3a0154000900f045a03c40e680698a1e440201bc0190002019425840018032000403491048003006401b8e4d000206f477a90a3045a03c4326825722e240ec87d850f2202049c24a82db0942441c4ad877080d3006401b8001037a189c13182d30a1e049a01bc019000206f477a90a301e2020412a825b22e240ec88290fb006e0e7478e82db02321ad201bc01900123ef408b81231e3a00dc88040399e3a045c7de40018032428c01c80690001029e00c84ee8073143c01c86ba80d3110c86f40398032428c86f84430032193426490fb21be095c81d83051c9a428c11680f10a02441c3569101061e12549219561068e2c6ca6784f28003006401c90a3045a03c418087d50eea0004326825b04ae1324726903b21be43ec02b80310a8a0852000c019214603c411683010faa1dd40d78039017e04bc023910500d23934053863700020e1c86f40a78032122c24b847521f501a600c85071f7900e600c90a3045a03c480783170962027405391050bd601a4109803b005e00e487d8e4d1efe047c040850722ae11ca034c019014e441418b84b1013a428c07d80cb00d2393413080491e3a0b5487d819f220d029e00c83170962027480790a3045a03c4322864d253e43ec2f9803b04260adc05340cd85fe1df44a640a780323dfc006956129160eda034c01909620c5c08a81e480cb044c7de406189de12c2028c2370696085a022c019287e1c74064800b001204dc89c953a802f16c409085b4801f00649c5801900d20a5c14e8ea28017006433382ef008a0b142fe800f002a1cbc066827b002e002c01f8c3907164d1c1af85a1035601841bb80ef0d560bb41f080a700a247c42bd86df03120192053d25302a101862879529243e054200bc01905de011416286630bfa005400f872f019a0a4c00780170d3609ec61c838b268e0d7c2d083c3027206b40d58227090e0bb4070806100ba0ddc3e383a1070a189410e88610f2a1bb40a480c3189e314c05380910392315a00bc23f037e1afc0a9815118720e2c2bd8016808b01ac33d85fd008a08fc36082ef069a006428e814f03f6198c11f4045808a1a6c35c921f06210116397804505de17f435586af069a00642ea85cf0aaa147c0a7819b013a089a0f1c0190e79004e01e80990025075e5ce8ba32a0e0fc20e6c02f0b35070e04e80ca810b02140de400d8386075c0e6801b04ce003400c8147077211220a3c019028d075e0e6801b03860c9400c800f0379074600c83ba839b006411281c3801e006c921913901bf006425840dd8a1611d2001c0dd0006037a0dfc6d50dba08fa0ddc29d1bdd06de14f82a91bc103ae075835106c506a619f8341201d04a609486b48337154c28e82e4831f063c0d185ee831f1af45a5418d86e62e8c1c38abe830b2efc0048d3283070f4451b414d829a29520bfcd2900122ed205ec4f9017905c600c8343037900a605985a70b7a4a74231802882db15ac03885dd01d1058e5e18021174505860fb81fb062d056ea4d85a082af09ac152829f052e4072034c0691d9104d6896874f0cba0972002c091000a28ac3d28a95241604d2002c56f000a2a5c0ab915f0039055e0ab921514e1055e0bb8157084e235c13c41578692007400c8a2b14fe45240c5413591d600740c586cb2b421b1205ec5a7016611a4218813f105604d2054c0bd015104de0f881368297011c17a41478e7605163918318827b346c27c8d1c826f28ac05a8b9c821b4eac016410b801202de3d280b68187002405bc02116d102b61d28a54814f2dfc538920b0176332c5f481df199902460028a96805b055c9d84015802a154414e82a31b4100ae00c943e803b007400293f1143d00765098009140d004e02e8026800b0f440028a8f11aa235c00986fd003200b49348c3903a226343ac84f50a062a3436588eb029622a44558a910ac60ae496a85110f0221144258e3f228e09b495e94d300aa02443a2802b0eba036c0b091ee8027006400283cf1872004c50988d7152a2a3c9058a2b0c520ddc05d819d09ea2a4400e823d055a0ef409b8a71088e059496f8f130f4e29fc71d8a1b116900760028a8f09762a3423e819d0b4e15a437188d50b5600b4475814b0a22042c3a08855105220140df816102c6208441580b9015a02dc3b3849d10fa1342009c177000a006401088d7145630e454785a7003a064445a8a630e3e18b41ec8141044645745208a7102e2029c11e856f00260a3a053c14b28ce05447be401d945600741f1867f145607c461c8621227205dc00c81411ce605448998307251a487c77783a11bce125c9cf401d945607c489c8a8f0b4e30e4310817700321cec38a87230c5a0f6c0d18d8102da23ac90f949f0ade0074548860907420f140df84972af5001600780190e7a01ac9c7801b000a0b0c39d8a290e420f5c05386d70af20abc1558711040a088430c808b018608cc51140a7800e28d2002d38f000e029c50e800514f60b0c8ae8a88814f006439e806b0dae029c2bc82210775) (ReplayFast.packedGroup 6 0x4282030c019213d017e00c903880bb006477840598032379a02bc0191c91015600c90dc80a700647614051803238c201fc01920d500ee00c8e2a80730a741508000806f06dc71c4031803200c40e28ef080630aa41c4402fa16a0a747834027803206ac21183cc803b275c004894080371a8c1674007801a006c3bd8c390056188400e8009000a001c3558376803b00643388a2f117628c414a82cf01ca23aa00dc0910012060a003c01b000e024446b82cf0055006e00680910f4a2a52001c0190465000600c801b0006441c000800d003a1a7c048401b8032428c00191070002006c72680f901fe3c7477a80190132031402382db062d006e00c8027007a006c8518003220e00043568509220a44e49ad853703623c7412a903b21be110c0d240278032428c00191071dea06f407a82db1e39006e00c90a32202040c77a80fd1e3a04149ad8e4c8007000c0994013886e0142001c01900263934851801b01fe3bd407c8f1d0132000c02380010189006e00c800d2146006c00090df08b200640098e4d2146006c0018685003a1acc12b85012075007600c90df0886428a009c00d0032000c851801b0002007483781bd004e0264009903b0c2200bc12d910521be112c87d85e9006208643e88869057a0e0431840318032000c00e81bd004e000402082f4805f0064009903b004e0174851801d20de19640de80030082000404383f7091612a488290fb0bd2052c11840138032000c0fb801d037a009c009805d0082428c00d80011bae09540c993cf0afe059c25290df0456157c16e835b21ea0f1c1c984371889009e00c801d20de000c020801b00023c7404a8027207609549e784ad091612a488290fb0bd24f0c434916b03964f12013c0191e3a428c83786590036000c30893bd0ebe1f04182885b220a437c17c81712211007600c801d005e009c81d402f8032000c1258ef50082428c00d800104aa4f3c256848b0952441487d85e92786216c3ec851b05a63c72013c019000600741258ef52146006c30880271e3a03d402c402780320074013826f0fa2428c86f801b05ae37dc87a40278032428c30890df003640449df90f505ae3c7200ec003060a320200dc0192146000c00d8e4d21be094410891048037006403490a2800700648078003003600740138e4d00ba12c400c822d07ee149c882402780320914851401d8032006c001900f21460c5c25880272076184416b90f5003a393419788b921f607bc3d8826f2022437a00ec019004e40ec040801b003a006403c84b0804f006400182d3062d007600c84b12146006c80794db0ec200c200dc0190006006c72690df003201748078209066a01ac7bf803f0276076400982cc8037006485186850d6a0064001831708420064258900f048a4404082802f0706122c24a90fb0bf2012490f8476800700648078f1d01be428c18b80271c9a00bc122801d2202136c00180f70faa1f443da8857068a4eda001c01921463c7404e803b0032440426d80f900aa006c03b903b0ee21ddc3c088570fae000c26682ff07f60b4487a401d80323c7485180271c9a03e48078245005e015406f8317013a000400e817700ee1dcc3d9803121be0cd401c401d80323c7485180271c9a03e480780df062e0274000801d006e00ee86f8019000205ec01cc3671efd00de00c90a3048a1024018c019049a07bc88283d521f5009e00c90a301be403c099802700a6017c81d822f27761ef43d9803103de43ec7de84a90c06065c88481a91efd00c600c803d062e027400080c6804f006409980df007a0c5c04e8f1d2146058434280270d6600641fb8259045a40ec86f830f08861dba00dc23900ae1eea000c0192146006401b8e4d007643ec28780610062115400d81f9000203c401c8f1d024e015403186b705be0b5487a906f062e10ec0f9809506060bf406087d5025a1d8a031c0191c9a015487d9101092a00c488284b30d6a094c4a682df05aa1a7c3b890f520de31843c08095019a0fec06d40398032143c01b801b00ca00e2030c50f0032006c0318053006e393401d90fb006203c488084952146049c1aa806100d3093c86f406180f61ddc3eb82fa807700ec35d8019082e018201dc50f00c201242fc803a80c300dc00d850f007100ee90f8276807300640de82d3024d00de00c803702463ef201bc019006e1ad40538211096100de00c801b05aa13bc0de401b803240ec01b8e4d09de006481d80371c9a006c87d84ab220a428c11d860d000203c425882b300b200e200dc0192076006c00c9105006e3934851803b1e3a044408b8119025206f201dc019047617a430684b50f82216c319849300d1006e00c903b006e3934078801b201e428c18b84b1045e03ec38981ee80370064287903b006e393400090a3003613bc77a401b80320c1400d91010996006486f82370886314201bc01909d20064000803b006e122c03090fb0196441424d80688197143c90f888e80c3006424a806880770064018802f21f61d9480740378032015c00080f100f61de442d8037220a0a0411a816921f6403c2f3804f2886442201bc01901e2015c03d87770fae1de442180010a1e440427f8037033217ec87d84cb1dea0da417d90a2806f0064006850f243e000480790df066e44242fb80cb021630e46274001803208b48518001201e)))) (q (q (ReplayFast.packedGroup 6 0x60e006818e82ff00340c6417b801a11aa09bc00d026d05ae006816a80df00340374175801a0efa0b9c00d06a505c600683b682df003419d4169801a494a0b1c00d0729056e006879482b300346694151801a34aa0a7c00d1a4905360068b9e82830034696413d801a34c209ac00d1a69046e0068b1c820f003459240fb801a2e3207bc00d197503b60068cf481d3003458640d7801a26da069c00d16fd030e0068b9c8177003455f40b9801a2e9205bc00d169502b60068bf68123003467e408b85b60462041c16901060204141803a80ef003428185b10a9a05d4a6b8376805313f4014406790c20984022402783660164028803b01a6025200ec00d1726002467b4005801a001400e80fa800b00340b1800d004e019c0788077012212ec61c8015000a06e400e80090b4e02cc69b808b24162c8c4cb80c3030a298c11e812f03da0eac0b94091801a2eec0048d2e80ef00341d74067801a30e400a8027000e49442879561243e041c1d1818500ce356c1e88d2e80cf003423184f701ee06d4856844100ee2e8a013c00d02fd00160068005015a2e8c69485a7004e3034211898903aa05d45918a951a5e02cc61c801501ae15ac038818522b215bc230853123661c8c45a800b0181009e00680ad174607040338a95004e0dda033c00d015a2e8c0e08d290a1e558490f8b23074634cc6978143014a0392013c00d1a52169c28185091a5e005405e80271a65001600680b7001248a469b80b9000a34a4033809103aa143c6068fad216e079c591800d0b5600243a38741243e05646994067801a02dc0048d29017248a469b80f10166019c1d38d2f0176303421182eb04e644e476787471d89019e00680b7001234a40598005017248a469b80cf00ce30340ce80bb22a634bc3a38503216d019e00680cf016e00246948005245234dc211898901da2c8c6978067097638fc71184e3002a1d1c28490a680cf02cc3c1882b01d230fc9c89569002a033c03384610aee14243e19202817710c41844005801a13d405b80091a52001461c80150b3a13dca9483a31a5d001600684f5017202dc00481d5000a167427c84811a5d02e600680b7001234a445a92290172303408d86a11a5e077c048850f0175046e00680b7001234a400680090d4234bc27b80e59872005205cc00d016e002469481d5000a02e427c80e48173003445a81d5227202dc0048d2901723b24355810b8e460302072c6a11a5d02ee1f18060816f00345d180ad801248a40108bc2814b13dc0da407782862c8a013c0b30862118c4159498803701cc0224015801a00543118c85004d005600681c100ee0054004801b2ac22e3c9298ac10f722eaa00dc0270ef60704015869f0035009e013801500122eba03bc027002a00249148bae804f008400ac3e1001a02dc69180a5241649440ba807719e6108c0d588b5029e1c8c89c80c9004e09ec336815b034e48fc00a40a5801a2e6c05b8d1b0b4e348c311819d015a15ecab085b1151a02ec27a80a50a82077c25d854303221c5413e40b7801a27243d280b70856062c01583a919e633242fe82290fde188a03bc00d0e2e16ac5cd81a3163602b46028d1b24a205d42d38a8d014a04f425d920122ba0f644ca879919921d1c402842900ed030e38b85ab03460f6c08d91390f32039440240ad801a0ea45cd8b1b0382478405640b7884a00ac0c585fd026902b69298d1e814b00341d6408b801a34a46068a95187202ec1d484051a5d011600680b7001202b462980451872313c0528177011629540c3816f18a205340268c550616315c237868f1bc900a60a18028815b003405b8009014a30e4056804502ee022c52a81870a0614b2056c00d0159011600680b70012029452a804515c215ec6288c39189e16c490585031796314c0ef8405116a3112052c00d016e0024052956115c1029600680b700123144022817724a22f2c0ce8c390a1e49a43ca8c4f18ae487c2b08c550286118c6468865014a3112022c00d016e002461c8c4f18a231643bd8c5309ee1e9462b80452ac2143c570868f243e05040a88f72808b003405b800918b21c740b7810b0322011462a40b7801a2d7406180b716cd030e0068b5d018600345b08c3916be05bc0c5802b02160b3c1b686cb03fe2d92020c06100a21254063403d807a010406f408581be091c03d403185620214155402f806200bc00041358e5204d200cc0190981021600c808481d70064075416980320e5a041c0190105005600c801481430064050409f8032027a054c0190151056e00c815a821b0064086416780320e820b0c0190735057600c834e82af00640ab415380320b9a0a7c01906dd052e00c820c829300640e9413b8032071a00fc019003d034600c80d0824b0064092413980320b8a087c019021d04ce00c8364825f0064156412d80320572094c0190655047e00c81da823300640de411580320ca2088c0191c3d042e00c829481fb006464a40fb80320a32016c019005903e600c946681ef006497540f580324e7a077c0190589039600c8d8081c3006477940db80323bba066c01921e1032e00c9068818f006484e40c5803240da060c0190e75029e00c90fc8133006488140958032393a043c0192011020600c8e1280f7006418b4079803243ca03bc0191ba901a600c8e4480cb006487f40638032) (ReplayFast.packedGroup 6 0x6a014c0250026014490f801900e215ac01c80fb0b4e01dc00e80b322b21184a10813f005e007c71f92bd0d0e00d4038856b22b2119427c84bb2482012c4108827105a10f400084d502aa09a2012c03900a200bc00f8013004a008407d802901c9014603b801d007200bc00f801307a2001c07d8051004a050c05281850b610146003921e806f08f400540138026007c017c71d001d004e00980192a0600da009c03700ee007423e8039241600dc009801b0e7e005401781751301004e01b802100ee004c01c801d00a20094288808f006e03ec2d38015005e060c1244051806e03ec00b8015017a02b40ee806c804b2e540048024800f143c003404d83c2001a025c4fb02d901260008152808f00ec0f14043800222d201dc00114c500e60768009172100de0748009157900be31d80ac805b05440048bb6804f0dc4083402382b200245c5401f812200245cc401781ae00244944015aac2001a009c715001f00040c8400b82720006000800b007a03040f187210e460c4c042400b800201fc00f800b01ea0f84023400b8d5e007c00083050016003c61c8057002900060008036801b18f41474001802e19ec33f80010016001c03583e307ba30e403b83e1002a00344e981bf243e1abc033821f0025003600a800b0019007e0059138802f00041ee83e3001630e403b83e102620054006c007029a030c006813707e203cc0264013808a001417880730095002e01780130bea005c00f867b0d5e008c326863d002a08fc0ae812f0d86002c964802d0002047c14e802706360cc4737402d860a00b2011c013005e1aa4357801723ba07840f38c3902b649a403b95450a9618640118117060a0224077809701a1008e0178c3923ba079c00981e102d25284357926905ee00540228017024e008c051814501f9008e00080a9036601d401184630235009e7728ee3092a379200bc02f058200bc00991dd0242044c03b86a9185e0f7c00a811d004e186431e8045002e152c01c872301364d1c1e08115010604b4094849504723f9201cc2bb0075009e03b8359185e477408e8001005e004c313815d054e04bc36583dd07c605ea009c02f23ba00e4090811d004e0f7c02485ff076a010c24183590025009e8ee8039023a048401782c109660054000802700be014424a8e37052e3862028c399215d009e25980150002014402a849b071a009a02ac38f0001014624984970a5900e601c80f50a1e49a4023c0050e0a028201ccc2f002a011c000850f00a245c401c80ea808f01fc017403980aa124c054402f985e011c06f91dd002a45c401c802f00b60c1401bc001021605aa017c493092e00bc09180370001011e02c91dd023a000403d804702d601ec1898e8c80bf406c14b90b280bb058c004932680b302740a340558002016402a82911c5901660328f05052241e202bc00709f613f403b81cf029d00e602b80590072031a02dc13b007206840704037806e06dc0dd405980ae00e415490b080af3b1c781829f01b501567808ded1e0a12cc0c340358ade01c427c84bb0c4e1c14020883b105e4af401a84d480a7079c003404f86fa0902020d1c713864a640be403f88fa0cf201dc05b2681009e85684972165006e07b800916f900662848014802709c41ae40018026000400c93e9243e004c00080190a120f7a00cc00100260b0400980270a1e000400c921f061e54a4a678c39002a006c2d8803f24d200ea01fc63d0c32062201dc5f50cc60aec04e95450592032408681fd043610741ba401b8082020c08a801b092a0a0c0434027a272004a000c0132272143c35b8013004e01ec00082d5000600ec98780448077027405f40278002143c00980270a1a0aca013c019261e0c0a000c50f0002004c00a8027008e45c402082890386006c01d4027802a004c0b08157004e126c264814a804f0584000818d0081006e0658495007d004e009850f0035004e02f8015004e004c0008057005e010424a82a101b5009e00980df0036013c30380dd004e004c06f82b30036049c326808a804f004c8b880de8027004c077802722e2009c00a801300aa03ac02e8063092e014a013c0270a16006a02ac6af004d014e02c82870075009e02986a90026027c02a805f002a0104030822d004e1254031c0db050e032a030c013029203ba02fcc2f003501560098e9301dd014e00980ef1d260062009c0130036143c028c12705b61ae2009c01b0bea004c02880590532020435786a9056a049c1708095019e0b5c0738069243e30e421d8747026a05bc00a401381ca006c00986af024d004e009801b0d5e04ac071848b03ce05a407c401380361abc16b82db05a603c40208013092a031405380cd047210ec280401380be026403c801300a9006e003810f0036046405181468037001c0878053003603bc169816700cd006e003801b00c2014c35780eb0a1200548b8805d092e03fc06d401b800e014c030810f05a61abc284826300350186028805905e602c405a80c280bb01440c5806280af0144150805880a7015c02e80610202014a02ec10501fe017202bc05100ae040c02c418d82ae0a6c24a80868317125c06341898006011200cc4b3003200520c3c497002906162bb801482372b0c004811a82df05bc275813d977a002409e401b800e006c00a408b81161ad2006c00d03ad)) (q (ReplayFast.packedGroup 4 0xc4118029187a001a00ec3e1000a03940008021007600ac01684fd00ee04f400880470d96003c38f8111019e0354037920b246e009c011805d02be00cc00d8029000f00240224003907218e415c86cb008d000600080070b6d000600f804b009a014c000804900d6001c00e800307a2009c03787b9006e00a2001c6fd00060054005803d0ada56540b4817080970f8400240498d3600ec00386b6807b0e4401e4013a452004a01ec03d0015010e01284f90069000e001817e807b000c0b940398006204a01ac003029900be00180d28053000c5e040258006030a00bc00307e1005600180ba801b000c05c400b800602da004c6dd001a002a001c015001215bc000806b0076011c2d8823d025e002c14781250c7a186402294430266005c0014009801200561ec801e801301ac004804707c200ec06c81d10c0a0122004c0ab001200541f092e90009007e0218012802b0f84046400980ee005400f920b0011007ea8180190ac6010c0238243002500260048195015e050200ec04f0ab1006e03a856b0c5e534403e40178d5e059c003803d013a4f02009c025002e004c1858004802700bc00f80210026009490f80190ad60144038817702d201dc00e803909f203ec2d380b322b21184a10813f00521e0c3c68799021206048ff80cf0126) (q (ReplayFast.packedGroup 3 0xff401f400980061e940028077000e00d400081790022002c06783b280070f8407280070006033c03b803500020354005920b002a0034035802500860014371803b001e011c088871f0d9648dc017815f0066005c004801b0089000e0728007003a0054001800b001a01dc01a80250002101400f400380ee001c01a8025038200e431a91c30032005c001826c803b0394008c077000e00d4012806b0002010c23e826d00e215ac41d883f0006208c3c580172482127c2b7862708c2506cac68041015602d438280050db600c4388400780ee000401083e1000a00ec007804701ca00ac38f8011005a04f400e826d1076) (ReplayFast.packedGroup 1 0x39400187a5000a15a4003802500ee00d40008013085600bc3728009002a482c00580d502ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34238 : (runProg 6 (evenMask 217) (s34238,get4 s34238 0) p34238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R Z7448 u92 92),(R u1 Z3 1)⟩,⟨(R u26 Z894 26),Z4684,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1588,Z5265,Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z6756,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,Z3820,(R Z7634 u88 88),Z186⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨(R u107 Z1815 107),Z5451,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6917 u16 16),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z366,Z4064,Z7783,Z366⟩,⟨(R Z1227 u56 56),Z4993,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u112 Z2080 112),Z5719,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u64 Z3065 64),Z7016,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4324,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1426 26),(R Z5129 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2278 107),Z6065,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3382,Z7263,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,Z7481,(R u65 Z30 65)⟩,⟨Z970,(R Z4751 u78 78),Z970,Z970⟩,⟨Z1611,(R Z5291 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2616 113),Z6797,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R Z7655 u88 88),(R u65 Z231 65)⟩,⟨Z1111,(R Z4876 u102 102),Z1111,Z1111⟩,⟨Z1862,Z5475,Z1862,Z1862⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6938,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z394,(R Z4130 u78 78),Z394,Z394⟩,⟨(R u26 Z1311 26),Z5015,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2155,Z5758,Z2155,Z2155⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7175 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4472,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1487,(R Z5151 u78 78),Z1487,Z1487⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6302 u88 88),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3456,(R Z7328 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R Z7569 u88 88),(R u65 Z64 65)⟩,⟨Z999,Z4774,Z999,Z999⟩,⟨(R u64 Z1640 64),Z5352,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2663,(R Z6842 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z285,Z3982,(R Z7689 u92 92),Z285⟩,⟨Z1140,(R Z4912 u78 78),Z1140,Z1140⟩,⟨(R Z1939 u102 102),Z5656,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2924 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4178 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1327 26),Z5055,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2216 43),Z5799,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3213 64),Z7199,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨Z1507,(R Z5182 u78 78),Z1507,Z1507⟩,⟨(R u49 Z2496 49),(R Z6450 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,(R Z7399 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7592 u92 92),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),Z4803,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,Z5389,Z1731,Z1731⟩,⟨(R u113 Z2713 113),Z6886,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4020 u102 102),(R Z7739 u92 92),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),Z4942,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,(R Z5681 u102 102),Z2018,Z2018⟩,⟨Z2999,(R Z6993 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z525 43),Z4228,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1407 u92 92),(R (R Z5080 u78 78) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨Z3320,(R Z7238 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u112 Z812 112),Z4596,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1533,Z5216,Z1533,Z1533⟩,⟨(R u113 Z2521 113),(R Z6719 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R Z7425 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7454,(R u1 Z18 1)⟩,⟨Z922,Z4734,Z922,Z922⟩,⟨Z1599,Z5270,Z1599,Z1599⟩,⟨Z2575,(R (R Z6769 u16 16) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z191,Z3858,(R Z7640 u88 88),Z191⟩,⟨Z1099,Z4856,Z1099,Z1099⟩,⟨Z1833,(R Z5456 u102 102),Z1833,Z1833⟩,⟨Z2804,(R Z6923 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z375 u16 16),Z4083,Z7792,(R Z375 u16 16)⟩,⟨Z1280,Z4999,Z1280,Z1280⟩,⟨(R u120 (R u112 Z2092 112) 120),(R Z5726 u102 102),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨(R Z3099 u128 128),Z7024,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z592,Z4332,Z592,Z592⟩,⟨Z1430,(R Z5135 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z6073,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3395,Z7285,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7489 u88 88),Z35⟩,⟨Z982,(R Z4757 u78 78),Z982,Z982⟩,⟨(R u87 Z1615 87),Z5300,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2636,Z6807,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z239 65),Z3887,(R Z7663 u88 88),(R u65 Z239 65)⟩,⟨Z1115,Z4883,Z1115,Z1115⟩,⟨Z1876,(R Z5482 u102 102),Z1876,Z1876⟩,⟨(R u120 Z2867 120),Z6943,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4146 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1315 26),Z5022,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,(R Z5765 u102 102),Z2178,Z2178⟩,⟨(R u109 Z3147 109),(R Z7181 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4482 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1491,(R Z5158 u78 78),Z1491,Z1491⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6318,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3463,(R (R Z7334 u16 16) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7573 u88 88),(R u65 Z68 65)⟩,⟨Z1003,Z4778,Z1003,Z1003⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5367,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u120 Z2671 120),Z6850,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3992,(R Z7695 u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1144 u88 88),(R Z4918 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1955,Z5663,Z1955,Z1955⟩,⟨Z2942,(R Z6976 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z489,(R Z4187 u78 78),Z489,Z489⟩,⟨Z1360,(R Z5062 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z5815,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,Z7216,Z3237,Z3237⟩⟩,⟨⟨(R Z749 u16 16),Z4554,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,Z5197,Z1514,Z1514⟩,⟨(R u113 Z2508 113),(R Z6458 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3522,(R Z7411 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,Z3793,Z7598,Z146⟩,⟨(R Z1063 u23 23),Z4807,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1749,Z5397,Z1749,Z1749⟩,⟨(R u113 Z2720 113),Z6902,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4027,(R Z7760 u92 92),(R u87 Z340 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4951,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2038,Z5690,Z2038,Z2038⟩,⟨(R u107 Z3028 107),(R Z6997 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4242,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1411 u92 92),(R Z5087 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2250 43),(R Z5991 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,Z7245,Z3326,Z3326⟩⟩,⟨⟨(R u112 Z822 112),(R Z4624 u102 102),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u126 Z1554 126),Z5248,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2525 49),Z6723,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,(R Z7429 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7459,(R u65 Z22 65)⟩,⟨(R Z933 u90 90),Z4740,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1603 87),(R Z5277 u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2588 49),(R Z6781 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3862,(R (R Z7645 u88 88) u92 92),(R u1 Z195 1)⟩,⟨Z1103,Z4861,Z1103,Z1103⟩,⟨Z1847,Z5464,Z1847,Z1847⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6928 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z380,Z4096,Z380,Z380⟩,⟨(R Z1301 u90 90),(R Z5004 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5735,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7043 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z613,(R Z4340 u102 102),Z613,Z613⟩,⟨Z1466,(R (R Z5140 u78 78) u102 102),Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z6174,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,(R (R Z7295 u16 16) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R Z7507 u88 88),(R u1 Z39 1)⟩,⟨Z991,(R Z4761 u78 78),Z991,Z991⟩,⟨Z1621,Z5316,Z1621,Z1621⟩,⟨(R Z2650 u56 56),(R Z6820 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z261,Z3895,(R Z7669 u88 88),Z261⟩,⟨Z1126,Z4893,Z1126,Z1126⟩,⟨Z1885,Z5491,Z1885,Z1885⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6961 u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4154 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1319 26),(R Z5030 u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2203 u110 110),Z5773,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z3191 126),(R Z7190 u88 88),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4492,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1495,(R (R Z5165 u78 78) u102 102),Z1495,Z1495⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z6402 u88 88),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3488,(R (R Z7341 u16 16) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z7579,Z87⟩,⟨Z1007,Z4787,Z1007,Z1007⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5374 u102 102),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨Z2678,Z6857,Z2678,Z2678⟩⟩,⟨⟨Z304,Z4006,Z7710,Z304⟩,⟨(R u87 Z1185 87),Z4925,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1964,Z5669,Z1964,Z1964⟩,⟨(R u26 Z2966 26),(R Z6980 u88 88),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4196,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1382,(R Z5066 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R Z5825 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7223,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z772 u111 111),Z4562,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1519,Z5205,Z1519,Z1519⟩,⟨(R u113 Z2512 113),Z6518,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,Z7415,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,Z3799,Z7603,Z159⟩,⟨(R Z1068 u23 23),Z4839,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1778 u102 102),Z5407,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2734,(R Z6907 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z353,Z4039,Z7769,Z353⟩,⟨Z1213,Z4957,Z1213,Z1213⟩,⟨(R Z2047 u111 111),Z5706,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3037 107),Z7003,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4252,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1416 26),(R Z5093 u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2270 107),Z6034,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,(R Z7250 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4645 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,Z5252,Z1573,Z1573⟩,⟨(R u49 Z2530 49),Z6728,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3579,(R Z7434 u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z7469,(R u65 Z26 65)⟩,⟨(R Z959 u23 23),Z4744,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1607 87),Z5284,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2605 113),Z6788,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7649 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1107,(R Z4868 u102 102),Z1107,Z1107⟩,⟨Z1855,Z5470,Z1855,Z1855⟩,⟨(R u120 Z2819 120),(R Z6934 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,⟨Z1306,Z5011,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5751,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3124 45),(R Z7109 u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z617 u92 92),Z4348,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1477,(R Z5147 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z6197,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7305 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7533,(R u1 Z43 1)⟩,⟨Z995,Z4768,Z995,Z995⟩,⟨(R u64 Z1632 64),Z5320,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2654 u56 56),(R Z6825 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z267,Z3976,(R Z7678 u88 88),Z267⟩,⟨Z1130,(R Z4906 u78 78),Z1130,Z1130⟩,⟨Z1890,Z5507,Z1890,Z1890⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6966,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4162 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1323 26),Z5039,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2211 43),(R Z5790 u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7194,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4516,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R Z5172 u78 78),Z1500,Z1500⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),Z6422,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3496,(R (R Z7358 u16 16) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7584,(R u1 Z100 1)⟩,⟨Z1025,Z4793,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5381,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2694 49),Z6870,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z318,Z4011,Z7728,Z318⟩,⟨(R u87 Z1189 87),Z4934,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,Z5674,Z1996,Z1996⟩,⟨(R u126 Z2984 126),Z6987,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4216,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1397,(R Z5073 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2238 107),Z5842,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R Z7229 u88 88),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z776 u111 111),Z4580,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u26 Z1525 26),Z5212,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2516 113),Z6714,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3551,Z7420,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z163,Z3813,Z7618,Z163⟩,⟨Z1077,Z4843,Z1077,Z1077⟩,⟨(R Z1782 u102 102),Z5445,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2757 u56 56),Z6911,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z359,Z4048,Z7777,Z359⟩,⟨(R (R Z1223 u23 23) u56 56),Z4963,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2053,Z5711,Z2053,Z2053⟩,⟨(R u107 Z3045 107),Z7007,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z568,Z4276,Z568,Z568⟩,⟨Z1422,(R Z5099 u78 78),Z1422,Z1422⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6050,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3359,(R Z7254 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4664,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,Z5259,Z1579,Z1579⟩,⟨(R u113 Z2551 113),Z6749,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3594,Z7441,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3612,(R Z7449 u92 92),(R u1 Z8 1)⟩,⟨(R u26 Z900 26),Z4692,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1591,Z5267,Z1591,Z1591⟩,⟨(R u113 Z2556 113),Z6758,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3823,(R Z7635 u88 88),Z188⟩,⟨Z1096,(R Z4851 u102 102),Z1096,Z1096⟩,⟨(R u107 Z1818 107),Z5453,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 Z2778 126),(R Z6919 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z369,Z4076,Z7784,Z369⟩,⟨Z1254,(R Z4994 u102 102),Z1254,Z1254⟩,⟨(R u120 (R u112 Z2083 112) 120),Z5722,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨Z3067,Z7018,Z3067,Z3067⟩⟩,⟨⟨Z589,Z4329,Z589,Z589⟩,⟨(R u26 Z1427 26),(R (R Z5130 u78 78) u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2297 45),Z6066,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3392,Z7268,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,Z7483,(R u65 Z31 65)⟩,⟨(R u87 Z979 87),(R Z4752 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1612 87),Z5292,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2617 113),Z6800,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R Z7656 u88 88),(R u65 Z232 65)⟩,⟨Z1112,(R Z4877 u102 102),Z1112,Z1112⟩,⟨Z1863,Z5478,Z1863,Z1863⟩,⟨Z2827,Z6940,Z2827,Z2827⟩⟩,⟨⟨Z397,(R Z4132 u78 78),Z397,Z397⟩,⟨(R u26 Z1312 26),Z5018,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2175,Z5760,Z2175,Z2175⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7176 u16 16) u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4476,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1488,(R Z5154 u78 78),Z1488,Z1488⟩,⟨(R u45 Z2334 45),Z6306,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R Z7330 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7570 u88 88),(R u65 Z65 65)⟩,⟨Z1000,Z4775,Z1000,Z1000⟩,⟨(R u64 Z1643 64),Z5362,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u120 Z2665 120),(R Z6843 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3983,(R Z7692 u92 92),(R Z294 u78 78)⟩,⟨Z1141,(R (R Z4913 u78 78) u102 102),Z1141,Z1141⟩,⟨Z1944,Z5657,Z1944,Z1944⟩,⟨(R u113 Z2928 113),(R Z6973 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z472,(R Z4180 u78 78),Z472,Z472⟩,⟨(R u26 Z1330 26),(R Z5057 u78 78),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2218 43),Z5801,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3215 64),Z7200,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4532,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R Z5191 u78 78),Z1509,Z1509⟩,⟨(R u49 Z2505 49),(R (R Z6453 u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3517,(R Z7401 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7593 u92 92),(R u65 Z126 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4804,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1742,(R Z5391 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2714 113),(R Z6891 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4024,(R Z7743 u92 92),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),(R Z4944 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,(R Z5684 u102 102),Z2020,Z2020⟩,⟨(R u43 Z3005 43),(R Z6994 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z530 43),Z4230,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1408 u92 92),(R Z5081 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5982 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,Z7239,Z3321,Z3321⟩⟩,⟨⟨(R u112 Z813 112),Z4600,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u26 Z1536 26),Z5219,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨Z2522,Z6720,Z2522,Z2522⟩,⟨Z3566,(R Z7426 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7455,(R u65 Z19 65)⟩,⟨(R Z930 u90 90),Z4735,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1600 87),Z5271,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2576 49),(R Z6772 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3859,(R Z7641 u88 88),Z192⟩,⟨Z1100,Z4858,Z1100,Z1100⟩,⟨Z1837,Z5457,Z1837,Z1837⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6925 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4084,Z7810,(R Z377 u16 16)⟩,⟨Z1292,Z5001,Z1292,Z1292⟩,⟨(R u112 Z2093 112),(R Z5729 u102 102),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7027,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z602,Z4334,Z602,Z602⟩,⟨Z1431,(R Z5137 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z6085,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3399,Z7288,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7492,(R u1 Z36 1)⟩,⟨Z986,(R Z4758 u78 78),Z986,Z986⟩,⟨(R u87 Z1616 87),Z5302,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2642,Z6809,Z2642,Z2642⟩⟩,⟨⟨Z247,Z3888,(R Z7665 u88 88),Z247⟩,⟨Z1116,Z4886,Z1116,Z1116⟩,⟨Z1879,(R Z5485 u102 102),Z1879,Z1879⟩,⟨(R u120 Z2869 120),Z6944,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4148 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1316 26),Z5023,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2179,(R Z5767 u102 102),Z2179,Z2179⟩,⟨(R u109 Z3150 109),(R Z7184 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4484 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1492,(R Z5159 u78 78),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6334,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3464,(R (R Z7336 u16 16) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7574 u88 88),(R u65 Z69 65)⟩,⟨Z1004,Z4781,Z1004,Z1004⟩,⟨(R (R Z1674 u92 92) u128 128),Z5370,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u120 Z2672 120),Z6851,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4002,Z7701,(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(R Z4920 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R Z5664 u102 102),Z1956,Z1956⟩,⟨Z2946,(R Z6977 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z500,(R Z4188 u78 78),Z500,Z500⟩,⟨Z1365,(R Z5063 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2226 107),(R Z5817 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3255,(R Z7217 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z750,Z4556,Z750,Z750⟩,⟨Z1515,Z5198,Z1515,Z1515⟩,⟨(R u113 Z2509 113),(R Z6462 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3524,Z7412,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z152,Z3794,Z7599,Z152⟩,⟨(R Z1064 u23 23),Z4810,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1754,Z5400,Z1754,Z1754⟩,⟨(R u113 Z2725 113),Z6904,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4028,(R Z7763 u92 92),(R u87 Z343 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4954,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2043 u111 111),Z5692,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u107 Z3031 107),(R Z6999 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4243,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R Z5090 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z5998,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,Z7246,Z3327,Z3327⟩⟩,⟨⟨(R u112 Z823 112),(R Z4626 u102 102),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u126 Z1560 126),Z5249,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2526 49),Z6724,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3574,(R Z7430 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7464,(R u65 Z23 65)⟩,⟨(R Z934 u90 90),Z4741,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1604,Z5278,Z1604,Z1604⟩,⟨(R u49 Z2591 49),Z6784,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R (R Z7646 u88 88) u92 92),(R u1 Z200 1)⟩,⟨Z1104,Z4862,Z1104,Z1104⟩,⟨Z1849,(R Z5465 u102 102),Z1849,Z1849⟩,⟨(R u120 Z2815 120),(R Z6929 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z381,Z4098,Z381,Z381⟩,⟨(R Z1302 u90 90),Z5005,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5737,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7056 u16 16) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4342,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1467,(R Z5141 u78 78),Z1467,Z1467⟩,⟨(R u45 Z2310 45),Z6175,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,(R Z7296 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R Z7522 u92 92),(R u1 Z40 1)⟩,⟨Z992,(R Z4762 u78 78),Z992,Z992⟩,⟨Z1625,Z5317,Z1625,Z1625⟩,⟨(R Z2651 u56 56),(R Z6822 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z262,Z3934,(R Z7673 u88 88),Z262⟩,⟨Z1127,Z4902,Z1127,Z1127⟩,⟨Z1886,Z5493,Z1886,Z1886⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6962,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4156 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u26 Z1320 26),(R Z5033 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2204 u110 110),Z5776,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z3193 126),Z7191,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z688,Z4504,Z688,Z688⟩,⟨Z1497,(R (R Z5166 u78 78) u102 102),Z1497,Z1497⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z6406,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3489,(R (R Z7343 u16 16) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7580,Z88⟩,⟨Z1008,Z4788,Z1008,Z1008⟩,⟨Z1678,Z5375,Z1678,Z1678⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z307,Z4008,Z7723,Z307⟩,⟨(R u87 Z1186 87),Z4926,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1965,Z5671,Z1965,Z1965⟩,⟨(R u126 Z2973 126),(R Z6982 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4212,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1383,(R Z5067 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R Z5827 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7225,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z773 u111 111),Z4564,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u26 Z1520 26),Z5207,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2513 113),(R Z6533 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,Z7417,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z160,Z3800,Z7608,Z160⟩,⟨(R u87 Z1070 87),Z4840,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1779 u102 102),Z5416,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2744,Z6908,Z2744,Z2744⟩⟩,⟨⟨Z354,Z4040,Z7770,Z354⟩,⟨Z1215,(R Z4958 u102 102),Z1215,Z1215⟩,⟨(R Z2048 u111 111),Z5708,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3041 107),Z7004,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4254,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1417 26),(R (R Z5094 u78 78) u102 102),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2271 107),(R Z6037 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3352,(R Z7251 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4647 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,Z5255,Z1575,Z1575⟩,⟨(R u49 Z2532 49),(R Z6732 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,Z7435,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z7474,(R u65 Z27 65)⟩,⟨(R u87 Z967 87),Z4745,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1608,(R Z5285 u102 102),Z1608,Z1608⟩,⟨(R u113 Z2612 113),Z6789,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R (R Z7650 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1108,Z4870,Z1108,Z1108⟩,⟨Z1856,Z5472,Z1856,Z1856⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6935,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z388,(R Z4122 u78 78),Z388,Z388⟩,⟨(R u26 Z1308 26),Z5012,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5753 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3125 45),(R Z7128 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z618,Z4360,Z618,Z618⟩,⟨Z1480,(R Z5148 u78 78),Z1480,Z1480⟩,⟨(R u109 Z2325 109),(R Z6234 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R Z7320 u16 16) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,Z7535,(R u1 Z45 1)⟩,⟨Z996,Z4769,Z996,Z996⟩,⟨(R u64 Z1634 64),Z5321,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2659 120),Z6833,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z269,(R Z3978 u78 78),(R Z7680 u88 88),Z269⟩,⟨Z1131,(R Z4909 u78 78),Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z5653,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6967,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),Z5041,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2212 43),(R Z5793 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7195,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4520,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1501,(R Z5175 u78 78),Z1501,Z1501⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R (R Z7360 u16 16) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7586,(R u1 Z104 1)⟩,⟨Z1031,Z4798,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5382 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2700 49),Z6871,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z321 u23 23),Z4012,Z7730,(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),Z4936,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z5677,Z2006,Z2006⟩,⟨Z2986,Z6988,Z2986,Z2986⟩⟩,⟨⟨(R u43 Z519 43),Z4220,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1401,(R Z5077 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z5851,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R Z7230 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z809,Z4586,Z809,Z809⟩,⟨Z1527,Z5213,Z1527,Z1527⟩,⟨(R u113 Z2517 113),(R Z6715 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,Z7421,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z164,Z3814,Z7625,Z164⟩,⟨(R u87 Z1082 87),Z4846,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1784,(R Z5446 u102 102),Z1784,Z1784⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6913,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z360,(R Z4052 u78 78),Z7778,Z360⟩,⟨(R (R Z1224 u23 23) u56 56),Z4965,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2056,Z5714,Z2056,Z2056⟩,⟨Z3047,Z7012,Z3047,Z3047⟩⟩,⟨⟨Z579,Z4310,Z579,Z579⟩,⟨Z1423,(R Z5101 u78 78),Z1423,Z1423⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6054 u88 88),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3372,(R Z7255 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4670,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,(R Z5260 u102 102),Z1582,Z1582⟩,⟨(R u113 Z2552 113),(R Z6752 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7450 u92 92),(R u1 Z9 1)⟩,⟨Z906,Z4728,Z906,Z906⟩,⟨(R Z1597 u23 23),Z5268,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u113 Z2557 113),(R Z6766 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3830,(R Z7638 u88 88),Z189⟩,⟨Z1097,Z4852,Z1097,Z1097⟩,⟨(R u107 Z1827 107),Z5454,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2787,(R (R Z6920 u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z372,Z4080,Z7787,Z372⟩,⟨(R u26 Z1255 26),Z4995,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u112 Z2084 112),Z5724,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u64 Z3070 64),Z7022,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4330,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1428 26),(R Z5131 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2298 45),Z6067,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3393,Z7270,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7484,(R u65 Z32 65)⟩,⟨(R u87 Z980 87),(R Z4753 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1613 87),Z5295,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2626,Z6801,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7658 u88 88),(R u65 Z233 65)⟩,⟨Z1113,(R Z4880 u102 102),Z1113,Z1113⟩,⟨Z1870,Z5480,Z1870,Z1870⟩,⟨(R u87 Z2828 87),Z6941,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4142 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1313 26),Z5020,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2176,(R Z5761 u102 102),Z2176,Z2176⟩,⟨(R u109 Z3143 109),(R Z7177 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4478,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1489,(R Z5156 u78 78),Z1489,Z1489⟩,⟨(R u45 Z2336 45),(R Z6310 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R (R Z7332 u16 16) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7571 u88 88),(R u65 Z66 65)⟩,⟨Z1001,(R Z4776 u102 102),Z1001,Z1001⟩,⟨(R Z1646 u16 16),Z5363,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u120 Z2667 120),Z6848,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3984,(R Z7693 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1142 u88 88),(R Z4914 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,Z5660,Z1949,Z1949⟩,⟨(R u113 Z2934 113),(R Z6974 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4185 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1332 26),(R Z5058 u78 78),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u43 Z2223 43),Z5804,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3216 64),(R Z7205 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4544,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,Z5193,Z1510,Z1510⟩,⟨(R u113 Z2506 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3519,Z7402,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z7594 u92 92),(R u65 Z130 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4805 u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1743,(R Z5394 u102 102),Z1743,Z1743⟩,⟨(R u113 Z2718 113),Z6892,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z4025,(R Z7744 u92 92),Z335⟩,⟨(R (R u87 Z1195 87) u88 88),Z4946,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2021,(R Z5686 u102 102),Z2021,Z2021⟩,⟨(R u43 Z3009 43),(R Z6995 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4232,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),(R Z5082 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2245 43),(R Z5983 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,Z7240,Z3322,Z3322⟩⟩,⟨⟨Z820,Z4612,Z820,Z820⟩,⟨Z1547,Z5221,Z1547,Z1547⟩,⟨(R u49 Z2523 49),(R Z6721 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3569,(R Z7427 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7456,(R u65 Z20 65)⟩,⟨(R Z931 u90 90),Z4736,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1601,Z5274,Z1601,Z1601⟩,⟨(R u49 Z2579 49),Z6779,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z193,Z3860,(R (R Z7643 u88 88) u92 92),Z193⟩,⟨Z1101,Z4859,Z1101,Z1101⟩,⟨Z1840,Z5461,Z1840,Z1840⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6926 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4088,Z7813,(R Z378 u16 16)⟩,⟨Z1293,Z5002,Z1293,Z1293⟩,⟨(R u120 Z2094 120),(R Z5731 u102 102),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7029,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z604,Z4336,Z604,Z604⟩,⟨Z1432,(R Z5138 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z6094,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,Z7290,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R (R Z7502 u88 88) u92 92),(R u1 Z37 1)⟩,⟨Z989,(R Z4759 u78 78),Z989,Z989⟩,⟨Z1617,Z5311,Z1617,Z1617⟩,⟨Z2644,Z6812,Z2644,Z2644⟩⟩,⟨⟨Z256,Z3890,(R Z7667 u88 88),Z256⟩,⟨Z1117,Z4888,Z1117,Z1117⟩,⟨Z1882,(R Z5487 u102 102),Z1882,Z1882⟩,⟨(R u120 Z2872 120),(R Z6959 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z406,(R Z4150 u78 78),Z406,Z406⟩,⟨(R u26 Z1317 26),Z5026,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2201,Z5768,Z2201,Z2201⟩,⟨(R u109 Z3151 109),(R Z7186 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4486,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1493,(R Z5162 u78 78),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6338,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3465,(R (R Z7337 u16 16) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7576 u88 88),(R u65 Z70 65)⟩,⟨Z1005,Z4783,Z1005,Z1005⟩,⟨(R (R Z1675 u88 88) u128 128),Z5372,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u120 Z2673 120),Z6852,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4003,Z7703,(R (R Z299 u78 78) u102 102)⟩,⟨Z1146,Z4921,Z1146,Z1146⟩,⟨Z1958,Z5665,Z1958,Z1958⟩,⟨(R u26 Z2956 26),(R Z6978 u88 88),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4192,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1371,(R Z5064 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z5820 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7218,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z753,(R Z4558 u102 102),Z753,Z753⟩,⟨Z1516,(R Z5200 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2510 113),(R Z6486 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3525,(R Z7413 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z156,Z3795,Z7600,Z156⟩,⟨(R Z1065 u23 23),Z4812,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1755,Z5402,Z1755,Z1755⟩,⟨(R u113 Z2726 113),(R Z6905 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4037,(R Z7764 u92 92),(R u87 Z346 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4955,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2044 u111 111),Z5695,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3033 107),Z7001,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4244,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1414 26),(R Z5091 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2252 43),Z6006,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3328,(R Z7248 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z824 u78 78),(R Z4628 u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z5250 u102 102),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u49 Z2527 49),Z6725,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3575,(R Z7431 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7466,(R u65 Z24 65)⟩,⟨(R Z957 u23 23),Z4742,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1605,Z5279,Z1605,Z1605⟩,⟨(R u113 Z2603 113),Z6786,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R (R Z7647 u88 88) u92 92),(R u1 Z206 1)⟩,⟨Z1105,Z4865,Z1105,Z1105⟩,⟨Z1850,Z5466,Z1850,Z1850⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6930 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z383,Z4100,Z383,Z383⟩,⟨(R Z1304 u90 90),Z5006,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5740,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3105,(R Z7070 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z615 u92 92),Z4344,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1468,(R Z5142 u78 78),Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z6182,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3437,(R (R Z7297 u16 16) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R Z7526 u92 92),(R u1 Z41 1)⟩,⟨Z993,(R Z4765 u78 78),Z993,Z993⟩,⟨(R u64 Z1629 64),Z5318,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2652,(R Z6823 u88 88),Z2652,Z2652⟩⟩,⟨⟨Z263,Z3962,(R Z7674 u88 88),Z263⟩,⟨Z1128,(R Z4904 u78 78),Z1128,Z1128⟩,⟨Z1888,Z5496,Z1888,Z1888⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6963,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4158 u78 78) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1321 26),(R Z5035 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2205,Z5778,Z2205,Z2205⟩,⟨(R u126 Z3202 126),(R Z7192 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4512,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1498,(R (R Z5169 u78 78) u102 102),Z1498,Z1498⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z6410 u92 92),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3491,(R Z7349 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,Z7581,(R u1 Z89 1)⟩,⟨Z1018,Z4789,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5376,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2688 49),Z6864,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z309,Z4009,Z7725,Z309⟩,⟨(R u87 Z1187 87),Z4927,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1967,(R Z5672 u102 102),Z1967,Z1967⟩,⟨(R u126 Z2978 126),Z6983,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4213,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1384,(R Z5070 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R Z5836 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3271 64),(R Z7227 u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z774 u111 111),Z4568,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1522,Z5210,Z1522,Z1522⟩,⟨(R u113 Z2514 113),Z6569,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,Z7418,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z161,Z3810,Z7610,Z161⟩,⟨(R u87 Z1072 87),(R Z4841 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1780 u102 102),Z5443,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2753,Z6909,Z2753,Z2753⟩⟩,⟨⟨Z356,Z4045,Z7772,Z356⟩,⟨Z1218,Z4959,Z1218,Z1218⟩,⟨Z2049,(R Z5709 u102 102),Z2049,Z2049⟩,⟨(R u107 Z3042 107),Z7005,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z559,Z4256,Z559,Z559⟩,⟨Z1419,(R Z5095 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2272 107),Z6041,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3353,(R Z7252 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4648 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,Z5257,Z1576,Z1576⟩,⟨(R u113 Z2549 113),Z6739,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,Z7436,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7475,(R u65 Z28 65)⟩,⟨(R u87 Z968 87),Z4748,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1609 87),(R Z5286 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2613 113),Z6791,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R Z7653 u88 88),(R u65 Z226 65)⟩,⟨Z1109,Z4873,Z1109,Z1109⟩,⟨Z1858,(R Z5473 u102 102),Z1858,Z1858⟩,⟨(R u120 Z2821 120),(R Z6936 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,(R Z4124 u78 78),Z390,Z390⟩,⟨(R u26 Z1309 26),(R Z5013 u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5754,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7141,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4366,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1481,(R (R Z5149 u78 78) u102 102),Z1481,Z1481⟩,⟨(R u109 Z2326 109),(R Z6242 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R Z7323 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z7567 u88 88),(R u65 Z62 65)⟩,⟨Z997,Z4772,Z997,Z997⟩,⟨Z1636,Z5324,Z1636,Z1636⟩,⟨(R u120 Z2661 120),(R Z6839 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z272,(R Z3979 u78 78),(R Z7683 u88 88),Z272⟩,⟨Z1138,(R Z4910 u78 78),Z1138,Z1138⟩,⟨Z1913,Z5654,Z1913,Z1913⟩,⟨(R u49 Z2902 49),Z6969,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4166 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1325 26),Z5044,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2213 43),(R Z5795 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7196,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z696,(R Z4522 u102 102),Z696,Z696⟩,⟨Z1503,(R Z5177 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2491 49),Z6434,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,(R Z7366 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z7588 u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4801,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5384,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z324 u23 23),Z4015,(R Z7735 u92 92),(R Z324 u23 23)⟩,⟨(R u87 Z1191 87),Z4937,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2012,Z5679,Z2012,Z2012⟩,⟨(R u126 Z2989 126),Z6990,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4224 u102 102),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1403,(R Z5078 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2240 107),Z5861,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,(R Z7234 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u112 Z810 112),Z4588,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u26 Z1530 26),(R Z5214 u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2518 113),Z6716,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3557,(R Z7423 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z166,Z3816,Z7628,Z166⟩,⟨(R u87 Z1083 87),Z4848,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z1789 43),Z5447,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u126 Z2769 126),Z6914,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z363,Z4056,Z7779,Z363⟩,⟨(R (R Z1225 u23 23) u56 56),Z4991,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2062,Z5716,Z2062,Z2062⟩,⟨Z3052,Z7013,Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),Z4312,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1424 26),(R Z5127 u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2276 107),(R Z6061 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5261,Z1584,Z1584⟩,⟨(R u113 Z2553 113),(R Z6754 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,(R Z7444 u92 92),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7451 u92 92),(R u1 Z12 1)⟩,⟨Z921,(R Z4733 u78 78),Z921,Z921⟩,⟨(R Z1598 u23 23),(R Z5269 u102 102),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2558 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3854,(R Z7639 u88 88),Z190⟩,⟨Z1098,Z4853,Z1098,Z1098⟩,⟨(R u107 Z1830 107),Z5455,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2801,(R (R Z6922 u16 16) u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z374 u16 16),Z4081,Z7791,(R Z374 u16 16)⟩,⟨(R u26 Z1260 26),Z4996,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u120 Z2085 120),(R Z5725 u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3076,Z7023,Z3076,Z3076⟩⟩,⟨⟨(R Z591 u16 16),Z4331,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1429 26),(R Z5132 u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2299 45),Z6069,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3394,Z7272,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,Z7486,(R u65 Z34 65)⟩,⟨(R u87 Z981 87),(R Z4756 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1614,Z5297,Z1614,Z1614⟩,⟨Z2628,(R Z6806 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z7661 u88 88),(R u65 Z237 65)⟩,⟨Z1114,(R Z4882 u102 102),Z1114,Z1114⟩,⟨Z1875,(R Z5481 u102 102),Z1875,Z1875⟩,⟨(R u87 Z2833 87),Z6942,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4144 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1314 26),(R Z5021 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2177,(R Z5762 u102 102),Z2177,Z2177⟩,⟨(R u109 Z3145 109),(R (R Z7178 u16 16) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4480,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1490,(R (R Z5157 u78 78) u102 102),Z1490,Z1490⟩,⟨(R u45 Z2338 45),Z6314,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z7572 u88 88),(R u65 Z67 65)⟩,⟨Z1002,Z4777,Z1002,Z1002⟩,⟨Z1654,(R Z5365 u102 102),Z1654,Z1654⟩,⟨Z2669,Z6849,Z2669,Z2669⟩⟩,⟨⟨(R Z296 u102 102),Z3990,(R Z7694 u92 92),(R Z296 u102 102)⟩,⟨(R Z1143 u88 88),(R Z4915 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,Z5662,Z1950,Z1950⟩,⟨(R u113 Z2937 113),(R Z6975 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4186 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1333 26),(R Z5061 u78 78),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2224 43),Z5806,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3220 64),(R Z7215 u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4552,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,Z5196,Z1513,Z1513⟩,⟨(R u113 Z2507 113),(R (R Z6455 u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3521,Z7406,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7595 u92 92),Z141⟩,⟨Z1042,Z4806,Z1042,Z1042⟩,⟨Z1744,(R Z5396 u102 102),Z1744,Z1744⟩,⟨(R u113 Z2719 113),(R Z6901 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4026,(R Z7746 u92 92),(R u87 Z336 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4949,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2032,Z5687,Z2032,Z2032⟩,⟨(R u43 Z3018 43),(R Z6996 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4241,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),(R Z5085 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2246 43),(R Z5989 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,Z7244,Z3325,Z3325⟩⟩,⟨⟨(R u112 Z821 112),Z4620,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u126 Z1549 126),Z5247,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u49 Z2524 49),Z6722,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3570,(R Z7428 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7457,(R u65 Z21 65)⟩,⟨Z932,Z4739,Z932,Z932⟩,⟨Z1602,Z5276,Z1602,Z1602⟩,⟨(R u49 Z2587 49),Z6780,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3861,(R (R Z7644 u88 88) u92 92),Z194⟩,⟨Z1102,(R Z4860 u102 102),Z1102,Z1102⟩,⟨Z1841,Z5463,Z1841,Z1841⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6927 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4092 u102 102),Z7844,(R Z379 u16 16)⟩,⟨Z1296,Z5003,Z1296,Z1296⟩,⟨(R u120 (R u112 Z2095 112) 120),Z5732,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,⟨(R Z3102 u92 92),Z7032,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4338 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1433,(R Z5139 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2308 45),Z6173,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,(R Z7294 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R Z7503 u88 88),(R u1 Z38 1)⟩,⟨Z990,(R (R Z4760 u78 78) u102 102),Z990,Z990⟩,⟨(R u87 Z1618 87),Z5315,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2648,(R (R Z6819 u88 88) u92 92),Z2648,Z2648⟩⟩,⟨⟨Z258,Z3892,(R Z7668 u88 88),Z258⟩,⟨Z1120,Z4891,Z1120,Z1120⟩,⟨Z1884,Z5488,Z1884,Z1884⟩,⟨(R u120 Z2878 120),Z6960,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4152 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1318 26),Z5028,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2202 u110 110),Z5771,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3189 126),Z7189,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4488,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1494,(R Z5164 u78 78),Z1494,Z1494⟩,⟨(R u112 Z2479 112),Z6342,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3467,(R (R Z7339 u16 16) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7578 u92 92),(R u65 Z71 65)⟩,⟨Z1006,Z4784,Z1006,Z1006⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5373,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2674,Z6853,Z2674,Z2674⟩⟩,⟨⟨Z300,Z4004,Z7708,Z300⟩,⟨(R Z1147 u88 88),Z4922,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z5666,Z1962,Z1962⟩,⟨(R u26 Z2962 26),(R Z6979 u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z507 u78 78),Z4194,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,(R (R Z5065 u78 78) u102 102),Z1381,Z1381⟩,⟨(R u107 Z2229 107),(R Z5822 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7219,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z758,(R Z4560 u102 102),Z758,Z758⟩,⟨Z1518,Z5202,Z1518,Z1518⟩,⟨(R u113 Z2511 113),(R Z6493 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z7414,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3797,Z7601,Z158⟩,⟨Z1067,Z4838,Z1067,Z1067⟩,⟨Z1756,Z5405,Z1756,Z1756⟩,⟨Z2731,Z6906,Z2731,Z2731⟩⟩,⟨⟨Z348,Z4038,(R Z7766 u92 92),Z348⟩,⟨Z1212,Z4956,Z1212,Z1212⟩,⟨(R Z2046 u111 111),Z5697,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3035 107),Z7002,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4250,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1415 26),(R Z5092 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6033,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3339,(R Z7249 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4640 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,Z5251,Z1572,Z1572⟩,⟨(R u49 Z2528 49),Z6727,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,(R Z7432 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7468,(R u65 Z25 65)⟩,⟨(R Z958 u23 23),(R Z4743 u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1606 87),Z5282,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2604 113),Z6787,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R Z7648 u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z1106,Z4867,Z1106,Z1106⟩,⟨Z1853,Z5467,Z1853,Z1853⟩,⟨(R u120 Z2818 120),Z6933,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z384,Z4112,Z384,Z384⟩,⟨(R Z1305 u90 90),Z5009,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5742,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3121 45),(R (R Z7108 u88 88) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z616 u92 92),Z4346,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1471,(R Z5145 u78 78),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R Z6194 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R Z7303 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7532,(R u1 Z42 1)⟩,⟨Z994,(R Z4767 u78 78),Z994,Z994⟩,⟨Z1630,(R Z5319 u102 102),Z1630,Z1630⟩,⟨(R Z2653 u56 56),(R Z6824 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z265,Z3975,(R Z7675 u88 88),Z265⟩,⟨Z1129,(R Z4905 u78 78),Z1129,Z1129⟩,⟨Z1889,Z5498,Z1889,Z1889⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6964,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4160 u78 78) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1322 26),Z5036,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2206 u110 110),Z5787,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7193,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4514,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1499,(R (R Z5171 u78 78) u102 102),Z1499,Z1499⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z6414,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3495,(R Z7351 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7583,(R u1 Z91 1)⟩,⟨Z1019,(R Z4791 u102 102),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5379,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2692 49),Z6869,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z315,Z4010,Z7727,Z315⟩,⟨(R u87 Z1188 87),Z4931,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1969,Z5673,Z1969,Z1969⟩,⟨(R u126 Z2983 126),Z6984,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z512,Z4215,Z512,Z512⟩,⟨Z1385,(R Z5072 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z5840,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),(R (R Z7228 u88 88) u92 92),(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z775 u111 111),Z4578,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u26 Z1524 26),Z5211,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3550,Z7419,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z162,Z3811,Z7612,Z162⟩,⟨Z1076,Z4842,Z1076,Z1076⟩,⟨Z1781,Z5444,Z1781,Z1781⟩,⟨(R (R Z2756 u56 56) u62 62),Z6910,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z357,Z4047,Z7776,Z357⟩,⟨(R Z1222 u23 23),Z4960,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2050,Z5710,Z2050,Z2050⟩,⟨(R u107 Z3044 107),Z7006,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z565,Z4274,Z565,Z565⟩,⟨Z1420,(R Z5096 u78 78),Z1420,Z1420⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6042,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3357,(R Z7253 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,Z5258,Z1578,Z1578⟩,⟨(R u113 Z2550 113),Z6742,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3593,Z7440,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3652,Z7479,(R u65 Z29 65)⟩,⟨(R u87 Z969 87),Z4750,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1610,(R Z5289 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2614 113),(R Z6794 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R Z7654 u88 88),(R u65 Z227 65)⟩,⟨Z1110,Z4875,Z1110,Z1110⟩,⟨Z1859,Z5474,Z1859,Z1859⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6937,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z392,(R Z4126 u78 78),Z392,Z392⟩,⟨(R u26 Z1310 26),Z5014,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7173 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u45 Z625 45),Z4368,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1484,(R Z5150 u78 78),Z1484,Z1484⟩,⟨(R u109 Z2327 109),Z6298,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,(R Z7325 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R (R Z7568 u88 88) u92 92),(R u65 Z63 65)⟩,⟨Z998,Z4773,Z998,Z998⟩,⟨(R u64 Z1638 64),Z5326,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2662,(R Z6840 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z276,(R Z3980 u78 78),(R Z7688 u92 92),Z276⟩,⟨Z1139,(R Z4911 u78 78),Z1139,Z1139⟩,⟨(R u109 Z1936 109),(R Z5655 u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2921 113),(R Z6971 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R Z4168 u78 78),Z459,Z459⟩,⟨(R u26 Z1326 26),Z5046,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2214 43),Z5796,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,Z7198,Z3211,Z3211⟩⟩,⟨⟨(R Z697 u16 16),(R Z4524 u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1506,(R Z5180 u78 78),Z1506,Z1506⟩,⟨(R u49 Z2495 49),Z6442,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,Z7398,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z7589 u92 92),(R u65 Z117 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4802,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5387,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2712 113),(R Z6885 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z325 u23 23),Z4016,(R Z7737 u92 92),(R Z325 u23 23)⟩,⟨(R u87 Z1192 87),Z4941,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,(R Z5680 u102 102),Z2017,Z2017⟩,⟨(R Z2996 u90 90),(R Z6992 u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z522 43),Z4226,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1404,(R Z5079 u78 78),Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),Z5953,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3319,(R Z7236 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z811,(R Z4592 u102 102),Z811,Z811⟩,⟨(R u26 Z1531 26),Z5215,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2519 113),Z6718,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,(R (R Z7424 u88 88) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z167,Z3818,(R (R Z7633 u88 88) u92 92),Z167⟩,⟨Z1093,Z4849,Z1093,Z1093⟩,⟨Z1807,Z5448,Z1807,Z1807⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6915,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z365,Z4062,Z7782,Z365⟩,⟨(R (R Z1226 u23 23) u56 56),Z4992,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z5717 u102 102),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R u64 Z3063 64),Z7014,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4322,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1425 26),(R Z5128 u78 78),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2277 107),(R Z6062 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3378,Z7261,Z3378,Z3378⟩⟩,⟨⟨Z883,Z4682,Z883,Z883⟩,⟨Z1585,Z5262,Z1585,Z1585⟩,⟨(R u113 Z2554 113),Z6755,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3608,(R Z7445 u92 92),Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34238 ok34238)
