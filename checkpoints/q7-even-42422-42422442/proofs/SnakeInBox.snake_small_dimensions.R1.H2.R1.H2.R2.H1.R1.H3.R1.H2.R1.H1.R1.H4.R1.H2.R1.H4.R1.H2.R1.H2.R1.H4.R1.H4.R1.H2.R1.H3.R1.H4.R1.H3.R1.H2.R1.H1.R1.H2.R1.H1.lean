import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s22399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 112161729380396) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 6494001601647080685604) (lf 57729796874309) (lf 57729796874309)) (lf 7315742763)) (node (node (lf 110511187370117) (lf 1008913531397734458) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819194023) (lf 123158724870216) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297806) (lf 792726996932493354) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114389)) (node (node (lf 1243039678253408260) (lf 1008908580776837178) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076653868811560468630) (lf 6493992579054663139336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 8707800052675719594040) (lf 5973385241) (lf 5973385241)) (lf 2105473)) (node (node (lf 6510092319) (lf 9372062965723380514840) (lf 6510092319) (lf 6510092319)) (node (lf 12953575607) (lf 1153014971685486604) (lf 12953575607) (lf 12953575607)) (lf 106994141370981130044981282) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 112162400469046) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595131529) (lf 792723698397610020) (lf 128106595131529) (lf 128106595131529)) (lf 130307833233612)) (node (node (lf 13624500363) (lf 1117004870861127756) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 123159127523406) (lf 3288703017) (lf 3288703017)) (node (lf 114912858284177) (lf 8707800044979138199594) (lf 114912858284177) (lf 114912858284177)) (lf 2039929)) (node (node (lf 10268893319) (lf 13691387980) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 8707655911099364409352) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1044949469739221052) (lf 16711884953) (lf 16711884953)) (lf 141304291852480)) (node (node (lf 10773348923200854310916) (lf 7527136360068471586846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260913) (lf 114354578489356) (lf 35738356260913) (lf 35738356260913)) (lf 1876069) (lf 3195187))) (node (node (node (lf 13221666949) (lf 136352529252472) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 8265096210403906191418) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 8560172045895129923620) (lf 13758980235) (lf 13758980235)) (lf 8657952877)) (node (node (lf 113809185431691) (lf 756688309945958424) (lf 113809185431691) (lf 113809185431691)) (node (lf 12550856883) (lf 122606955347980) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 1153018270220517424) (lf 64327135043605) (lf 64327135043605)) (lf 141303956054201)) (node (node (lf 101715094446217) (lf 7379454317788934766616) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399019) (lf 9445777875628221857800) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 8707800059272789360708) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 15503646887) (lf 94569274638376) (lf 15503646887) (lf 15503646887)) (node (lf 140750441922736) (lf 1153051255569743884) (lf 140750441922736) (lf 140750441922736)) (lf 16443547813) (lf 3424585))) (node (node (node (lf 13356032135) (lf 1008913529518686238) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 8265096213702441074752) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 8560081975002093977638) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8657903665)) (node (node (lf 114910844559497) (lf 918826692624613416) (lf 114910844559497) (lf 114910844559497)) (node (lf 134152767963284) (lf 140746078969916) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777863) (lf 8707718984583891894322) (lf 1777863) (lf 1777863)) (lf 2089087)) (node (node (lf 14765211796) (lf 7822320290746845429784) (lf 14765211796) (lf 14765211796)) (node (lf 173727132655660) (lf 936838887815544844) (lf 173727132655660) (lf 173727132655660)) (node (lf 1843423) (lf 9003083094431732973676) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 57727649128485) (lf 9150512894450206359592) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 6272631656766815633428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121032777) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 136350985551916) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 8707610890496253411364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960235)) (node (node (lf 6198790635083801870468) (lf 918841539252813888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583339) (lf 139651399532616) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 8707664936990316838954) (lf 44535523156041) (lf 44535523156041)) (lf 8523817079)) (node (node (lf 10268876933) (lf 918839886764146752) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 8560027915313891016712) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 9445795916415010439224) (lf 8120901705) (lf 8120901705)) (lf 8658083937)) (node (node (lf 319523) (lf 9150341752166807830558) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 1044931877552914444) (lf 17114341567) (lf 17114341567)) (lf 1876163) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 9150593966940080570422) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 828752495416639524) (lf 128107668906121) (lf 128107668906121)) (lf 130307430383788)) (node (node (lf 9887797121270128132100) (lf 1008922877850550356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460909) (lf 9150593983432754987092) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 8707664940288851722288) (lf 123709085556881) (lf 123709085556881)) (lf 66528306077753)) (node (node (lf 10671546503) (lf 14228258900) (lf 10671546503) (lf 10671546503)) (node (lf 136901614297241) (lf 8707691939896383438856) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007643) (lf 1062977062656868412) (lf 1007643) (lf 1007643)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 9371810767442782191646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575929) (lf 134148203708428) (lf 4362575929) (lf 4362575929)) (lf 7315693637) (lf 3195197))) (node (node (node (lf 2617319431) (lf 878304192119652376) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 9371954898024021098554) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 8707800041680603316260) (lf 42336231399437) (lf 42336231399437)) (lf 7449944145)) (node (node (lf 10671497359) (lf 1008889889079164952) (lf 10671497359) (lf 10671497359)) (node (lf 8929061901273685835922) (lf 14965768204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 8560226095687728234544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302812229816)) (node (node (lf 972878684850667656) (lf 92369177608216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576115755) (lf 78069352218636) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 9445795923012080205892) (lf 6510321741) (lf 6510321741)) (lf 3293453)) (node (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 8707601871202370748430) (lf 581699) (lf 581699)) (lf 7047274535) (lf 3457357))) (node (node (node (lf 9740061028098481635332) (lf 1144021518340046878) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129753983303844) (lf 123158187999296) (lf 129753983303844) (lf 129753983303844)) (node (lf 1695823) (lf 8707691956389057855526) (lf 1695823) (lf 1695823)) (lf 13577380159482921549872)) (node (node (lf 114361021636750) (lf 11275468840) (lf 114361021636750) (lf 114361021636750)) (node (lf 93696104730989123407855638) (lf 738665108095467528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 882806686598266936) (lf 2023635) (lf 2023635)) (lf 115457138711704186097745982)) (node (node (lf 1802388) (lf 8265060162915189489688) (lf 1802388) (lf 1802388)) (node (lf 69823350956091) (lf 1153011673150554124) (lf 69823350956091) (lf 69823350956091)) (lf 1843297) (lf 3408159)) (node (node (lf 31339370061833) (lf 123156577386536) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 792714902304587796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751456828358694338600) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 9371783759039157452854) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 6789167521225479897124) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 7379454317793767399558) (lf 13087801408) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040386703) (lf 116561923440716) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 855777391849996330) (lf 6510223439) (lf 6510223439)) (lf 17114800375)) (node (node (lf 1220741) (lf 918844284810657864) (lf 1220741) (lf 1220741)) (node (lf 35737953443865) (lf 747672308961034248) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 1044939574134423612) (lf 14564368585) (lf 14564368585)) (lf 8658034753)) (node (node (lf 1368227) (lf 7084369466302363254814) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 1153018270220419084) (lf 12819325087) (lf 12819325087)) (lf 1892547) (lf 3309867))) (node (node (node (lf 4630618117) (lf 107212585435160) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 105565599039546) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 9445561718239270469668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523735119)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 12953460881) (lf 9372062998708729348180) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 8707691961886615994416) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 113643749955258445145505848)) (node (node (lf 1253401) (lf 16644178040) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 1044909887320457224) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 1071986461069115452) (lf 1810635) (lf 1810635)) (lf 3260675)) (node (node (lf 10847144904496058220550) (lf 112160789856286) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 96718788228421268288241712) (lf 1153029265336860684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 6778560549) (lf 3440961))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 9150485886046581620800) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 8781713118765142343716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449747505)) (node (node (lf 113810124955787) (lf 837756401773658142) (lf 113810124955787) (lf 113810124955787)) (node (lf 12013838485) (lf 122606552842276) (lf 12013838485) (lf 12013838485)) (node (lf 9003002017000365523092) (lf 8781695110963702595632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 1302683) (lf 7084369463003828371480) (lf 1302683) (lf 1302683)) (node (lf 105015911211163) (lf 1062930883167813644) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843421) (lf 8781713142954398154832) (lf 1843421) (lf 1843421)) (lf 3244303)) (node (node (lf 31339370061863) (lf 8265006128515753967656) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 765690006005432334) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3457359))) (node (node (node (lf 9740205152083657170950) (lf 13087604776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879669903) (lf 7600977402648716738632) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 1044926379994873894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679219)) (node (node (lf 10403094675) (lf 1008900884195442732) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1044909887320064008) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 1071957873766400056) (lf 2023623) (lf 2023623)) (lf 141304358953151)) (node (node (lf 86441664369572064459407374) (lf 9150512885654113337368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 792726996127137804) (lf 34638576148511) (lf 34638576148511)) (lf 1013431976714764496) (lf 3293473)) (node (node (lf 97318121824421) (lf 9150404810258172526636) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528711) (lf 8707691946493453205524) (lf 4899528711) (lf 4899528711)) (lf 1117020816129425608) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 9371810780636921724982) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 8560054952304818077732) (lf 128107132035269) (lf 128107132035269)) (lf 7315742797)) (node (node (lf 2885804043) (lf 1008916280780783688) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176731336846) (lf 9372062994310682837068) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858317001) (lf 1062942977796046890) (lf 114912858317001) (lf 114912858317001)) (lf 16577880247)) (node (node (lf 2080579607) (lf 13422952520) (lf 2080579607) (lf 2080579607)) (node (lf 11511308765289750265880) (lf 765686707470549000) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711950553) (lf 1044942872669356092) (lf 16711950553) (lf 16711950553)) (lf 141304358969537)) (node (node (lf 10773096719422698307588) (lf 7084387480700872769566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551833759) (lf 1098979471933243404) (lf 140200551833759) (lf 140200551833759)) (lf 1925283) (lf 3178801))) (node (node (node (lf 10000343173) (lf 107215269789760) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 109963645616186) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 1044925280483246116) (lf 5302231115) (lf 5302231115)) (lf 17114718439)) (node (node (lf 1216014782356905994) (lf 1144050657881211000) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 864788446778294416) (lf 139653010145376) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728707) (lf 1044931877553012784) (lf 1728707) (lf 1728707)) (lf 141303956283625)) (node (node (lf 3825410057) (lf 9150296712871999160344) (lf 3825410057) (lf 3825410057)) (node (lf 136901614182553) (lf 1152996279987961864) (lf 136901614182553) (lf 136901614182553)) (node (lf 1826971) (lf 1153055653616320572) (lf 1826971) (lf 1826971)) (lf 3178761)) (node (node (lf 11342766215) (lf 123155906297886) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 1099005860212703244) (lf 141300197695665) (lf 141300197695665)) (lf 16443613413) (lf 3342661))) (node (node (node (lf 10134610055) (lf 864780749256523806) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 112163071557696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960662733) (lf 9445831934216913190948) (lf 130306960662733) (lf 130306960662733)) (lf 8657936465)) (node (node (lf 13892837519) (lf 1116979578671136798) (lf 13892837519) (lf 13892837519)) (node (lf 16443187349) (lf 116010288382000) (lf 16443187349) (lf 16443187349)) (node (lf 581655) (lf 9445795912016963928112) (lf 581655) (lf 581655)) (lf 17114816699)) (node (node (lf 10671579283) (lf 102264782405656) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 828752495148040204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 9445795942803289505896) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 57728185999399) (lf 8265042157312772997160) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 1044913185855340558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15503777959) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 1008913531129298998) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040468647) (lf 8265069196502723313736) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967755) (lf 8560226090190170095654) (lf 131405666967755) (lf 131405666967755)) (lf 66528306159701)) (node (node (lf 1220629) (lf 1008906381753581622) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 6272559592575707807752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 8707718987882426777656) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 999903581552427150) (lf 116558433779736) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405495) (lf 936842186350477324) (lf 106115691405495) (lf 106115691405495)) (lf 843877) (lf 3260709)) (node (node (lf 101716168335497) (lf 105564659515436) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 1153002877057728532) (lf 13893165191) (lf 13893165191)) (lf 1117020816129196200) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 128104984289445) (lf 113261241024556) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 6789149506826970382372) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491)) (node (node (lf 92919001391241) (lf 1116999922454822970) (lf 92919001391241) (lf 92919001391241)) (node (lf 11476983951) (lf 9371954905720602493000) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 8560081977201117233194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443547861)) (node (node (lf 10268876947) (lf 1116994971833925690) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 6789140484234552836104) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 8707908139066776682552) (lf 6510288969) (lf 6510288969)) (lf 8658083961)) (node (node (lf 6510092313) (lf 139648178307096) (lf 6510092313) (lf 6510092313)) (node (lf 106115691372703) (lf 828759092217905164) (lf 106115691372703) (lf 106115691372703)) (lf 1892581) (lf 3227943))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383522) (lf 9150512902146787754038) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668971721) (lf 8560081973902582349860) (lf 128107668971721) (lf 128107668971721)) (lf 130307833233580)) (node (node (lf 909820593553129611) (lf 13691543628) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362477613) (lf 136353267253326) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573265) (lf 8707908131370195288106) (lf 123709085573265) (lf 123709085573265)) (lf 70926621139049)) (node (node (lf 12282175639) (lf 1008919575893114958) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 801715504489578504) (lf 106115288719513) (lf 106115288719513)) (node (lf 9150593986187708924056) (lf 1062963868517138492) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 141304291655872)) (node (node (lf 11611218085) (lf 7600923336363444011038) (lf 11611218085) (lf 11611218085)) (node (lf 35738356228145) (lf 127550328635404) (lf 35738356228145) (lf 35738356228145)) (lf 7852597349) (lf 3359031))) (node (node (node (lf 13221798021) (lf 1179715) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9150539925943575281722) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 8707745998485074772004) (lf 15772278987) (lf 15772278987)) (lf 7449976913)) (node (node (lf 87420906365063) (lf 837753103238774808) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282388627) (lf 116010288283660) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 8560172052492199690288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136904835801273)) (node (node (lf 119309428007049) (lf 7600815246673852039192) (lf 119309428007049) (lf 119309428007049)) (node (lf 33539064487979) (lf 9445795890026731372552) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 8707908145663846449220) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 15503515783) (lf 7084369471799921393704) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119024) (lf 1153052355081388044) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15369543845) (lf 3457353))) (node (node (node (lf 7305658333200028598407) (lf 1116999920575774750) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96768634470564) (lf 9150539929242110165056) (lf 96768634470564) (lf 96768634470564)) (node (lf 1062970472298815690) (lf 8707655927592038826022) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 7047094321)) (node (node (lf 96766755192968) (lf 927833891879370792) (lf 96766755192968) (lf 96766755192968)) (node (lf 31339772796967) (lf 140751649374268) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 8560226096787239862322) (lf 2023641) (lf 2023641)) (lf 70927023726655)) (node (node (lf 14765211796) (lf 8265042148516679974936) (lf 14765211796) (lf 14765211796)) (node (lf 1564735) (lf 1044925280483049484) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 9445831973799331790956) (lf 1827023) (lf 1827023)) (lf 3473689)) (node (node (lf 31338833158153) (lf 113260972589096) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 738671706776043540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121032745) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 139649520484396) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135164195684672269221896) (lf 8781397866791225835556) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846266603)) (node (node (lf 7379382255801213173892) (lf 1008911880586788928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040419471) (lf 8265069198701746569292) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 828755793951522858) (lf 53331750412365) (lf 53331750412365)) (lf 8121147447)) (node (node (lf 1253525) (lf 1008911879311720512) (lf 1253525) (lf 1253525)) (node (lf 31339772715033) (lf 8707601867903835865096) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 9445804923614265196600) (lf 5973286937) (lf 5973286937)) (lf 8658083905)) (node (node (lf 352291) (lf 92369580261406) (lf 352291) (lf 352291)) (node (lf 140200686117023) (lf 1062946276330831884) (lf 140200686117023) (lf 140200686117023)) (lf 1876131) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 123157516910646) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 8560118002699601379364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1957999)) (node (node (lf 1207006484530044938) (lf 14228676692) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 828759092486406192) (lf 123709085524113) (lf 123709085524113)) (lf 70926621024313)) (node (node (lf 12282224791) (lf 1117015862554853472) (lf 12282224791) (lf 12282224791)) (node (lf 12953526441) (lf 855758700152324104) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 1071984262045827132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195139)) (node (node (lf 1368103) (lf 9150485867354883948574) (lf 1368103) (lf 1368103)) (node (lf 4362575921) (lf 140746078781452) (lf 4362575921) (lf 4362575921)) (lf 7315693605) (lf 3309885))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 7527172407557188288576) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 8707908128071660404772) (lf 44535388872717) (lf 44535388872717)) (lf 7449944113)) (node (node (lf 113810124972175) (lf 1116976280136253464) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416606373) (lf 950356289404665892) (lf 12416606373) (lf 12416606373)) (node (lf 8117540287063797563540) (lf 8707800048277673082928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9187586568371679461560)) (node (node (lf 972878684850651272) (lf 8264916047727113371672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638576050203) (lf 1062927584632881164) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 9445831951809099235396) (lf 6241820749) (lf 6241820749)) (lf 3326221)) (node (node (lf 31338833174565) (lf 8264979106917989695528) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 9445471634152094990350) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 3359055))) (node (node (node (lf 9740205143286557491204) (lf 900827139132686376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129754184655012) (lf 9371954901322555981888) (lf 129754184655012) (lf 129754184655012)) (node (lf 61028331806735) (lf 855775192826740774) (lf 61028331806735) (lf 61028331806735)) (lf 13577380159482921353264)) (node (node (lf 114361021636744) (lf 1144006673993547816) (lf 114361021636744) (lf 114361021636744)) (node (lf 93696104703966975552176150) (lf 792708304429219848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728663) (lf 936849882932019256) (lf 1728663) (lf 1728663)) (lf 115457138711701987074490430)) (node (node (lf 1302559) (lf 9150503878454858579992) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 91263491948556) (lf 35738356211743) (lf 35738356211743)) (lf 106390194929471084095537232) (lf 3440927)) (node (node (lf 57728186064937) (lf 136350717116456) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8560081965106489327636) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 8265006136212335362102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 765702100633337892) (lf 128107132035271) (lf 128107132035271)) (lf 15772246187)) (node (node (lf 7379454317793767399556) (lf 1144021520621748288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040583311) (lf 123158993305676) (lf 16040583311) (lf 16040583311)) (node (lf 5436448841) (lf 882798990016872490) (lf 5436448841) (lf 5436448841)) (lf 16712130791)) (node (node (lf 14295408773) (lf 927851484065415240) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023593) (lf 8560036922513145774088) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 1062953972912341052) (lf 16711885013) (lf 16711885013)) (lf 70926620958785)) (node (node (lf 1400995) (lf 9150404802561591132190) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 101159096745996) (lf 17114325179) (lf 17114325179)) (lf 1892515) (lf 3326251))) (node (node (node (lf 2483200005) (lf 107212988088350) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 9371810782835944980538) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 855774093315112996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13503584176538450182222)) (node (node (lf 1215988393071165446) (lf 1144037461594194016) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 97318390276241) (lf 139652204838996) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229187940496) (lf 9445561724836340236336) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 113643749955257345633878072)) (node (node (lf 1677893641) (lf 1144050654458658936) (lf 1677893641) (lf 1677893641)) (node (lf 16711622825) (lf 1062924286098374664) (lf 16711622825) (lf 16711622825)) (node (lf 2056413) (lf 1099008059235991612) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 8265069173412979130398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 1062963868517138444) (lf 106115691389105) (lf 106115691389105)) (lf 15906709733) (lf 3178821))) (node (node (node (lf 10134560903) (lf 1116999920173121560) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 109964048269376) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323595) (lf 9003074047650059616292) (lf 130306155323595) (lf 130306155323595)) (lf 8657936489)) (node (node (lf 13892706443) (lf 864777999537930270) (lf 13892706443) (lf 13892706443)) (node (lf 16443138213) (lf 1153037514090479652) (lf 16443138213) (lf 16443138213)) (node (lf 729159) (lf 9445777897618454413360) (lf 729159) (lf 729159)) (lf 8523833403)) (node (node (lf 1269907) (lf 8264961083723387158552) (lf 1269907) (lf 1269907)) (node (lf 138001528610987) (lf 747687700647411724) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 9445795929609149972560) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 26940786663433) (lf 9150449844055423057960) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 8707655914397899292686) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3375445))) (node (node (node (lf 9740205152083657170948) (lf 11544059948) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040468651) (lf 8265060189303468556360) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 1062940778772791334) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577896691)) (node (node (lf 12013707411) (lf 1116987275252531244) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1062924286097981448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 1098979471933276216) (lf 1630359) (lf 1630359)) (lf 141304358887615)) (node (node (lf 999886538786652302) (lf 113259898847256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705591) (lf 828755793682972684) (lf 69823216705591) (lf 69823216705591)) (lf 1153045214564942040) (lf 3178789)) (node (node (lf 92919941079177) (lf 100067101294636) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 882786895388966932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1117020816129425576) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123400) (lf 8265042165009354391606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 8707628904894762926116) (lf 114912455598217) (lf 114912455598217)) (lf 7315497005)) (node (node (lf 10403045515) (lf 1117002671837872200) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176328683662) (lf 139651667968076) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573325) (lf 1071950177185005610) (lf 123709085573325) (lf 123709085573325)) (lf 17114783975)) (node (node (lf 3691192343) (lf 927853683088670796) (lf 3691192343) (lf 3691192343)) (node (lf 12953526455) (lf 8560054936911655288840) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 1062957271447273532) (lf 15101272217) (lf 15101272217)) (lf 141304358772929)) (node (node (lf 10773348923201055662114) (lf 102265185058846) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325151) (lf 1153022668266995724) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 3244337))) (node (node (node (lf 11074084997) (lf 109964250185800) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 9150503897146556252218) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181279307) (lf 1062939679261163556) (lf 7181279307) (lf 7181279307)) (lf 17114718415)) (node (node (lf 1216014782356905990) (lf 17046986878) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1062946276330930224) (lf 1990867) (lf 1990867)) (lf 136905641238713)) (node (node (lf 84628054252196339615170568) (lf 86871619387416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9150449853405433495704) (lf 8560172030501967134728) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2056403) (lf 8560226103384309628990) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 15503532199) (lf 136350046027806) (lf 15503532199) (lf 15503532199)) (node (lf 106115624272048) (lf 1153049056546455564) (lf 106115624272048) (lf 106115624272048)) (lf 15906676933) (lf 3342663))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 8265069192104676802624) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 765703200144965670) (lf 130306960629957) (lf 130306960629957)) (lf 8657936433)) (node (node (lf 97316511015049) (lf 10604380190) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443023509) (lf 122607358148656) (lf 16443023509) (lf 16443023509)) (node (lf 974871) (lf 9445831940813982957616) (lf 974871) (lf 974871)) (lf 16846315707)) (node (node (lf 10671579275) (lf 7527136356769936703512) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998013082) (lf 90163980304396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 9003083092232709718120) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 57727112241161) (lf 109962437656616) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1062927584633257998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9076870068535266164902) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 878307492936286266) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243151) (lf 113263120072776) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967695) (lf 8707800042780114944038) (lf 131405666967695) (lf 131405666967695)) (lf 136905641320661)) (node (node (lf 46730922074131) (lf 1116992772810670134) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 666607515668217864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 7674728341350577111096) (lf 6510288981) (lf 6510288981)) (lf 9445881521099197104318)) (node (node (lf 8191210140077751713934) (lf 9150593950447406153752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 1044928579017981964) (lf 12953575611) (lf 12953575611)) (lf 876645) (lf 3309861)) (node (node (lf 128105521160359) (lf 8265042159511796252716) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 8707745989688981749780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117020815994978472) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 116559775957036) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 747687702123823140) (lf 57729259970569) (lf 57729259970569)) (lf 8255266859)) (node (node (lf 110511187435657) (lf 13087752250) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419495) (lf 136352864600136) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092016033906830) (lf 8707655929791062081578) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1117027414004498644)) (node (node (lf 1220755) (lf 12483428410) (lf 1220755) (lf 1220755)) (node (lf 35737953558569) (lf 738665109706276872) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 8781695115361749106744) (lf 8120967257) (lf 8120967257)) (lf 70927023808609)) (node (node (lf 158336117375000) (lf 7084306415907579953182) (lf 158336117375000) (lf 158336117375000)) (node (lf 140200686117047) (lf 96761050169356) (lf 140200686117047) (lf 140200686117047)) (lf 1925349) (lf 3260711))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 9150539923744552026166) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119311039013001) (lf 8707655926492527198244) (lf 119311039013001) (lf 119311039013001)) (lf 1067481769849749676)) (node (node (lf 1206988890263601156) (lf 13691805772) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362477609) (lf 9372062995410194464846) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 9445777894319919530026) (lf 123709085556937) (lf 123709085556937)) (lf 70926621122665)) (node (node (lf 10671546515) (lf 1117005966950203470) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 828737102253850632) (lf 136902151184567) (lf 136902151184567)) (node (lf 680011) (lf 1071971067906097212) (lf 680011) (lf 680011)) (lf 141303889002688)) (node (node (lf 95119098552453) (lf 7822284265248361283614) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592313) (lf 129749620326412) (lf 4362592313) (lf 4362592313)) (lf 7047258181) (lf 3424567))) (node (node (node (lf 1105927) (lf 1597584) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 116560715481146) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 9445615761434799013924) (lf 13893197963) (lf 13893197963)) (lf 7449976881)) (node (node (lf 9731956871) (lf 864774701003046936) (lf 9731956871) (lf 9731956871)) (node (lf 16308953267) (lf 122607358050316) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 8707746005082144538672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445854497302812360920)) (node (node (lf 828746454143238280) (lf 8264898033328603856920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064487963) (lf 9445804897225986129928) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956932425629850) (lf 8781695121958818873412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 8486322021408760414342) (lf 8264961092519480180776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441873584) (lf 1153055653616320524) (lf 140750441873584) (lf 140750441873584)) (lf 7449944167) (lf 3375437))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 116561118134336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472097464516) (lf 828753594928267302) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8657707057)) (node (node (lf 114358941237384) (lf 1008898685172187176) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638441930791) (lf 140746079068220) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 9445777898717966041138) (lf 1777815) (lf 1777815)) (lf 115457138711704186634747998)) (node (node (lf 1802394) (lf 9150485864056349065240) (lf 1802394) (lf 1802394)) (node (lf 35738356244535) (lf 1062939679260966924) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 9445831974898843418734) (lf 2089183) (lf 2089183)) (lf 3490073)) (node (node (lf 57728185999397) (lf 8265096200508301541416) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 6789167512429386874900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047028777) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 128105521225897) (lf 7084387493895012302902) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877768) (lf 9445480653445977653284) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091)) (node (node (lf 7379454313395251101828) (lf 1008913531800387648) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819161231) (lf 9150512914241415659596) (lf 12819161231) (lf 12819161231)) (node (lf 5436465229) (lf 8560118005998136262698) (lf 5436465229) (lf 5436465229)) (lf 8523800631)) (node (node (lf 14295441557) (lf 12886081600) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136297) (lf 6494001586253917896712) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 882809985133166652) (lf 8120901657) (lf 8120901657)) (lf 70927023611969)) (node (node (lf 417827) (lf 94568603549726) (lf 417827) (lf 417827)) (node (lf 12819325111) (lf 1071953475719790604) (lf 12819325111) (lf 12819325111)) (lf 1925351) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 9371954895824997842998) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 8707691955289546227748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523735147)) (node (node (lf 9887797121270128132100) (lf 1117015865977405536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460905) (lf 9371954912317672259668) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322191048) (lf 7010591507102250238000) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 113643749955258445950943320)) (node (node (lf 12282159239) (lf 15033565280) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 882780298319200264) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1099005860212703292) (lf 1827037) (lf 1827037)) (lf 3227907)) (node (node (lf 10846928731713944436742) (lf 109961766567966) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8657575997) (lf 1062953972912341004) (lf 8657575997) (lf 8657575997)) (lf 7852564549) (lf 3350935))) (node (node (node (lf 4764852231) (lf 900827138058944536) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 7600959383852160712768) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162573) (lf 9003056033251550101540) (lf 59928820162573) (lf 59928820162573)) (lf 8657952849)) (node (node (lf 13892722831) (lf 10201727000) (lf 13892722831) (lf 13892722831)) (node (lf 12416606357) (lf 1004399484933111844) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406036) (lf 8781587024572645507120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445854497302006923448)) (node (node (lf 1269787) (lf 9150359763266782461976) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 792714901499052044) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 8707908152260916215888) (lf 15101305045) (lf 15101305045)) (lf 3162383)) (node (node (lf 22542605918217) (lf 9150422822457658785832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 747675607495917582) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3408207))) (node (node (node (lf 9740205152082650513412) (lf 1116999921246863400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879669927) (lf 136352327729216) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556239) (lf 882796790993616934) (lf 61028197556239) (lf 61028197556239)) (lf 13577380159482652917808)) (node (node (lf 3422724115) (lf 900814493138354220) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 74770817318920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 1044936275599523896) (lf 1827015) (lf 1827015)) (lf 115457101795695841518534718)) (node (node (lf 2080563215) (lf 112160387203096) (lf 2080563215) (lf 2080563215)) (node (lf 69823350956087) (lf 1062940778772611084) (lf 69823350956087) (lf 69823350956087)) (lf 141302345441489) (lf 3490079)) (node (node (lf 57727649128457) (lf 9372062974519473537064) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 8707655917696434176020) (lf 5302198343) (lf 5302198343)) (lf 136904835899561) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 9150449851752004452406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 7010528450110397169700) (lf 114912455614601) (lf 114912455614601)) (lf 9224444023324234301610)) (node (node (lf 1006739467) (lf 918844288233209928) (lf 1006739467) (lf 1006739467)) (node (lf 855780697633505422) (lf 9371954907919625748556) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223437) (lf 936842186350624810) (lf 6510223437) (lf 6510223437)) (lf 16712130743)) (node (node (lf 1745045) (lf 1008916277358231624) (lf 1745045) (lf 1745045)) (node (lf 66524816023577) (lf 8707610875103090622472) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 1153025966801928252) (lf 14564368537) (lf 14564368537)) (lf 8657838145)) (node (node (lf 1466531) (lf 100066161770526) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 1044936275599491084) (lf 12819292319) (lf 12819292319)) (lf 1990891) (lf 3391789))) (node (node (node (lf 4630683653) (lf 107213659177000) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 8265042167208377647162) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 882795691481989156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114718443)) (node (node (lf 9961593097067773902854) (lf 1144037463741677664) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751766673) (lf 136354475212896) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 882802288551755824) (lf 696403) (lf 696403)) (lf 141303956300009)) (node (node (lf 3825410069) (lf 17046831230) (lf 3825410069) (lf 3825410069)) (node (lf 136902151184553) (lf 1071931485487333384) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810587) (lf 1153051255569743932) (lf 1810587) (lf 1810587)) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 113260301500446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744825) (lf 1153035862406725644) (lf 141300197744825) (lf 141300197744825)) (lf 15638241477) (lf 3195205))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 8265060184905422045248) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 9445795905419894161444) (lf 130305886871749) (lf 130305886871749)) (lf 7315726417)) (node (node (lf 10671480967) (lf 954849992085504030) (lf 10671480967) (lf 10671480967)) (node (lf 12416491669) (lf 1004399485335765034) (lf 12416491669) (lf 12416491669)) (node (lf 974937) (lf 8781713125362212110384) (lf 974937) (lf 974937)) (lf 17114816755)) (node (node (lf 1269899) (lf 9150404799263056248856) (lf 1269899) (lf 1269899)) (node (lf 855786745484361882) (lf 765702099425329164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 8781713156148537688168) (lf 1810645) (lf 1810645)) (lf 3178773)) (node (node (lf 57727649128487) (lf 105564391079976) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926090784102505085681668) (lf 9445525677347623534606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577847527) (lf 3391829))) (node (node (node (lf 84122371432583) (lf 13087637548) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819243175) (lf 9150503904843137646664) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1071947978161750054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9224480056519836713138)) (node (node (lf 10403111059) (lf 11543904300) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1152996279987568648) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1153022668267028536) (lf 2023575) (lf 2023575)) (lf 140204578824383)) (node (node (lf 999903581552459926) (lf 8265096191712208519192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705567) (lf 93462515236876) (lf 69823216705567) (lf 69823216705567)) (lf 1153045214564942032) (lf 3195173)) (node (node (lf 128104447402149) (lf 8264979109117012951084) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 1044916484390223892) (lf 13893181639) (lf 13893181639)) (lf 1049465172316979368) (lf 3490145)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 8781415881189735350308) (lf 128107668906181) (lf 128107668906181)) (lf 130307900154029)) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9150539936938691559502) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 1153014971685634090) (lf 114912858316945) (lf 114912858316945)) (lf 17114783927)) (node (node (lf 3691241495) (lf 1008918476381487180) (lf 3691241495) (lf 3691241495)) (node (lf 12416639145) (lf 792708305234821128) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 1071964470836232252) (lf 16711885001) (lf 16711885001)) (lf 141303956119745)) (node (node (lf 88255274378863047984037892) (lf 9371783745845017919518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751548574) (lf 104457765879820) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1597603) (lf 3309873))) (node (node (node (lf 13221568645) (lf 123158389719136) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 112162668904506) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1071946878650122276) (lf 13893214411) (lf 13893214411)) (lf 1144045712696983758)) (node (node (lf 9961593097067773902854) (lf 17047249022) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11289920815357227327522) (lf 116009482878988) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728659) (lf 1071953475719888944) (lf 1728659) (lf 1728659)) (lf 141303956185305)) (node (node (lf 84122774184073) (lf 6715371531134182948888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8560226073697495678984) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 9445777905315035807806) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 100616656707719) (lf 139648580960286) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231119024) (lf 1071986461069115404) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676901) (lf 3375433))) (node (node (node (lf 13355835527) (lf 900827138461597726) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577771) (lf 9150512907644345892928) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 8707628905994274553894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315529777)) (node (node (lf 114908697059465) (lf 1144001176435408926) (lf 114908697059465) (lf 114908697059465)) (node (lf 134152768077988) (lf 129756532932668) (lf 134152768077988) (lf 134152768077988)) (node (lf 103367511432038938879508502) (lf 1062947375842558002) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846250171)) (node (node (lf 12550660251) (lf 9150449835259330035736) (lf 12550660251) (lf 12550660251)) (node (lf 1126002723126591642) (lf 855774093314916364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1040479) (lf 9445804950002544263272) (lf 1040479) (lf 1040479)) (lf 3375385)) (node (node (lf 31339370061861) (lf 9150503887250951602216) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907840344261) (lf 1152999578522845198) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 918841538850160698) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583345) (lf 9150539933640156676168) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297862) (lf 9445777892120896274470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712114419)) (node (node (lf 1243006692703223812) (lf 12214992950) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 8707529810309797806088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8560172056890246201400) (lf 5973385289) (lf 5973385289)) (lf 9445881518900173848766)) (node (node (lf 4362330137) (lf 123155503644696) (lf 4362330137) (lf 4362330137)) (node (lf 106115691405471) (lf 1062942977795899404) (lf 106115691405471) (lf 106115691405471)) (lf 876647) (lf 3326245)) (node (node (lf 128104447402121) (lf 9150485875051465343020) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 9445777882225291624468) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 3342691))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 123156845821996) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 8560036937906308562980) (lf 57729796874249) (lf 57729796874249)) (lf 109412288176133265261412394)) (node (node (lf 110512261177481) (lf 1144021520219095098) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819193999) (lf 9372062992111659581512) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 9445525692740786323498) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 14295408787) (lf 1144016569598197818) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558553) (lf 7231862342004387381256) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 9445777902016500924472) (lf 6510288921) (lf 6510288921)) (lf 70927023808577)) (node (node (lf 303139) (lf 7379454321087469649950) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 882802288551657484) (lf 12953575583) (lf 12953575583)) (lf 1990885) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 116560447045686) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035209) (lf 9445525689442251440164) (lf 128107132035209) (lf 128107132035209)) (lf 130307833036972)) (node (node (lf 1207006482449645572) (lf 13826023502) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1369129474381414440) (lf 139651802185806) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912724066449) (lf 9445795908718429044778) (lf 114912724066449) (lf 114912724066449)) (lf 70926621122617)) (node (node (lf 12282159251) (lf 13825605710) (lf 12282159251) (lf 12282159251)) (node (lf 101717107875993) (lf 8560117987306438590472) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007691) (lf 1153035862406725692) (lf 1007691) (lf 1007691)) (lf 3162371)) (node (node (lf 15369347237) (lf 105563719991326) (lf 15369347237) (lf 15369347237)) (node (lf 4362592305) (lf 130849266171916) (lf 4362592305) (lf 4362592305)) (lf 7047258149) (lf 3277113))) (node (node (node (lf 1006706695) (lf 139651064135806) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8560226089090658467876) (lf 1679437) (lf 1679437)) (lf 8657952873)) (node (node (lf 113809185431687) (lf 954846693550620696) (lf 113809185431687) (lf 113809185431687)) (node (lf 16308986035) (lf 14160461836) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 9445615768031868780592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812360888)) (node (node (lf 972878684850667668) (lf 9150341748868272947224) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 67624059232307) (lf 738668406630367244) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321749) (lf 9445777908613570691140) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 738668408241160206) (lf 565315) (lf 565315)) (lf 7047274567) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 13087522846) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754184655018) (lf 9150593972437638709312) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472298815684) (lf 8560118003799113007142) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 13577380159482921549904)) (node (node (lf 936845489248256136) (lf 1116985076229275688) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638307680295) (lf 140752454680636) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 9445795913116475555890) (lf 1728711) (lf 1728711)) (lf 115457138711704186634616894)) (node (node (lf 14765211796) (lf 109961363914776) (lf 14765211796) (lf 14765211796)) (node (lf 35738356244511) (lf 1071946878649925644) (lf 35738356244511) (lf 35738356244511)) (lf 1826975) (lf 3359007)) (node (node (lf 57727112224777) (lf 116559507521576) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 765693304540315668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500509225) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 8264979114614571089974) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 6494019616045590200356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059)) (node (node (lf 7379454317793297612932) (lf 12886237248) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583335) (lf 113263388508236) (lf 16040583335) (lf 16040583335)) (node (lf 5436465225) (lf 8707691958588081111082) (lf 5436465225) (lf 5436465225)) (lf 16712130803)) (node (node (lf 10268876933) (lf 1144019868133081152) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 6789149491433807593480) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272277) (lf 936853181466918972) (lf 15101272277) (lf 15101272277)) (lf 8658034785)) (node (node (lf 1351843) (lf 6863008537417445982238) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 1098975073886666764) (lf 105015911309471) (lf 105015911309471)) (lf 1990887) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9002839860469435924516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960527)) (node (node (lf 1207006484530044932) (lf 15033720928) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11879653521) (lf 136353669906516) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229322190992) (lf 7231952435987167510576) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 113643749955258445950812216)) (node (node (lf 6715326495144419672198) (lf 1144037460319125600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711688377) (lf 936823494652952584) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 1153049056546455612) (lf 1810643) (lf 1810643)) (lf 3252619)) (node (node (lf 10847144912192706764834) (lf 9150503881753393463326) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362543153) (lf 1062957271447273484) (lf 4362543153) (lf 4362543153)) (lf 7852564517) (lf 3375425))) (node (node (node (lf 4765048839) (lf 1008895936929988632) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 8265042170506912530496) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 9445777891021384646692) (lf 59928551661581) (lf 59928551661581)) (lf 8657952817)) (node (node (lf 10671480971) (lf 756691608480841758) (lf 10671480971) (lf 10671480971)) (node (lf 16443187379) (lf 116009483075620) (lf 16443187379) (lf 16443187379)) (node (lf 9002984002601856041108) (lf 8707908134668730171440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445854496202495295672)) (node (node (lf 3959676955) (lf 94568200896536) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610995) (lf 81367887151116) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101305037) (lf 8781695128555888640080) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 57727112241189) (lf 7527136365566029725736) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 9445480641351349747726) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 3440975))) (node (node (node (lf 79791760605869319544422404) (lf 11275624488) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819243179) (lf 139650862661696) (lf 12819243179) (lf 12819243179)) (node (lf 61028197523471) (lf 936839987327369254) (lf 61028197523471) (lf 61028197523471)) (lf 13577380158383141290032)) (node (node (lf 10134659219) (lf 927836090902626348) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 882780298318807048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 1062950674377441336) (lf 1826967) (lf 1826967)) (lf 141304358953199)) (node (node (lf 4228112399) (lf 8265069170114444247064) (lf 4228112399) (lf 4228112399)) (node (lf 69823350956063) (lf 1153012772662198284) (lf 69823350956063) (lf 69823350956063)) (lf 9445746397716005191888) (lf 3211553)) (node (node (lf 57728185999369) (lf 139649252048936) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912811079) (lf 828743699323617300) (lf 6912811079) (lf 6912811079)) (lf 136904835670185) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 8560081976655523119240) (lf 105565330604086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 7674611236765148987428) (lf 128106595147913) (lf 128106595147913)) (lf 1941613)) (node (node (lf 2885787659) (lf 1008916278633300040) (lf 2885787659) (lf 2885787659)) (node (lf 1071953479747289230) (lf 136353133035596) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510223433) (lf 1044928579018129450) (lf 6510223433) (lf 6510223433)) (lf 17114783987)) (node (node (lf 1237015) (lf 1117002668415320136) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 6789167505832317108232) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 936856480001851452) (lf 15101272265) (lf 15101272265)) (lf 141304358969569)) (node (node (lf 1351717) (lf 9371765731446508404766) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 1062950674377408524) (lf 17114325175) (lf 17114325175)) (lf 1925315) (lf 3506477))) (node (node (node (lf 4630814725) (lf 107214598701110) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 9150485882748046737466) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 936838887815741476) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 1216014781350232070) (lf 16644595832) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 106114751733905) (lf 9372063005305799114848) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 936845484885508144) (lf 1745107) (lf 1745107)) (lf 136905775456441)) (node (node (lf 31337759285257) (lf 7084261376612771282968) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184537) (lf 1098953083654209544) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056415) (lf 1153052355081388092) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 12282306727) (lf 116558836432926) (lf 12282306727) (lf 12282306727)) (node (lf 141300197744817) (lf 1062977062656868364) (lf 141300197744817) (lf 141300197744817)) (lf 15638241445) (lf 3227973))) (node (node (node (lf 13355786375) (lf 1144021517937393688) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 9150503900445091135552) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 9445804912619148918820) (lf 130306155323589) (lf 130306155323589)) (lf 7315726385)) (node (node (lf 13892706439) (lf 1008893187614048286) (lf 13892706439) (lf 13892706439)) (node (lf 16443187365) (lf 122606955495466) (lf 16443187365) (lf 16443187365)) (node (lf 974919) (lf 9003074054247129382960) (lf 974919) (lf 974919)) (lf 17114816747)) (node (node (lf 1532059) (lf 100065759117336) (lf 1532059) (lf 1532059)) (node (lf 1126004372998078634) (lf 792723697592205324) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810637) (lf 9003074085033454960744) (lf 1810637) (lf 1810637)) (lf 3227925)) (node (node (lf 31338833174537) (lf 7527172394363048755240) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 882783596854083598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 878307492667850806) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879637135) (lf 112163608428616) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 1153012772662378534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 864791193677463606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 639585917903945736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 8560145035292481929272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9445881521099734106334)) (node (node (lf 999903581552459918) (lf 9150539907251877609496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672799) (lf 855777391849848844) (lf 69823216672799) (lf 69823216672799)) (lf 1153045214564909264) (lf 3227941)) (node (node (lf 128104984289447) (lf 102266124582956) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 1062930883168141332) (lf 13490512007) (lf 13490512007)) (lf 9150634525732254580904) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 9150503894947532996662) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 9445498667844487168036) (lf 119310502109321) (lf 119310502109321)) (lf 130307497500845)) (node (node (lf 11476885643) (lf 1008918479804039244) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605737) (lf 116562057658446) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 8707718980185845383210) (lf 123709085573321) (lf 123709085573321)) (lf 9372063017957968363702)) (node (node (lf 10671562903) (lf 1117004867438575692) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 8560081958509419560968) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1153029265336860732) (lf 14564270233) (lf 14564270233)) (lf 141304291852512)) (node (node (lf 10773348921001831055364) (lf 7379562407478526738462) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 107756703416332) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3162419))) (node (node (node (lf 11074183301) (lf 136350381768824) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 8265069188806141919290) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 1153011673150750756) (lf 15772262603) (lf 15772262603)) (lf 7449976937)) (node (node (lf 9731956875) (lf 711652313672171544) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 122606552645644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 1098975073886765104) (lf 1744981) (lf 1744981)) (lf 141303956185273)) (node (node (lf 101715094462601) (lf 7084306412609045069848) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638710399027) (lf 8781695088973470040072) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 8560226106682844512324) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 12282290311) (lf 9150359772062875484200) (lf 12282290311) (lf 12282290311)) (node (lf 140750441922744) (lf 1099008059235991564) (lf 140750441922744) (lf 140750441922744)) (lf 16443547845) (lf 3408201))) (node (node (node (lf 11208417415) (lf 918841536971112478) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 990906280989769924) (lf 792724797909237798) (lf 990906280989769924) (lf 990906280989769924)) (lf 8657903697)) (node (node (lf 114910844559503) (lf 900812294115098664) (lf 114910844559503) (lf 114910844559503)) (node (lf 134152768077972) (lf 129757338239036) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777875) (lf 1153019369732145202) (lf 1777875) (lf 1777875)) (lf 1144052310303654074)) (node (node (lf 1261716) (lf 105563317338136) (lf 1261716) (lf 1261716)) (node (lf 35738222026797) (lf 882795691481792524) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 9445831971600308535400) (lf 778271) (lf 778271)) (lf 3408153)) (node (node (lf 26940786647049) (lf 112161460944936) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 9445804900524521013262) (lf 112713432342661) (lf 112713432342661)) (lf 8121032807) (lf 3424599))) (node (node (node (lf 110510650499205) (lf 1008908582051905594) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040468623) (lf 116561655005256) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 9445795906519405789222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114405)) (node (node (lf 1243039678052057092) (lf 864793392700719162) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 6125057697579801018376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 8707746009480191049784) (lf 8120901717) (lf 8120901717)) (lf 9408965512754617893054)) (node (node (lf 6509813785) (lf 136349643374616) (lf 6509813785) (lf 6509813785)) (node (lf 140200686117051) (lf 1071950177184858124) (lf 140200686117051) (lf 140200686117051)) (lf 942183) (lf 3162407)) (node (node (lf 101716705222821) (lf 109962706092076) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 9445795896623801139220) (lf 40136939708425) (lf 40136939708425)) (lf 7449976939) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p22399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ca281c5590a05377e0a8811f02e91bae2ae86ea9b9b15946e647a58ac21e926e8c3291bbd0f6e01a83da9b6f062c6db40c38ace030a36dc5670db50d5e2b2835687c30f2c1f043e787960f9a07bc4bd01ed06a60c781a8838b06440e245758ac215d22b8c5610ae115be2b0856e89a312dc26844cb896e132a267c4b7099d0f8e1e583e287cb0f2c1f2447f8ac611fa2bbc5610aed0fee1e683fa845b064c11644818ac6120223ec56308f9120e2b18482890b158c24246ff8aca1bfa37bc5650ded1bee2b286fa8593065416441798ace05e20b9c56702e505d62b381748df3159437c46fd8aca1bf234bc5171ba119d634b86748c27064c309414b8a2e052a723c5510ae7158428b857296bf1c046eb43958ace04ac1ca8b5e9c8b378c3634e4382a204ac1ca817b8ace05ea720c56716bd13362898555096e04542664e3f8a66058a71ec55702c1133634084cc9c7703240ae839102ef159c0bb4e3982a238da6e6c69b1b9938de2aa81649c67105c27b4dd18ac238ca3e3cdd10f8d38d62db85f48fab1f542044e338a9e12942b84e3189e610ca3e0c8190f8123b603388ec9c5f1ac44098825904e157441286e69c5b1b4c2ae83730d1a1b9a715c30d1c531a2c35844c5896a1312713c5610ae538961e98d469c470fb42064e21831e0b7270fc6910d9138761e9840885bf0b7416f803f0351386e6bd87629c2f1ac43188e1710351f663fb87d89c33158428d85728f97209c3e54e178cda2036407880c85f30414088802085ef0bdc27a82f89c2b14cc29a8358871f159c1c74df98a36048c18f8df89aff12dc6bf4e138aa205923d1c8270f4537662aa8dd88c6b18d47074e119bb6204a3edc8270fb61372707c6970d36167a706c5511bb9359625b8d649c1703e40b14e09905a1f4640787d09c0713743ed88271026380a703c32d028938162848e038bc21ac2700c379077537860a88de09bff042c0a245038a06125c2b54dfd8ba617d203ac03900ea37ee6bb81649bf3042c0a34dd78ac214646eb4df78d2a1b226b4c56706fa35a26fac0cd1add36c625b8db08f4b153c25485708ec320643d2469390321d82347c6930d1e167a6e3cdc7104937ce2b2838b0df2150c0ba4df18aca0e2c5af4def8dae1b542cf467589761b5433a4553896e154c2664ded896e13326f5c557093a10f422f47f58b66188a264c4b70991024e3fb87f48123024400480929bd317346f3c5b30be9379631a86390b3d378e33e867f0b3d37862b38383025605d26efc5211b9537760a88164818704a40614dd58ac214646ea4ddb904e20926ecc10d02c5040e08481030041375e2a885729bab154438e85729ba7103c3eac7d51ba3208c3df438f871e04ac6b4475f8faa208c3af4dcf8db21a442b2871906fe1be26e6c5cd0ded372e09181468edb1fdc3b64dc98fea1fdc40e4dc7904e1eba6e2c1230d3a0bea314c5610c51370e28986c8833b00dc0ce477f80da1b3e3bf881f0e7117660c885d90d9d1d963fb87649b8316cc2f94dbf84ba360a6dec22f0c4536560c38349047a36520cfc187033d36ee04f85449b7316cc2e981f70be536de3018db29b6b016427b4db3813208926d8c54d099936be2d986208e931fb43a480a49b5b1e0c3b941a1830e06826d5c53102c90fde1fb80209b53025c0564da7878e13041ec4da5812a02926d1c1870b4e0682367c06103891b1e36384e30d9d368630486228e8b20843a24d9f8b2a188a393c727000d0af60c482e305791cae39580069b3b16f431143db878e16b426083da9b37116c22a85448f3f207c3cf47fd805a02923c5c6bd0d6a13da394c78b0e521ff21f4c3cb07d136662e685f49b2f17342f947fd8e8602923c1c81f0efd1cbe39787828e67160439987fc9b2b18041114d938c423646305860d0a89363e04b8235044136363c0878d90421e326c5cd850e8536261e580430b860f926c3c3cb0086170c1f341af831206ba6c2c81f0f15360e30786228f4320843d0446789ca0bfa230c4670a6211826c0c7ed0e9135fe2888d658aaa13326adcd5b0f1535863a387b790221eda6adc7291ab535760c780430b8606a23bbc8110eed00ce2d580330341184e30980a10459356e3a180ac8c53153428785708c4f189c2c286289a17062c02581b08ecf209c3b349fd8b9a17c2489c913092627f2489c9fd091a244a49ec31306120c5449e4951861a0c5c4a847c39ab61f0c6ab86411abd341668286a90d4a342a682cd5d0d4e34126adc7c31ab527f648d848f122126fe02485c90361261e4df85e513f91f0e3e186530c7e35923e1cd610c8e358a39bc21b042616dc2f8473586560f122fdc5fb130e178c4d544d99036207439a87370f861d9420684d9027535f640d8d7b901e1f0a4c4c5610a2e12ac2b840c381861b6a2fdc5e50bc226222fcc5fb0b0617e26bcc1d503922c226b6c561093610f423f46db82a205ca20ec5631ad9104620e841109ed10d636e86db0b3d056e0ad8020885f10d4270842e9aef054c0aa80209aeb147c0a44d7390461f526b8c15b014535be2b183f5087a126423f4d6d87ea120a6b5c3f50ac2127c23f43578db21bea0a5c561094a153c2b74145829613940a2435586ae150c1aa4d6982ba05d26b3c6490c8634a25afc15102e92c1e0c3819c95df2c1c017802915dd2c1e5af8025160d) (ReplayFast.packedGroup 6 0x10841f24c678c1e16f4600c25f0c492c3608684ca96132c346158c0703ae2c22586cb0d0396078c5894b0d964e07346334b01960207840ea81ed15fd2c0658081e7039e2c32580cc0116013c4e613825117213c467888c391746091c65c4f119e222e241228b629e2309441258c22930f27042f18986992b00e40474c17982e30dc11d8ba0982f08fc11c8b6096f332545bc8251182d03ce17080f305913c167888f0516ea08f45ad4f0584863c12788cba5187608ec64c4f0f9e1e08fc1288c1a9e1f2df411c8b649923073c0ea8c20975b32447878c9f047e2eb2787c24104ae2dda648cd131922090c5ce4f0d915a178444c486d8bba006400883cb10da022421885e110d5383e00b80191c1d3c2e648823b17393c2624d856e9e0f2eac11d8c9c91872404461817f11a13c1612a8c129b9337243584c0183b63002781c54d0a1e389a780c6fb0dfa1a6c6f74eff8a9212542ac42eb831206341754efd82ae0592293c52708e10d6e299853506b505a622280208227155408981689c6f35dc71b415b82b205e40bb812902b53bee70786fc9df302fc062802080fb05540a9807d00ee00820afc15f0a6a05a277bcdef0c6b1be431a86fa904b12444124ef582ba05da779c4e509e610c20bac3f9018e11fa0acc159024a05d23bec77d07ad3bc623d84ae9ddf1c0c4974eed844e0d5275cc11b1d71363e0948d8e901f124c21c83ed101d3bae06481769dbf153c76f4ee9894615d24b0c4ff0a122582773c71b1cc2389c772c4e309ca37ca745ce8b0d613b8e38189349cc314d4299838b1cc23b861c586f88aef145c255857689bb156c1f684dc9dbf12a42ba4edd81b205da76dc15702c53b660bf89569daf1ddc3a34ed58d161a245174ed382fe26f2766cecd1daa3b4c640825116e13b561188247048a2dd2769c23904762e12766cecd18422d5c11f8c0e9d9b3b345aa824b18253b461188249048a3262767c239047a32ea766c23504662d6a077c0ef025d3b262828ec89d9701041f442c387da0b0a376c11d023624e2237c46f0dd93b2627f850d12e91746211841309ed173e2e885cf09ed3b1e31e82969d8b124c6e94aa992ee141c5544993932605fc4aa4ec38932117a760c68d104b20942ac4ebf87a613126e4cdc90ab13af6344868b14593aee46588d902fe24aa75cc1191325088604c82209d6f0dec75ac22706b53ace2ab81649c7f150c71f4e119c2238b2412c8250fdd3ac61c083bc9bef0c946fb47c989fa1f22757c09d00411ece2c087b29d5b183c6ce4eab879e1512754c5ed0d8d3a9e1c4863b0df93a9636686f90dfa19fc751c5cd1bdd3a866f786f69d3f1c3c5044e9d8c12167a74dc6d906b13a666b083d69d2f17bc3664e95801207123bec7b90ef93a4e3808e8c9d23146c7464e8f8b760f921fdc3fb09ed3a362a88e269d0f1f843e087dd0d62103408b83031d0d3a2e3dd881c86630cc40a24e898db21bfa743c06502913a161fa847c9d07048c0a44e818a82118a73fc3ed104139f602083e69cf7155c6f5843d1cf30f9c2dd8462819f033c06a80209cef1a4437b4e7581060522739c5ed0b3d39c62e183e89cdf047c36d4e6d89ea0522735c62b0dfd39a61cc81749ccf1f4441686ea9ba70f4c2a58dd30989399608a84ca9cc7157408d868d0f7620bc3724e0988e238243724e6189ea05d272fc6910e45397634e83990dfd396e028808a9cb31b6437c4e579bb61ef272ac5270dc9137626e8d7b0819200e2878802824f05740bd40f7824e03da714c30f1c51394e1fa847e9ca3110422f4e4f807a0f8a726c5b90c45392e21f85449c9315444c44801825a20023e4c3d3098a11443e487d68fab152c1e987d509891f8e3f1882e9b67045434247c788121f1c2284d8f824a0082161c7dd10561bb207bc2c301ed16fe2df83e49af302c407249bf887a11f24a8c519104f15442b84347868e1eb2411c5b507c91ab635684d70811208621c8470903f0b440fa82fc90330b0417b481780820f92408c4530a89203e3188470900f1dec6c080ae900b015c27b44f18b7216ec36284f10855200e2a6856e9003049c01047fb8c12189226cc50b09b106762d8819c8ff306246d947f7862625423f6c1d31af11fae0ed89be8ad7062c6c74033830e00ca0d6c18903590afe0c682be836306240d841b5831206d2112c18b044908860c582208447062c11143d7878e0f5a1ecc3c707b10f561e383d48337061c0cd44738ab611ca263c4b5098d130e25a84c28ab315642b546e78aba1b9a0b8c55f02e11ba62ae86e88dcb157437246ed8aba1bb223bc55b08ed11c62ad847088eb156c23a4199830e06623f1c7f70fc51eee3fb87ba8e5b2044396475790221d5a39ec8110e791f9641087e48e57208439547b590421ed23d4c8210f511dd641087748f93203c3e447dd90321f723f0c819102d181e41186068fbf208c3ef479590461e523d6c8270fc10fce3d683f28fd31eb440347e78f5a20023dcc7ad0f711dc63f687708ea71fb43a9473f8fda1cfa3d3c8050f4d1d6640287588b03207c2c04727903e1c9a3a6c81f0e99181e40186068b031fe42c047e58ff61602295c7e90a551f8e3f5852a8fc31f9429547df8fce14aa26ec7e109b91f763ef84dc8f771f8c26e47318fba13721f9c7bb07e5001e39880068e5b1cb400341b38312)) (q (ReplayFast.packedGroup 6 0xe3440c447388720fb42394b4d984a3b3c642499787261b64491c1571d69164e088815e8693164c0c985991d8d0d0e0aa816486830d0464f8ce10686344a1a0c34119320cfc644434186920d0466e4865879a12e427b45159b8216cc7bd42eb961a14542df82ea8fbf09bc13682fe8f772e3c2608b4c8d5f0484031462d996a32fc2608be88c3318641d483af1981186665983ab19e9181e0428fb31f4d171e1b389968b4712542468922887712d42a587de80e71a2470b407180e2000403943c9892617846e943278246020c1938148869b2194433802085d704346b2404f8d1213fc357867905d60bb417486890aba12d427f854b0f761ac435783c90b8e013c2d186d30aba178c0d887810fca1864316843b0c0e0d343ef44c589261312729c0f902bd1ef62508e5288e71a2436986311c1105b62af843907da10243de87cb0fb605b423944c58a960f4c207c50d1c0a178440a881b1ae635ec2628133081d3f661af82a3076139ae28b849f0ae111c61f68439096a152c1e984090f7a1f2c3d684710da239aa7eac5511fa937b62518ded1faf13842b84ded819a18ec24146b39bda132c33b83d10d6635f42044fd58a1e04546f64fd3894615c427084e508fe15040b94fd18a963afa4cbc36506d2265a45fc8bf03022322062c2af018a01dc0714ec589fa3b126e9c4fd1ba51f5627e87d489e316cc2784f9f8c1e3e7a7bcc0e11ef126661b689989f9308d47974a73892229ca767c2311d9d2aa67648aa89c53143471443f387920fca7cac7071fa13c262b28fc89dd315447744e698a8e3e52222c54f1e1103be02980ee81a3111406849618a1a2582728c5571ca106760958e68830f061c0ce44cb8a1e132a7e8c6d306d219ba7e7c2c70ce9051e1918123028d19be34486e682d3120c24083f902d1140e28184970fe620343374fcd82ba05ca7e5c8910e2622da7e4c4b9079a148434884f69f8f0ad41334eeb82a23baa7e2c1511e593f0e07480e3010e12b27dfc2b504d53ef643a861b11493ece2c885890be53ea62ab8fa89d37055c1bf8e9a961b15545864d45908a37547d98fbd0e363efc6a24fc1879e0f3425180cd08fd35162168e65114a35144554fbf87960f3c2a784a908b939961e5850f0a9a3992216c3cb079a16442c48517095610ac21680870be5351645e88b70796165c2c885890be2227424983d30bc234fc25188a70c7a18c46a24fbd879616442c48f031dbe15dc2f888b71156229444e85e107a6350c6a3865b0c36330c15a88749f770ad41e24f3f866e1a4438c8f3e9f730f2c5864fb78952117a7dac6df0a893ece2c485970c423ec61e583cf0aae117c7d884a910893ec67d7817f11613ebe7a188549f5b1b4c4424fab901a199a7d4c3cb079e1192603cd4d199219146a74b1f894e117a589c20103512c0641e817f10611fb65808b1f0fda301c0ef8b129f4f0f2c1e6851f0861305e7798d7496f3305c5bc4f9d832e3c141298f0e86a30d442a24c61866a0f12586c51516192c7e5808b1f184607346304df38e02167c7cc8f9d0e2a1c246f94fa584060b7a7d1c54302c937ce45b8891117a1a447d184e50a4221540bf8df310cd3e8e2b2832f0d2212e400f83cd003213dc7d1832f077e0e147a1812e9f470e2c1df4fa182fe21527cfc25d0c493e76458859e9f370dec1e04f998e1e22c2060c0c1088a11fa7cbcf230c42182c37b4f9589f61562265c54d099539ce2f58e729f271c041e24e118a1a38447144f91859a0d627c7c4571b113e365348f8b934e05fc4af4f89930a27440bf893e9f0f06540c9835c8fd706243f54dad9b5a067a7c2c05501112b460c9822d0b2e0082566cf7d033d2afe5668ac51592091455f4acd9f0a2b341258ad09f0b091c1288ada9f07281c3868a0a9f0316dc1048f7f807606a27b4c1fd1ed13df639f877a9ef716343124f79841e0ae27adc5650ac21c8a519c22b045228cc7ad81c49eef174c6e04f75884e02327b9cd8b1b6d3dc61c083ba9edf16bc7b6c02f012a3dae76b81a0946716440e18020933f174c0e2429780aa014414b4907934a0f4c4cf48dd91ba0d9c48349a9946626a2506c37514193da62e98f6780aa07127b2c60104493d8e01c808c9ec3011c0344f5f856a0eea7aec77703310d1e6d68f50868b0d141a3498f86de0db41b4898e9daf3b5c0524f5b8032167a4ccc37706e626627acc16f01653d5e0248f4894670dc451941af85ca06ba7aac7150e162ae20d9c04903653d4e30182249ea3012c7a44f4f86560eea7a6c5cd0ac61594304863c9e9704e40344f498b9606c27a3c04b0b9206c27a2c7e70f11230646788e502fe23027a1c10b02bd066601781989e8314e429681649e7f14843664f3d8a3a148404740ef827a03ba79dc03107ae3ce66b080a69e6f00a45834f35805e2c1a799c41b1b113cc63dc87409e5f025c1124f2d870e3baa795c51b0f493ca634487030dc9051e28d81469e4f0ac41dd4f2589ea1bdc14786f894e312545384a73891a123c5394a718922125c5384f238c121882790c0dd09653c7e029813d19293c761e984931a8103460688d709e3710842da803d07cd3c662d985b90d89134e078809b00410e0e095838302f1024e416882f0fa2024c23884d30ab1399e318880f0d1a399a78bcb851842095465d42bd8ce20af278ac03d0b6a) (q (ReplayFast.packedGroup 6 0x130a40ac5bb07c11a0e2f18e2a809f3d0c02784710d051f5e39787468d5b124c70e44718b7e11c446646778a2e127c2b744719ff216fc45d8e4912ce1ab433b8fd512f21f5c184895709261784284855f12b2053c40a869d13ca25cc1cb847093cb15446f648159c92259c24986a10e423ba480047d78926142472988128d5b16fc72489670a1217842498ff112f2152c1e984c30fae35cc6bd88150d5910263e08408917716fc4af48658bc238a21fbc3cd07ed0fce0d883f30f11204e2a585e11d7e1f546b984d7102a381218ec31d036e2e3a3d4c7450e7516fe0be85be8d671a741cb86fe8bcf0fb435945bf921a392452985bf14ca103e2a583d30926179c2f0840f09ae394c3ea45bf9c92111c2df4175894605d23d1c0411d1d1a0e341897c8edf16cc2f846eb887210ea1b5c36f06d628b2368c7eb00921dfa341c17d0d050fe608a83f8837b06f40104683809e29a21fcc6831ac906f640081bd00ee031c1fc80628a571f443eb44c582fa29a21f5c5831fd50d262c8859b0d3e21921a2c19106910ba62cd8597079e3ed20b6c5890b2217c2027cf43009d01ce12e8626809f3fc402780730aa225e427f816d0e3615d47138573090e138c4b38ec70bc225640a782e912e63ba446642e98abe0e24238416d9fe2013c039816d1c9223320b6cff1009e01cc4c1868912f213fc25a84470d42259c2f0849307a6267417485f91a7e05b44b984a311990ba62238ff1009e01cc4bc899d065623344b383d309260e7c22382b707760d8c17484a31a2e06143b787a906c208bc30d86271e390ba64b38493130640044b98e011cce255a039c3eb0aa21a841a280730ae6131419582e8898b1a8415680910bf223a42f1852a80e70d1414e83eb0aa21c6c1dc82ad098a145c7358571090e24d428688e9124e178c18b8072898b111c350899d0bf224a43d18918868b0fac2a886a1068a15cc39a82e9812217e4174434587d614342a8871b0da20d142628e6b126a1a24181892711d20c6c31885e311fa1ac41bb88131bb61baa262c929098a24621a2c71b07d615441a246d18e360fac2a8832b068b1b4473583bb125212d42a58363126a0dec2af8905068a249a3f1c0431ce11b4648c84931252152c1e985e7081e1a2449a43eb85620faa295cd0702722d0221bc2d502bd0fae7248551088e1a8436885f9133a10dc1e283c106060d8c29587e306f60e2451c83eb15111f8e2f08e248a570e243f144379c921b4428685510e3614ac18187e3098a276c54485e3035610da262c303098a0c6c76a47e38a1a279c53f8ab30bc6019c249868903561ac47ed8a4501f23b6a295c4471c92267435086d10bf20eec29583630f462a241f5837b14711e8e2f083d30bce33f2295ce490a5629fa368c7351c920cac2a8871b07760d8c3688a7f15120fac21bcefd14710fae34484b5023214342af814f0da619bc414882b105e10ec3ee876d086e10e41f5817114f602c4251847e8da30cac38d852b07a6152c24985510da21a242f3840e8da322f445d859302ca03146bb45e7826a04e41e4452b8aa22acc2958efd148914ae24983bb06c604640a786d308e619bc54f882f09461db40b880b101d10ba647482e9123114a667e8e4f164d0d160a786d308721f8c33742e98bce019c5a042bb8fba14aa027c04f12f906ae34486d306ea38ba027c92d056224b408c900306560c0c027815713d2178c18d8a2b0d1638a440987a31bb606ac1bb82e90dce0aec368837b06b106ae0278ab90db228440af404f82323fc4801832b06063b242af81ab0dc21a240278a41139612d42f18e8b0d620c6c1f58813141e1d9c6ed86e70dd61314294862b0c6228d40b88a3f01621284241404f8d12046419583030da60dd43378829105620bc3f087610d62178c4f2804f063627120d5c1191fe2400c19583030abe2aac4f48a47157212d42a585e3029e0e2418d8a2b0d160dc471484c51026206c54087670f4620340b882ed05d202c40d582990c5618ec5508439091a0d143368d111a1e074c2138b2aa00f16142c685f2a00b109c2fc5003a00624b2079c0f305b9400e15886a107760f141c4871e9b6316142c386de8b7f044c265c1150a1e36c42df84caa003260c4ac896708e625ca7ffc50d023204ea5f8c60f045929260c7819304c5283e507837506e228b2507ca4906ee283a57ecafd17e10bf627184e505f93ff61e283bb06fe1c7a7f9cff30e3d208e20c8822860306fc180435d859a0d7226cc06709b13fee15483ba9ff3154477e4ff78b663fac6e04d03862e340a7fac32b055a0eea461c34111853fce1c483ba9fe304540af4fef8c1e18827f6c5b30be23fae2c686209fd30ad47f3c38907813dc61548f709fcb01440444afd826a04e457e4fe384c2189a64fc55505ae327a7f0c69d0df93f7e2c385950c412fc65f8813316513f7609d848700ca03aa7edc5e709b13ade0ab8efd0a663ada6bfc555193f35fc64f4fa787f212127c8c5550a893c9e04e82989d971554268435786fe0d5a233c4e308cd03de0a980f69d8f0dfc72c4e1781961b6a703c10b1c0d33862dd8eca997f015404643f5890212141fa84b299670aa41de4c9f9b121342644c3811e4d2fa624380ea9423055c1bd8f911e4d26762c983e291bf17842f188de931f0dac1b38a108b8f263c2e3899c971f) (ReplayFast.packedGroup 6 0x3b3e7678d671a4218fc6914ecf9a4a34ac32a8d309827304c7688ecf1901304e6108c3b046e304a810ccf5187e072c63b501f847e08e45b1501d801a0b2280dc2d102bd406680c86ab0d4e34b280ccd390d5234ba80bc1e303ae301280ac5cd0c1237ca809cc6f039630da808cb05163208ec576500f840617d2806c52106723a5a105c1410072082c06d8fe49f9b16ac12a8f349043047c7e644d78f96376c41084d70dc92066192869505f50b061bc82c106aa0c6c40c826d0775402e1be83bea013138c71348138bc2204a801c32d077d39867308ddca003155c6ee4e73870e0eea10ac333034639cc10a4e4b9c96167a46ac15d1c25231e7a188c702fa383446a43b1854a0ec27f5c51b104d11d623a87ee80f7048403d8d749b8f371c7164fdb9a6a30fc11e8c9c9fb319fc2d986c69faf0dec1164fd58d221bf270dce1b14d13f4e2da83e68c4b08bc31242f589ca0bd42ec4f878b1a17d255bcab70e221c3c3818a6a8bb317640e2805f09ed3c3e7e588b0868f10847c3419f868e067a777c25f1f011c16777870512693c16009800b01112d560a0815e8eb33c14787825704822d520a1c14308520242003c759000d1de63bc87598eb203fa211c6c3084617e22bfc02b0afe01b27e8c0991b6e02dc3a987909f6b002c11481a883670b8c0d94fa7836200141124f878b6a17da7bec5170add134e07580e902ca057c03f807909a53b761c38edc9e63032436d4f27895220bc759815f0a82010422f482f948a20ba742c0d91c8523162518e8482c3040c0b040fd81da03f245fc8bf11893c7659c84051a3d3c5e28e85190965372630d83d68887110c2424ab794da1c2c38a8ab68f3f1c3c4f5457f9efa061a15fc5051b9106ce3c1879f036615fc15f4ed59e620f5a705ce0b1cd905c60a7811d06e205c2763c0471d7f00940364eb18b4a1fac5abc3d70f6a1e0223bcb5708ed3aae793822c835f07440d74d6b828a052408484eb09de04846b54e898ace05446da44758f96376c23a4e8783c23cd272ac04b0361389602a81f3011d2d960a8817696af2d5c5b28245048e2e925b2cb571716094478b4b5784a609541248b8488ef11dc5b28b5704ae3c5a5b2c24d1c4911de6128b65049630ea176c68d05d911d623b847509ae3952742c0cb1fa614c429a847f09e605ca111c603044539fe20283d69cf7146438b8e269cf31c6c1df4e718a321c5c746443d81ae10f23b6ca650e1a2aca2e3c76d0b8d13c628e84f09cdb13f47e84e378a123a1a519c191146521b61e6886c903f044c71b47af840e207a30ac7af08bd10fe21f86149c7b0c947584e2f8e2a1c244874e2b87263a22712c24f16b5387611382ab04cd386e3848a6e9c0b1c244c14e018e1226026fccd6f04fe311a6f6c709157510f621e8fa6949b125c5264dcb8a8e2aba2a9c5130aa5059e08881669b6b12e47554d7d847e321a6b5cd770a89199e2f08666890310f4240480190020bfa07bc10501ed31e62ab861f04d6170c2324c47887a12647424b3d967a311c0e68c789a7f0abc687cef901c529362488a4c971f0aac4fc4a9f821a0512525c4e31cd9279e24b8495149527962dd83e8931f055c7c3497581f23ffa417ce49105d22ee1e98974905f12a4759854114f5204e3448e2e8f830aac54f476d86de263a1c6c2c107190c060e98f56825b04b41804309832a064c1aa41b7861206dc7a1895e8abf35f4702440b87da122420544c98b7616e426441b7861204640bf8a690f821e94272855f0eda0c0c1878317142e06dc4ea476d8d2e294c2f0850d0d421a5c52987a50a1e12a42a78b271a1e03e40888e7b14be123c337806500ce03ac15789d48cdf04ec70d8e228abf0c240bf8a690f821e942878a65096a1a5c52984e10a1a0464537855f141e28c22afc6890abe053c1ba86d30cde20ac41787dd0eda0fb40b88a5f016235b23e0c30902fe29a409888bb14b11ec63b785b309b51ebe2dd86228ecf068c159826a8a9b1434187868b1d15136e2c6862288e315040b2440d80ba36d2189ce811d650c260c0817d1a7e0c4c466851b1bf2154402788fd0ae22484184849b094a153448c85e113c90d9e249881286273d0c69f8181009e05f41cf86a112da3b7c3908d3f0302013c0be896d1c9215442548b2708e225644a789670f4a0d9c181831312922e3c4f343678bc234fc3d284e106ce053c28484a902fa3f643d787b10ece1f843e086b109b6135c0b880b101ca35b40328973091e1032687c7a509c612a43148e490aa2343c71e8e3f0a82117c23185bb0c460f9c304803d0dfe03ac13d80e49a7f05f40c08f4312f9343e3908ede971f13940db4b2782be164c0b281150a82118c22f861f07cd2a7e113826288e30e7c2388a0f12d929fe494891907a6248253dce7908bd29162548628948314c46b54a3f887a1274231431f863e372a1c6c38d1dd9130e1e984c30bcf122473f41b7836e1a741cb82fe8a9b18a4287854d090e28fc49088cd0d2e126c08689190bce249a51fc629090e153428787a51312128c4b68a77151e04342f3c5090bc2179a4ebc5e30bc2275a51cc54f09363f5c4df4a11895618a2507c1571d652796284855f125223f449384b50d1604744f24a0d841a17e2180c69d0601279e184831512ad14ae1bb8a0c898714ac26149e587da3a2a261c4ff0a96)))) (q (q (ReplayFast.packedGroup 6 0x45c74688310e02210449488370bc21532412cf4310621da60be88328e63060c42a446f88de24a236fc181106511be08a8eca8787019c59d43738e0606da192c373065e0dcc192846f108e1c644fc8f4310621b7c419838b1faa14a41e146df82fe20f2237c373064a3d0c4fc846f10ae22d40bf8fc510d111d61978fba88df1c641c482b1078110ee73b85431d650dce36f8890869b0f2c1e78557163d0c967a189f90dbe0cf43698325111a212c41c8507069a216c72188770d1a0dcc42d888d0dc2229c00885970b3616742c885890032216421d88890a9211ba21dc5670972155c174434d9e861b7c192884b13f205fc4464325864a10ec1a68833070e2d9405889f9114e165c2cd859d0b2216246f984910c6211d42668928869b3f141a6446f9be6209221dc32513f220f47e28860864b3ebc4fc88a7064a21e40bf8fb1113e22a421c868d02320dd40a786d30ab612d4280843b0ed220a4398846f02e121e64fc817f10f10c961928faf13f205fc644883c94030e2465947599f3a1d624ffc7191fa90d36008801f003a00641a649f98dbe375444846df8dbe3eba1d8c305076127de1b486e893e7047c78448a9899a22a236fc9f7067a165c2cd817d10ce1b7c744855113e51ba636986310dd111761e583cf0aae11724fbce7113e7060c45849f18ac215440ab8db4931b055c1ce456f8a9e15ba4c3cb990d562ee24a7cd750a3e38c24a6c44f175523d612d8b128c0318047e446338c0618ca3afc4fd0ebe39b2479c2d70d890b7e71082de8e6706242e58732918b2c140e98c0490eb0cbc1e2482390462fbc09c8afa904704d40998b248f57178c24882be8a4f0adc7a74509886610bc1ef83f686db0fb424786310a4e3ca20c2c18513e60db41ca898c86db3d0c4a7808302fe281c47a836d0aa228240278f27140106167a1894f01061eac4c6817f02fa281c4fc88f506da06145048509061e013c50085e11dbe283c38d89f70356282a2a6c4b50a991eae7a1894f02361eac503836d14121a2c18788f506da28240c2850901062314501855b07da38e450284b51c051eae7a1894f030627e47e288f48f4b0c8c74147718082208a38bce3710550db647a81850a32020c3d28a011baa154441389f91cf6128c5058a0306da18c44078e670f9a1f444f98d73105a1ba436989f7071e055c4c68e0b140a05f46ec894e86db0db41b489f686db0d8c38b8a0b1bae1c744fc836f06da26341c789f2830b06144ff473787363baa294c27f04fa2d920c2ce4911e9020e0418a0b0e0621d4504408390ea417447a88750ee206143808edf0aee3c0c50089ff140a0f4c294894f0a36386429987ab0bf2373415b80831cea3c9439b47ab830a1dc43808edf0aee3c0c3d58e190a66146c479887519fa261c15b80831cea3c9410d47ab8f56393c0a2452990ea1dc4380857713fe3c0c5028edf14020f4c47981851f0627042fc898700ce14a2479c87516be1dc474f851b129a3a8c0c287011d4a27c418589c1056e23ca752c4e509c60e147f0827905fd3a7e749877096bf1c040c28b5f20b627ca5afc7710e020c3c748894e91db153c70c487596be1dc63b88a070e12282a439cfa505b91dc63b888ed10e621d40c287011d3e1a4482f898d07163b947528e1ea0bf05fc7a1894e88131f3c35284089cff00ac73f505b870a0efa7c1c2b71d453b8680b8b109d4706147c948f18d223f5475186f88ee30614380906313f20e241e182b111e106160c287711ce2061419788eda0c627e23d5c04107c51dc638087711bae06123b8c7711f0627e23b8c32f030b061483044dd82f205dc27a85431dc1061682d905f0e0206141cf8e91067506163808f0320b6417c4e08e910aa23a342b9857509f2121c211898713e627fc50284b5030a3b7c24d88f3129e1a2c08d88ed09ba23ba0c2c7011e0628142a8857313fe261c2ba8569133a0614500436180ce13720c2c9c107a634641b087ab0ee2419c0338184a0cf121c7298dd2a0cb0f4c59d505ba0b60c6c4fc475f8ebe04ea831c715140d417e195905ea0c33a7c503505f866641764fc905b8e22282282cc5510ae9415e0258d0b20ab02cc829c7530f0d41463048e4c804f04dc013806ea09f1014015861b1d61369e01a8da6836703b40d9413f80a604fc044504d83ee37f26e4c06f0e761ed46e44b1380762c4a825c03d1d1d4126012844b1cfd35fe08a8d7e9cbb1c440db47d38fa639b20cec19d0a863972721c0c91c85411e388804ea08b1484822447588ea39a2760c6d31d81411619c81489cb304643ee47d38fa61f2c2f347178e2e1a4472c46818d02154a821c5ef207541062e785f4a07f093c5994d65822a359281ec71b078140ee28e8432a073155c2388464a06f0d6c77e5035832a064417b4fa78e1227a273fc5a51cfd13b62e586031f4d139e3c18d851a1615f43fc441789da138427984e70b9e083c20b85f4a06708342fa4aef80562bba0bdc39b01b21bfc29f8543090a13cc0bd50319d9a098c4fc502f8e1e29b26ddc6130c1e36ec1164d8b9b1608927b1c0551ec50cc60858330a05b237c8164d619ac202b242cc15110b621646bb502d93d640ae2f28916a053298c1e98a50a04f048440249d793ae27ac2f28a74a04b113c79d4f6b812a09542d58f6a971b18fc5c644db8b06136a811c2110bf1) (q (ReplayFast.packedGroup 6 0x238624a88e0927b1c0c4f549158d221be23cfc79f13d12356196832b01211bd629f86f50909231e2b885750a321c8245fc337078922f61f284ce9173229c49e8311060a255245bc8bf116e060c0be88d6916f242c0bf88d2915316a401883d6914f229c49f893d128d229e45389c3061e274a453c307127a271a219c5bd04c22c4c22b84328d9f01a43678f56914320dc39d443384c2361c6ae82030865227e2d381e7160d226e02481cd00d922562c18f7a8da3009436848938a260f9a444c2db02bd221e2db900e910b16dc10185f29107007c77b863c90fb2aa476484fb0a0225ea43dc2651826020a43cc28301c51b5e36a86d71bca3bea434c8691621087610e823b171e40c2006c00d011921de131886d9d9a020a434c86918e1135e2f284d68c2b1854313486b963a076c65c486983ce3012433c1d51e8d217e0ea87d71e8d21763948f5290b7180c6ad822490b31ee43a580ae89bf13ac26f814890af00f44f2485580da001405244b98b9a12e2429c6bf0e4921360e6819e8dbf101436f44b9897612e42d98e9c9097011c03648498a7a211e2978164907701247a541ad809606b241bc745014d20d6235882f9ea21e1c3a980b68fdb08cc5d247cf8f9e1fb45b8824117091fb612b824319011f3e5c58c85047e32ea3e4c4b71f211eee3858aba8f37155c53d477d9222125448a47798c063d5c6c6822486a30d4c1a84731974e30f412a8d308e2f1eec5c34707880a0f6217ac4f505e91b960178f6a8dbf00ac75844738e0611ca22ec03708b91a160128f6089bb0e2c26e466f848e3a1a303c54f105d17de12f8eac8af318243fa456780ca2bba0a1c211028515362d68da68a5700ec712412d872e04b2293cfc1003d135e285866e891b155c593436789fe0d9a239c48d08e50ba625c82e889ab152c3e444d186de14aa245c115193d0fa62ab855507d111762d8877d030d10c62d58b06885b30c461586a5185d10ae61581db180503560c9815908562b4400c80d502b510ae0c9800b003a02740ad43958b563cda1b9c1c9054e1e6c3bb872f064f2c1c2bc8e5482f702cc049c74d0e85021631d817a803f0dcc00f8fb1003e0c9c049801f010a165c2cd859d0b2216246f9837d809e227a1b9c395003e0214215837d111a27c436c889306e620e21bec42b11620e5400f808513e21b641be81b7108910ae04286a11f96007c0db81811071024e6a2801f803e221404988b111aa219a1bec70711790d263e7882b06d9024e43383491e86007c0498884864b178415f409386fa3bd4049838f08560064008808b0ad2021435088a70b22162421682ad04ee0aa42fb8835064a12c424881a9167910b6008801901161a842c8858907760cac0e285f7106a1fb41658eed035110ae0428395108a0df477a8d6909ca10ac35085910b12149c2f9442b87960f3421580dd08610e5600f88848693007c433888506920e44775883886930e447758ddf0661021600f88851ff20214458409382ba3cb2042c085108a0e540498e3b003e221c1a4887b07161c6406484dc869327cc0c1884881270d244228395085a1344453845d091618c47d6809289a3211471d839488bb166c2ce85890ad2165c2c88df2885b007c71d887c872b0c9c43340938a9210e404984d70dca1fbc26a85588693007c50788848683179471140859e86007c4418ff9010a22b219fc4c117ed02164298841003e220c0bf8e3b10c5007e2688f43003e3e840428f99003e013c7d8889e864f3d0c7d04085803e351404243258bc2178c435401f810a0cf425c801f0ac215444338ee7106d007e43380851e860d041c58ff5064a16242c885f3010a0d041a4838b1be20c9c19e801f0b36378416483cb002200641ca80891de612c422e8913085a34ec671833f1a4110b62f1886c872b3f1404243498b2e16248008620868302146f08325067a007c2cd82c902a2159c2cb84b90b121c7c17485570c420d245b283c1055209c47de834086930e1c0424327810a13941c38e4082db1c7c1e24085864a05b404288b1085a2112042c16d11220c9419380850662147c1a486de8663060c4184085912205b41928731010a0cc43034327912205b41928183072a0c9c42a4395872a1b7a1a4c567023e377c1cd8348864f147c193860689a30c9445b43158b2e166c2ce85910b1237ca0b6c325116e1534458859b0b3a16242a685970b220c944488725062a37cc342816d0796227445585e11a8e357c2608bfd02161cc218ac325116e155418a8fb910a90c562cd859d0b12165c2c88df3097e0c940b683cb062a155408a84d10ef21c5c683477983063c3238bc7170796351c2cd85891b660b3c16b8bfd19ca34bc627803501da0d7c3bc81a08e2f0f2c6a385ad0b62357c16b8c4e8a9b158419e84b90aa2153438b883782a20ba238bc54d11220c944538717113622e4431870b13ee20b43e8880f02fa22844298f2b10811c5e2cb85910a9a18f4192816d1122229c388871710ba21a424785e10c6211cc6a7885f095220ca38bc8910a9a20dc72e817d114e20c42f0848f07da1c442ad83cb0a362c3442388c71f2a1a2425a8716906f15a4823889502fa2134795883a8a9b227419288910a9a383445b8e5d10cd20962a883cb079e165c2c48fb70c41153645383ed1e860c942ad8825072a39941cd8e4109ca) (ReplayFast.packedGroup 6 0x220443f80d113e91df628586d3102628a4716882b0fc2219455a46f5916a22ca2efc4a11c2e04940618899112e03444fd44799c2e049408f80c310a2213c4a580d1804208a406843f394aa222c4468a4f103e2674484409389422f7427a84f308d22b9c37a8f250dee31dc23c804b0f9226742bb8d1f045e2eac0188095014a024c05a404d9d0a0132042c77d1239013604289d707e6349c485815101b239bc026817309ca24742ef877d89261df2026c08513ae0fcc693890b01b239bc2348151009a124c48e43f3810a275c0a884b301b239bc7428a6907e63c5c2efc17702e60d8c27a85df19ea240449788f907620ccc47245df86063a5c18243f393ae021425983fd14d203647378e8508d20544026cbdd15c22b940bb817312560d8c08b8ebd11921434480892f11f23e5441587e10ec21f74026811b061e38a434182ed0bbe0fca4ebcfc5155922ce4598a95103e26744eb8d1e955b25a4541c1511db925a62578d270b4624724b1c8b9067633d245dc9691176258a533ca55009e299a52bc5331f45275e55683d31505256e495804f123925364ad804f12b924265938a60920f2c3413e8a4891a33c1c61f439f84762eaa1b9c27918ed005e7a18373002e0e7c4968fe90aef189c56d8d348a5712cc69344c58d223c5c56a4373802e0dcc26289b90aee3c0c4ce8d1f136214ac4a68d348b1726b41e989b68a573ba400f8e8d09c6154473d85771fda3e5c697858b02ca17ec0a9807d0b2634fa262c4c506e606dc0be890712f913161b988d114d10dce00b837311b605f44664373916e3c0c1b98e47133a275a1b9c9091e061544723899d1cf6347c0279028802f0dcc29584c50aee234452b8e8d1dd214644d889bd135a266c00b89ba94af06dc0be89078aee3c0c746899d0a32347c4b2896b07a625da468c5771e0626744688d1f036e241a528cd35102a347a468c5771e063a344ce85191a3e294452b83d314c50da61b488d093af241c68f452b86e60e7e262839f19820f1419585770aa23a346ea8575084634bc2fd89d7009e27ac0f681e103aa2ce461f852b18ed0e7e2bb84cb056a0adc313839f1a6913161b98f031c8e267453f8d1e873f37544ce85f91a3e34bc4a689d686e713145cc892d0c4e0ad41e283c1073e057c16a8bab198208bc61f8263005e0a1c1408bdd06e631da5ccc4c51a6a2b6c5cc892c97cb09e48104adb95b62a4a5cccfbb086e3efa42ec627045e319c2de8c9d1e46025c42e8d36898b25f426289b8971f161c6cf49a194da06dc4d34907920e2682404c6d30dd620a41a047df972630a411d8c8a8f972e4c614825519dd1a5630d896c8bcf186c52c44c3987a2e9c11d8c9a88e7123c285868d0c620fb42394409898610242f3436d891e17841b6466d8b7a3c8a1b6c6310cda20243e58ddb06d905a623e816887331a543ef419d8732067245cc39f1171214e1dc88528e0f169438344eb81be3bc217ac4eb05e92e1e7aa8e1a86470e141914ad78e322b5a44fc029113d22a622788a88cdf169c3374b838b6640520d9c1d703652d3604c9056968b0e6c31a48bd8c622d1236bc3cd079e2b0231ac6d70c69154e2a988bc860b2d341824b7d9f9e2aae5868e2a8edb1db45554b718c76007a21ac4351c95132634a83210d9512de25b84c91b252d8e3ac808296bf11fc00f4b4d860e0c444e24b3d9b22188a59dc01f1df12c9e1e98d1e9483348461b81cf18dd28be517870d145519de5208676937f126c4df415d82ba0e4475a482181b220821d8cdc707612c7e72b8e22962f16cc8264b0f8bca3b123eac3ed09121f521d1cd15074633d22c0c5810e71254e1cd808502b2007c0ad40858736021406c84f502f125164fc8cc0860b0c144a94331866220f2182c30512892c3631d801f1bc92be66f78e7695df0a9447246c58a3a1b12045c48f011515be254856e8d3314cc80442fb8d320bea56dc61b03090c8e1918dc495af1a447534ad59e323e5a568c3f5095d0d6629f854106b120661c08818959317847084ac58a6614fc22f4ac1890a007a55dc22b04cd1bfe34886fe9553032407447df82460ca43ef455f891e0c5c2af808a938f271c4f54a1194222aa461c825716c52aa61298255174528465db8c4b04a234a2292c1cf161d132e2c98a11148a132a239ce090a4a398a1a0c3750dd1022e28580670681005e23989b4801f003c00b85210a3a022a2ccc5990b16188a505c1cf18c9282659c8c3f03ce34ba503cbab1a6a090c64e4a058d160afa051c5310a6a028a501c593035127e64fc8c9d04962e024fcc23504662eaa23ec3cd079e11f400f49f7982627dc4fc8233049a306a4fccc250482303a4fbcc131da2094c5a649f393e627dc5c1824d172d27de12b824b196127ce6558b93049e33ba3f6c7ed1e2609141258b688fdb2eac61f824719811bae2ad86ea8f9f1f3c56d8ac5047e2b523e7c7cf15ae092c56047cf846a08cc56442378f9e08dc4f982350fd927ce11b8c9904962df211bc24d049e08dc5ba415b819e056a4f8c9f1026604d458b49f195f204e45f242318462091c5c049e5984e321c11d8b9085ff1a5417f44d596d2309c11a8c1e87f710e426a40f5802a03d41fd46d58b6e17ca0cec69d02560bfc0ce829102f119ce36a86730dfd271e2f089da938716cc820495582361d7a27dc4fb1d81))) (q (ReplayFast.packedGroup 6 0x34d401880170bba319c64e8097014a1d1c3a187b71b0a3cbc7a9857b07b239a47d587f2867b0ff41948d350062349c22580af0e8e1d0c3db8d8507ae15ec7978c6719390ca6018824f089e216445442ed975633040188c3f0fda077c0c3857f0ef600143a44107820e3f8c0838b39175600c405a83fd1a6a113c45487b90e961d04057822f048632741368c7705da34bc0ed8ec717ba18fc1458d3685db16dc175c2031405058601f815e820f2ce45d58031016a0ff461f85b1020e34d406b81611a4e045c06b82eb1a5e3b5c44f42eb81ae2b8c57380a50e8e1ddc79b81c7039a078c63b8cf51b72174c17a86b70ba105862258f3a820f30fc59c8031089e22a412a845d0f7207343a58c771b4a09dc5ee40b5975602d4660810705da347c6c48e4f007a3c5461f87ed05d634bc017866f0ef636046d2816117ba349c06e8e5a861303740464307993a025c7a94305987e16c401881a085db0bb45d58031020e02d442e8bab0062330400b8569187e1fb4182877b1b0236945ee81611e42349a0b0c161015d0c160c3866f038e07246978c770b6637f2176cbab1a6a113c2d480b51982093c0188107015e1d1c3bb86451a6e0bb40bb82ff8cae34ba0bbc5cd02ed0bb65d58cc11a6a093c0d08c3e82ef082471a410785fe347c0bb8b39016a330417f8d1f1b1230fc0ef87ed07960bb45d580251a6a0e543bd8d811b4a02945ee8097193a057c4ce81930082041c77c42ff975602d46608b3905fe0c1469a8d27004a005c2b484ad08d20c1c6338c9d13f2025c05287431b0a1d347a98d3708f62f7402380b6860f0f445d58b39004a330461f87ed03be16c4583877b1b021cfc0528005012e01b464e8f1d0c1e36bc69743059a4e009400b8569049e113c05787430e9a191469b84ad08d211ec5ee8047012a02da17fc2ed016a2fa2176c0170ad214ac0b3c49502cd0ae6298847082572d5404841138802044a05ac0b51756005c2b481ad1a4e29c40b0812b1a6a059c06b80db02be3f8c01c8c3f1d1e347c2d88f3b080234bc10785b31bd2105c24141ad81c212ca095c0b51756088c00b844d02ce036c5ee80951e2a347c2d484971e75044e22580fb8b4a3cea05acb391756005c2b480b501f634bc0898d270966037c0af8bdd008e04ac3d18d1e82573f8c59c8405167230fc095857f022f08bc3134113975602d406b80fb1a5e2ce40d6844b022e044c68f41ad804a029c32487471a6e1ddc3db90491a3e36242dd8c3f0ff608bc44f40d7812e025406b8c9c81f72ce401280170ad216cc7cf904d193a31dc04b804901f6349c25984ad01be11a45ee80b70e9e1d146d2822f047622544438c3e81f7005c24a8b390b66413463b80491f3e327404b818b004a029c3a387430f6e1cf407d8d1f02ef2054089c1131d1d03ee59c83c708060f5439383d700da01ac07d85ad02562fe416d8d38816b2eac00b85691a6a05dc0d68d27095a037c234815f17ba0ae405a844f1a3e04544ce40b59a5e025459c8047004a005c05387470e861edc39e874d1cfe02d468f817f1b12282434242b9802e05dc06f8bdd0ad212b423482b9089e1dc468f42b9812a2ce40238025014e1d0c3a680b68447195469741ad9a6a113400b849714ed05de2b484b31a4e11340b3c49712210586226844b1a6a412c68f415d889a113c693841b1a3d04ae59c8c3f141207342d9904d18ed049e35b85d8824b0a2c5ee4101826e040208fc2e50359034664e8243175502f62e98e34802f005c7fc80d1002e0e3c00b80d11c7615dc4b48469045e05ac0ab833d02ba0e4441080d9044e14cc0938bdd193a04a4110809902ce1e3c3c887770ea602f4000804700962ce463b8f69011234bc0d18da3187d045e226844b14a1035e1388bdc81a3005c0ab833d15ce15dc11780d11756035c66082271c3a1f0464e85bd012e15ac3c88d81014a008c016802500622fe459c8d1f102e338420f83e9096d035e1d880d081a7295453083d3149d034600b80d101a622dc46b8cc101ae256c48583390c31035e577890a81a73e6c068c577044e32744cb896908d208bc0ab833d055222dc0688d1506120d6c08f80d301ae09fc13b8d3718ee172c11187930fd218cc092811706de048c533832905fd04964308160823f15dc06889230a7e089c68a82a9193a265c4b48469045e0cf45ee83f50132088413c879118ee1d4c02580bd071a045e1b58a6b06ee284a068c577044e32744b48469045e09ec13e827517ba34dc63b804b1fa1032e166815e81871b4c239404d845e0ae200bc01702a2384c026407f81ee0082026c017009a25a403f83b11551024e5398a7909262a2a03fc04d095a005c4b480c3003e05440498f31024a03241d8834502ca038c2bb807f0042028e11480a28127013400b873712d1013600b8151009a385c06584f31b5611fc00b804d019605440bb836317ba385c095811f022e030c23489d702d62b8457284a101260fcc37a80d108f20c1c285830519ea0ec466082a507de0bb419989ca87df0ccc4e242ed8d1a38b441587610fba0bb41f783f11caa414c05d43b1855615da182c303060a0abc30c4307943628d41d8830713b20ccc67a447990a2213c40f899d1176347a068c0170186128437a83f31c2e04ac065815102ee0d8c092811f12c60abc66083af0546164c23c85df0efa) (q (ReplayFast.packedGroup 6 0x3c6c1a3859f0cf61a04289868f05aa1b220eecd371a6a191466041ad80a20c220d0c42702ed06665d5802f100e19ba092cd35198230fc5d5826b024a31dc0cc82fe824b00bc6608249039210c43b9877b1b0a360430081248333057461f802f198209242d58f6903fa27040ee8cf505e20bbc68a8cdf03421dcc3bd8d851b023654092cda50c8a04920aeccc1002e111c59c815d035a06641118d27175627e41638d2f03da101c1838bdd05061b4463b4307804a02544508ec6858f2ce400b8cc102ba06b40cc822f0446349c5d5802513f2111c1638c770092074c3288d3705162f7404a80a70e8e1d0c39e874d1d7e123c05b42c78c1e16f40c785d303ea0c1c7da8d5d08fa2fc4140859f058e0d6470a845e86530b4c66f4223845e16f40c78017088e115c68f8bab13f200ac30782231a6e0a2c5ee8047012a029c3a387430f6e1d3473f8d2f0b9a02dc23482891105088e307864b0fea34ba0ccc1ad02ba2ce466081991a4e088c176c6631a5d088e00b815d035a330459c81991756009422380af0e8e1cbc3a18d8504460bb464e8f2f0afa0c1c63b804903a606c2183c5cd0c1216f40c7829103ea37a4180cd6f05eb0a3c44142ed835a17dc0ae422397562ce46608d37060231dc1838d371a4e097c1418bdd01ce120423588ee8333005c22384571a3e2eac01580af0e8e1d0c6c0872f0f6e1cf46c2879d1cfe34bc1118c770092074c1808d3703323274797857d0361088e5d584571a3e063c22385d303ea379c6e083fd09320f5c00f857b0b5a3cbc69c8c9d0c1e378a0d6cb391982005c2238d351756009412780af0e8e1d0c6c0873d1b0a1e743008c9d049e191469b81998e9a00941458bdd008e02541428c7703a601a4153817d0165057659c8cc1002e111c61f802903be2eac3f680af1eba1d1a083c5a920490406566806c816b1cf4035403d884e06b200bc0b5020e347c0ae85bb002e106c78a8d271a5e00f41d88198807b041c68f80171e2a34bc05a841b1a4e05742dd8c3f007a08bc3fd86491a6d00f60838d1f002e3c5469780b50836349c0ae88570aaa00f41e581010333198c66041018b4e2eac01780d7014a1d1c3bb8b07039e31dc0c880551bf5005e0838d1f02ba16ec0cc81011982088c4fc8bab016a05740838d1f0b7606641118c9d012e2ce40808cc1004a0ff400b8d27083234bc05283450e8d088e3078c00802f2ce45d581071a3e06643f18025002e0bd424a80ae8203041c68f81990fc6010c5d58b39004a05742dd8261035235fc0f881ff020106665d58b39004a041c68f815d016a0ff461f822319821fb40ef82ed187e06645d54225804a36943d4884a84472eac59c85bb07fa088c61f823b1f3e3272111cbab01ae30fc01280a50e8e1d0c39e8d8504462f7413b889b18ed088e7cf8c9d187e2eac7638db7039a0dcc69b415d820e347c05a8d3502ba106c78a82231a4d057669a81071a3e02d41128cc102ba349c20c82fe82bb2ce45d580b5020e347c69a815d044a330412783290fc5089605a81071a3e2eac0ae87e30a22170c0218b39004a089411781a903e207fc6b28101822a040463b8cf505a62fe43aa81b319bd08960838d1f175602d40ae8b39002e15a419e8d27083234bc11281071a3e1f8c5d5802505ea369219ec1071a3e2eac05a815d0fc62ce4194c025089a02bc17ac7470eae040625f848b022a33d40808bf882bb2ce401283fd187e09540ae8cc103be0e54176c77b1b021cfc42a415d987e095459c8025002e15a40ae8d27083234bc44f877b1b023694112cbdd09d60bb20aecc3f04aa16ac59c802515c62b9c2268643015e34dc3a38777160e071c50481cd17ca16d46cb85cd18ee0bd435b8410820f02d45d5833d02ba33041948d3506d602d408383fd067a05745d58cc1065234d41ea84271a5e121c00b856918ce32741c885a5012e0e34224854900622b845728da50e8e1d0c39787b71b0a219c1ec82251ea6088463b8e690c0a34dc3f7828f0f5a0d2c68a43d59756349c1b5838f889600c41c780af0af616943a18d2f1b0a3bbc7978c9c86530ff4194415d867a041c0ae8d3507a316f41d8c2611625057619e8107040202d41fe8bab02ba0ec46938427084a34bc1e8822f04862c4c64e85c107f209b469c8a9118ee13045fc82d519ea1b1c0ec901913b90f462d480170ad20e3431f80951a6e13ac5ee43b1876208bc1218f81193a34bc1388bdd0227025408943b18b520e343218097012a049669b812519390cf60838bab006202d41fe80170ad230fc2d8833d19821fb41c78d27084e34bc337877b1b0236941c8c64b17ba34dc06e8ef0871f00c42258e99015d0cf65d580b5020e0cf469a8c3f071e08ec0398c9c871f2eac05a8107067a34d406b8c3f0b6200c41fe80170ad20e342258d27084e34bc0398c9d071e34dc1c88bdd0e5236da1c8c391039e09dc63b43918c06061c3b98d8504490e3e275827917ba31dc0e784e70ee6061a1c6c0311ac20f5a19ecc3f00620ff40ae88a904aa2162176c63f1a6d041e05a83fd17562ce40838cc105da0ca469a833d06d7319c4a2433d975602d41fe810719822ce4018833d1a5e0d143a38da5014a2f7404b8c9d0516192c69b434583da1cf4325806d109634dc0248bdd052231da19ecbab016a041c66083fd16720bb419e84870652) (ReplayFast.packedGroup 6 0x17342db85f10c7a0a241458677071d0e5647986cc872316dc6cb438f87822e1a1c6c65b0cc234a21b9cd8f0db5061e0c3890c86d71edc2a6435985260f021a5c28907810d1e01d8f84806700cc65d80170c8232f21a2ce470bf10bbe1778a5882bb02540ae433d840e0f12057c9bf09c21112055c0ab000602ba194c4e90a761bda0ddc1bb1bdd0c9e1c48fd4863b0e5c7f0430989c2138c2ed8ea0860b295c73b430185aa38fa178c43707890bbe549870d15350bb61338237010500ce019801685cb1c1449842499d22391c04841fd811a0244290902683bb07b40e98c7083333614276418792621c4c496407f837e01fa093c127166207a4676412783da07ac59241258ba61b0c09340fb849234a206bc2810781034646281df03922c4205ac5c50b9631c2056c3cd158100de23b826b010500ce32d864f1a61005e092803301ae182400b802984c2367200bc033024a035c00b8447187e00a40e380b5167209e463b81cf1a5e37a41fe84211a3e034401b85b107ae32743dc874b175608ec05640b5987e07341b94029987e035c0198125002e111c0148b3901a232745d5802f047602b43a38777160e061c2d38d1f1a5e083c2108de8805330fc019812501ae005c2238065005202d463b804901f632745d5823b015a07743a38d2f0e7a16cc2e68ebf07fa20ec8198cf481f7035c019812504ba09c45ee8bab0af20b9206bc033024a005c69a8bab088e09fc1398bdd193a025412181991ec903460928273006502d60198279024900ce0928017088e34dc01980d107a22ce405a8d2f01f631dc0ed8bab01ae00941778f5682bb009417840fb816a34bc092803301a20f441308017088e07c46ae8bab1a3e3c7406b80fa816b049401980d107a22ce42de82611a6e005c2238203175606a46ae80d7004a00fc68f8bf9078e07f464e818b0c0602d463b85cb00920bb43c08f5703ae33d416b82cb1a72337c2d6815c85db062c1e387b50e560f6c07683291a7102d60688033024a09842de8203035200fc5fc800907a22ce45d5802501ae005c22382771b7241344cf8bdd06420ff40238cf5014e04dc05a874683fb03442fb803281a3049461f80d103fa2f741388f0683fb30fc0fe8d2f05da31dc0e78d37024a005c2238f510f021d145d580d7005e029a176cc3f01a20bb478342ff813e3aca172cd2f002e111c59c8a09060e101c78e84571a4d0b3e2d88037039a01242018b571e9107f60198c3f059e03441728f0681a330fc0fe8c9d1a6e180c0928017088e03420eec017088e227c0ee877a83fb30fc0fe8d2f0b4e34dc092827117ba0bb463b81cf1ea21e043ba8f3517550bb6136812483fb30fc69b8125002e111c17681fc81a32eac06b80d083bb36040ee42ed806630fc16782e58c1e1fd2167c0331a6e049400b8447045e09740fecbab193a035c30180d19b1602b2019cd37006603441178d3505ca3e040fe40d1806608bc69b8d3505da034459c8d3503fa04941368c770092062400b84470b6e080c5d581a91aba009401f8d1f17f20f1c1388bdd012a029c3a3872f0f6e1cb47a883db01da075c69c8cdf059e33d2176c03305cb34d461f82c784aa2eaa019cd371a6a00cc0fec63f1a5d07765d580ad805e36a2019cd351a6e049400b8447006616dc5d580ad167223d464e80971ea606663c88d81015502b60928bab1a6e005c2238025015a080c2db85ff04da096c63b81a9138235740c485cb007e075c68f8bf919ea0f1c2d482d7059634e466f815d87b619c43d940339a6a005c2238c3f175600bc01980ad993a025c05687431b0a3d92019cc3f002e049469b8d3502ba2ce45d5802f041e111c136827117ba025432180ad1a4e1d1c07084270eee02447e69021028200cc5fc415d987e16ac5d5819902ba31da0ccc029002e111c0e688071e6d057661f812504ee1b945ee41259982077469382ed03320b1c0ee8d27024a05747c08209045e37a45d583fd08420e3c68f41998fda30fc66081fd1a5e005c223819883fb30fc3f68cc1002e057409282c703fa31dc0e4844705ca32745d5802f015e1d1c3a187771b0a2c1c2bd8fc883fb17342d98609032207f46f4829106010b961638cc1002e111c5d5802f015e1d1c3bb872f05162f741428c7703920c9a163c1dd1a4e33043288d3683bb04940ae8cc1002e111c22b8d1f175600c40ee803b0b7a0b1c11789f91f0206a469781f318ee0b9469b828b17ba0254177886685cb05740ee81250b7a00ec163822f035207cc63b81c7002e2eac22b8d1f0062111c1728bdd012a0bc67a882ef8fae029a172c15d03ba04942de803b058e08bc0d4820519ea07cc63b8cc113f2037404e83c517e20a1c18e8d1507460b9447b42c7824a07742de815d0076005c5d584571a3e00c46608447058e34dc30481a11a5e16941778c9d012e02b41c6874707fa1cbc1788c7710ce2f7406e847b1cb623b425842f18076063c02a81f30bae0234147849d11050bbe0ae81dd058e34dc0d08d2f024a16f401d80171756115c68f80311982097c14581a917ba07cc6d2885f18ed0b1e09281dd02ba005c5d584571a3e00c4660844704463274777864b1a5d088e04b885a83bb049400b87ed1756115c68f8031088e201c1824125998234d417f8125031e057400b85b71f02082413381dd0b9a068430884610796))))) (q (q (q (ReplayFast.packedGroup 6 0x6a401f832f08250c2600782eb08ba00f418483350d8e0b6c411814511990bae22e803d05d63184175845d007a105c1f442eb8066003c2de826105d511fe49a84798e1224b220bc32f082d068e34881a3072b00ec1ca445d8066003c2de803d170e39dc2a186911d663e5a0eec47f03ba317a19cc2610b7a15941948e770a66150c59e403d807a0ce419e403d807a003c01982091b8217e4802842109d237345628ff6807b0ce401e833d867a32f43238cb8867b193c3308d2a83bb11fc0ee403d8672003c23c845d08620cf40198dc10bf20fac253803c88bb13a419c8033001e16f40c78c5f190232f458e8b85012e11740e387791eae08bc3c3873f089a0ff43d8445d9f661172274c00f06720bc455b44798862003c23c820706720f1223cc033001e16f40c78fb305ca11767808389086107760ee8b1088930bc4007443b969e2e7c2608ba8882f11e45888c6503d2317a208c41118e207ac632441183a207546764339888a0ac421843098066003c130829b8b7a280a007c00f10ed00f614d803c8567015c242427b84f60a6e3268665197909ee65b803d8c9e3492007c03d0066003c15b82b3170e10c421d8626801f00f4156800f04f60c2410ccfd50861003e10c829b0dae00f4156803306120e6c214845d0672003a184c03d043b0ab45c34219807a0ab4218400f8d2208647ec86cd001e0c2201ec21d007a1e7c19383e88803191c1eccc39174608ec64b43b19e1630ca01ec877043a00f415a80830a420f5c01e821d056a020c29084110c9a2de401985b30a1500f610e83b107e60ec410e832f00790f563848934807b0f5420f821d00660efc01e864d089100f613d803c87ab31d461e81cb19e10ec610e83b107ae0f541d9840105350ec610e80331b82163415487f487471c3c70041e183c2317c6488cb8843b087413183a281a30f640688c5e874721b410ec21d04f60e8c5c387111faa0ec455a43a3843a09ec5c38fd507451006105815e843b12fc20b821d07ae1004274421d882e087436b84ec8a4303845bc864d098513b601985b305561c4438a8429170e188c2768ab4882f144410e403d8b66105c01e45118e2a24b210ec21d07ae13a4486840181c21934520403d807a109c2298400843b24342888c3d193608745d34511806616cc48682ab010619345bc850b8c4e188c253858d1bcd13b62c68af889d72f445e3823b169113a663a8d2b039e30f2093c127197232ac0f78b1c83f707ec1e244e783ea109c01d8cbe872b3cf41ca44af84220f120a1c053100904fe0a1813f0b9d126645f809083fb1adc361813f1c6607f223fc86b03aa074c598447988f2074c0e88b2488f32c740eb8caa87b303441ec8c20889b012475f44438f6e0f6a21fcb131f0217043634413828a11e2200c48509610e463488e7704fa1be219bc5351d010c0607083d6806700cc00b8337060207dc23f4301866e00cc13c8301002e139c1c88337093200cc22684010ba609dc1f888870a3a104c15486d70ba616dc0c881a9001200fc4cf8e3f1bee378c221843f095d139e19b826d006510662328ad087e316dc15a8a02866f0c0401983f104fa0cdc21b83be87e300cc19b8301055a0aa400b83f108990fa67d389ee866f005c1c88301093200cc15482ad056209bc1398083066e113420089ff0e620fa437189ef083212ce2138090860312cc24c801700662e1c1828b71060112fe4ea871513d112de2ab8a3e8967005c1c88499006609bc1398fd5170d11fe13c844c870b0e1434e847e8933005c21880330562111400b448b84f209d47ea44838ba62212240c5b70d8d11fe52b86f888fb2c64599824315d90c06348818f04fa0c0223dce151df911e641184739c0a25f2238c4711bda2ad2238c7030e1e2ae2226c44d1a521904695445d8bda1174056c59b079e2c34056445d8bd617b4478827d15f1113632386531a6111268098cea866f0cdc1df444592621c3c496443187622ad43888a688853223c38a88ae883f107c7708c64883f107c0e690171851107e58281cb164910662088641187631cc0e68b32882331d461e81cd166910062008d250c82348a200c64d0cb234c21f9c32f07ab0f541f98ced039630e21fcc3f91a32101c59643f98802100c598423d847a34a21f9c3f307a90fd61fa8c39160a07bc61443f587ea078c0f28b3087eb33b40f38b2487e707640e78c2887e316dc50143d787ae21a21f7cbdb169209545e343e99866344c12a8b9c847b30e411e8c9687af0f5c0e781db16090f5e61c8b31039a31c21eacc71180a0794632439184d22d8a1c6cd23186e09545d0434b851218d2176ccab077a07641478c5e806f0b2c33a4033869621d400b838d19760f5c00b8033069600dc2db8b87011e0bb21a5c38d002e00cc1a58cbb07aa0e441eb43d58e6a0f521a5c3d5069621ea1ecc1cd16390f5e3298cb887ab32ec1ea8ab70ca632e478780370b6e18d414482ec87ab063c0c9887a811f18ec00f8193051223c2005c0130016023a1c7c67b1b8507860f081c903aa30e20f0cc0503c231c2180c6f90c6a16dc2e083010d8d05de0c78e45031e05dc2148de31c3d0ce619c88b6871b00cc00b838f05da184401b818f051218ec31c88830b6e0e321d8c715205d0e8e8178a68871f00cc00b8037071e375c1788b86871f0bb401b838d0c22) (ReplayFast.packedGroup 6 0x406467a43299266240c71688fa84270784536408f8912084a041c08f0105088e11a8222862313f435640f58a7203d20adc31102b50c7615b83f0860b00946d243018e060db217ac1f3068d03d625e80f485e3076c36842ed88661f8a067c0d9003e033a161cecd17e211da15dc32f08e10a6e1dd83c1065e1c7a007c00f198108c6380800e829f13f408e868d096a15740a782c282e3279411884d4829f047425a814f09fa0fb43ee82bb0ed611b40b84295919a060c486429392ce25b46fa8972851f178c708428d866619fc754426197da33142608cd6843b1a44555867d16f908660c1893a842b278c4e38e2313b507ee5c881fb19b1084e1e984fd07da1022103c43907da12243ed87c508a107ee2278cc683f31eec53641f78266102a0f0c7110e0629ba0eec1dd12fd03462e380d083bb1c0c4c141c38e062a9a0ddc4a31a8106de2f28dd282ef05dc4bf41a3995a33e432b8cf6830f053c40441779276013c4b6415b82621fdc1858a14824f274c0db8984824b184c11684650b0a39f2090c0670ebd034606889a91431039e48780838106234a068c4d101a1035e0ac815a81a326644c8408f86de0da2041c37511fd01f63fb88a6807b253449b40338aa2390427285708033245c03388ca802f005c007c00f003209dc007801900660a341488219170d00ce14683c080530fe417640198032003c03e827904ea00a410c8212803301f41548083055a003c13c826d003200cc14d803c80fb01f400c833c80fb003c14280330c1200a443b85bd00fa11fa00cc0330032023c00785d31b82122c09040198066023c00785d31b8216cc01481910032034436b80e68033003c0c880330b66174c0478dc11c7a267c00c80d715f20486014847e81af267c00c85d31b8216cc2fa851d0322182425c8f4d0d1e1762047c08f0052035c0c386d7001e00cc2d985d300520644073caf90425035e047800f006603462d9860901cd023e00781f703f500a6068800f0052023c15882750431023e5c382b10053035c0688029001e00cc0908219050221dc04784310b7a0c7419485650dae064457c81250b1a070c31181a301c5023e019800f01a2035c0908219050221dc36b8029032210c425f808f0d22070c2e98395024d04865c380d7801e035c178887681a3003c13c800f050a00cc30488770b7a0344073c07d170d0346007828f078100f620084c280530abc014403780561c1a014c00f005200f436b8037001e064401983c5086239dc7ec81ba811f3f6457c403d806e003c01980290c1200f42188fd900fb175c0c8863b05e900f614783bc806f2e1c6308470805307e4071400f843a048403e8037007a087425f84310052003c01986090c7618e41c8827d055614cc29f80d10602185201bc029043a10c4348803d097e10a4019800f0c1207840ee85bd0bee0e54311801900a218e414a890702ee378c01b407d8066003c2bc82ab001e00cc01e8de90c1236bc253821d0af200a421885cd0b66182431d807d011e0a54483801f01ce21dc0bb86bb006d00f601e821d055e0486288890c807b00cc0078029007a01f631d863905260a2c0688876807b00cc007807d007a15e4130403d8066003c304807d043a0c141308daf005200f42d98431085217bc5c18691042a023c5a28877040e06941c78fd3116e41140a281211ca2040a182c07d01d108562d98209011e21da03ec21d086200a4019800f0c1201f419a83391c9a0c1410a433980fa00cc014821d0862131430f807d005208742188691001e18ec193829509620e6c80688b6866b00a410e8431001e17bc10ac63b096101f610e84310066003c304807d0c460ccc7ec407d843a10a401980e3042a187c22c849d08a6007c0148565001e18e45868def097601f42a24215843a10c42148033001e18243108fdf0b120852193c63b003e064c1a543098b7a188210ec0290066003c30483890c7618e4068821d056209fc15485790c460c2422282b1055a00cc79f84f109ba02441eb88c0861300a4019821d0552003c8288579056218ec2588445060b1a44362421d9fce00a2068c609031e16f44414029970e03442388c610051034610e8029801e00a40688359170d0bb66908b2f080a345a130c2610cca197c65c4261996e1984690409394e2024a068c3e904c22e1c0148471001e0cbc06842618066003c30485b30b9a37a431e8d6f0c4100a6019800f08e209845c3860900520fcc1f442eb96d62e8c57686df173d09ee64b823b18710986019800f0c1216cc2e68de90c7a37e431040d188220bb465c407382a2263201ec3cd079e2d7a007c033001e183c01e807301a20d5c130825f064e0e2450086fd0d360cac3cf8dc103c109861c48eaa81a300f4182843080e700f4019800f0c1e09740688357045a027c759807281a3003c01e826f043100f601e833d001e00cc12e860f170e11c40688622842738bc485870b125d03461978fd8807b003c01985f701a22e1c01e84af04262e1c238847501a22e1c01e847104f6109c24c4213806616cc6c1800e81a311c401e8b8701a20cd410940d1807a03441f44247959e2b641238ac6807b00cc2d98dbf001f003c019803d07a2112422e403d807a0984019800f08ba0ce4178426188ba00f4175826103ba0fa419a821a84c3117401e8033001e16f41308309056e)) (q (ReplayFast.packedGroup 6 0x1b5c06182f9056612b2062c05703be0ad403383bb05123f1c33682628187128403c801f05f1028e051834280af3adc06181df056a019c1dd836302be292403a83c50e321c046ea855703ba3acc194848d068614f429c854101e2164c2668487093a0be463c83e7207218743478c8901160314071806501de015c27b84f91572291c5408aa113d2179458f86e8818701d426680c31d6e3d0c0ef82b500ce0eec1b18075078a1c64380812119120334283817f137a26c44cd8995092a3b02066c12112da25644c1895712f2125427d40c39d6e3d0c0ef82b500ce0eec1b18a4900ea0f1438c870103ba1234266849d19120334769817f133626544d680c3136903364ac89831276255c4bc896712e61b4c2a3814e8117033459d407583be0ad403383c502be0eec52482fb00ea04ec2658e490e36149c2a8834302ca3d0c2c9810505f2053429e85410c0e05d464485270ac20d8c07c87011df2031407180e900ca03bc02b84870ada06dc27b868702ce1b4c3738829065a0d2c75c89eb0616022a1a5ca2514461bac50f432d92ee25ac375897082cf27340b38a4280eb077c15a8a4902be04ec293855106860be406281df0276392426585930c0e26742a881650a82019c15a83c50a4e057c524834305f205d42a1807501e214f46448e490bf2181c29385610ad21c0477c80e301d203bc02b856d09ee1a1c196804f132a262c2fd830d0b1633f2196c9df14ee2a3c2af896c80eb154428d80751ad507761a681dc86530f2c6f5801e85f7077c15a80671ff23ff20b3ca37161e28ea042c16701090a3e2f28a84842b40d403f880083bf077c0338f7083bf23f414785511bba077c380821483bf0a3c6ea893105520a3c2b488db009e248434b8a0f03be24644828ac912690afe7298e6c836f2a645588a87036e27b20efc1df051f24b414788db02fe0aa67a188cc842b019c10a428f80ce0aa4739413b8276019c38f821585520f120efc0670e3628020d5cee31261061e2a785708277019c1c48ffa824315242a38a90823b1c0c0d54067865e019c2c9811d1f8a20fc42080d6823b019c7068067023a0cac2c9886f10e2035a08ec067023a1c047308470823b019c8008fc50bc638e46f0830311fa24a449689210d16151c24a82be80cf0c6c033411b919a0dd449640679fe20cb4181832b0236019c08e82b502be164c07c82d51f7e061c09d8eb9024228a209dc0f9030e1bb455a8121820a03e452485511c92181c412834302ca0be42a081751df2038c0748065090e27ac045c1df0a0204ec3b18d7b0116048454241df94fa135c54e408b951a022c53a41dd8aae129c2694187928e25dc4bd8e490c0e17e44b2896b133a179424983d31ba6330c0ef8c40823b019c47d806702360cb4376892b023a1c0419585510aea389c21184f90492391c18188cb13d600640c3899d03ba24a20c3c48702be126c07c813b0ec635ec48b833d1c46249208ec06711b20cac03389eb06b60cb4033811b12560474494832b030e235400c85f9133a077648f8917067a41920c3c5511c8e39ac38d8903123e24940c38932823b0d6c196806706060cac08d892b11961bb40af869701f2235400c89290bf2140409d875d1bb640b4194871b1681019e08d832d065604740af859301f207744e48a2b12ae289c7248607143a288403383c883bb0474196815f05aa3efc15a810501f229242c9832b06060a3c38083c105f6154472488251dd215d44b084871df20e2407181dd00ca0da40e18fff0ec635ec10a870301162a2217dc11d056a0d2c1474293871211c2147c11d02be03e408d8303051e013c4dc89b71c920d9c4d6428f8d160474196815f05aa3efc15a8a490b26046c195828f0aa2392430388250686059453b817713be0be42a0855f02ea2a3a147c11d065a057c16a8fbf056a098c08282d9019629242c9811b06560d6c523897d13d222c4549828f0c3e2ae433a8a331df22c341c48298823b23f446d829306560cb408d88cd0e060bec08e82a913d227bc1c4903c823b143408e868b0bc6155c3808929088a12d42ba8e47090e126c48c8361124d0bee19588e9065a046c14988cd0e02178c496832b0aa2389c2ba8e470492108c4ce8a7f07862462149c8fd02360cb446d832b0606233428682930aae05942c9815f0a8203e449688e90d2e178c341879b1232121c26c4293809e248208dc32d060615a408d8293056a057c2c982fb06971c047f3847085f7264c07c8105052629246e5856910fa1bb417d886312720d2c3f8869302760194687434b90c6156477f848706da26bc2ab84d285f705fc4bf42938ad23aea08dc32d06560c0c1ca82b502be03e4387811b1db2265208dc56910fa0a4c08d817f136e0d2c4c58547103a178c3b28fdd14090a4e345894912f2178c2a38a050f560bec24a8292872b0dd4466428f8e060a3a1c8c3a312f90e3e28084c686b70dec113835b06aa0b3476d437582fe236a1b7c0cb1d350db624b89aa86d326ec38189bc86b340fc58e40ad803e03340564357824620621a3c34704d5003600a800c869726544dd868313150d1e0d38abb0b3d0b8638489bc815b1624056410f821e051401d803905c106560ca8e2081af0e1c06b433d91be40aa19cc63f19990c9657a8b9b03de2eea17dc49706490b1616282fa866b2e6c3548bc48667) (q (ReplayFast.packedGroup 6 0x39321d4c22f0a290e8e1178f80874308bc7bc439f845e35721cac22f0c2506960d2818484bf097c0c2425b84b6061212ec25d030908ae1158184845308a40c241a9845e06a2116c22f045909ae1358184834f069c0c2426384c60612113c22703090c5618a8184871b31ac5958d0d1a22413c689437d813e05921bac5d30da90dce2fc814b0a290db600c88e684c333bc3548d28842b0854130824b049a2ebc5df84c116a1098613082570e2d051616d85c11efe05121a4c2f708ce0b4418f41998f0606621a3c1d71ead0856316843b049e2fdc68d84c11a6503ee1188d3481ef03ec07b40118022085218ac011068d035e00880d680ff004403f431180223c02174c01106e50afe0088434851f004434741f7802218d20e1c011103d06f60088de28207004408141bb802235da0bbc0110b3d0086008802081f71a8407d416d80ae061476683b9026b0c5464e8b8104a2307a07dceb302aa057c50780c100ae061415882c305aa05b207bcf4312da0304549817f1f8a26c2060c14f03762a6c2ae828f0996053c0dd8a9109fa12d47068dd51e86030454783ed13622a5c4b686891cb20d22060c4a3104e13840608ee90e02157414784cb029e06ec54884fd096a38342a88dd50ad23d0c4d88177152e04642f0868901ee04743588e8b103a1d9407d8a3d07fe25d476d40fb829e06ec251882709c203046ea8ee90e0238342b48f4302ee2a5c07b828f0bc2132c724899d0aa2015c0c2813505d23b6c0de80f906560ee407d89de837b33ec67e865d0bf20adc65740f78022228c18b830f13be28842c980f7037904d654b84e509c6015c31381851a36350c2fc82b70656331467f8245061e04d46218a210f5e2fea0ddc28f1c1a132c724814f133a15a402b81850c36124c1b683d3057e1efc0fb85e106220fb40e18703009e189c0dd89b483873d0c4c1828f06da0afc3df81f70bc20c441f6840f0e023ba40e141f7851e015c0c2861b06da0afc3df83d30926132c724814f133a37547a18375130207dc55284a30c4e35020fbc3d309fa124c02b81850c3607dc1fd4375857e1f3440783d30926015c0c2861b099639240a7899d1baa189c0dd8aa2857f35cc15f436d9baa132c55784cb1566383426585690e06013c4db428f9c92053c53b8e0d1c9226b47248569051e013c3818a88851f39246ea8a8481f7015c31381850bf20a3c15080fa851f178c14740fb80ae06145f582d501f50da612b8c2d1812075c585425384a60da459481cb16290da60f181cd18d10d9e1b3825315e6078c5cb436795d22d4c0eb8b5886c70d8c625823919450d8e129824118310d861b081e514150d8660281d918510bee17d838c86b7353463d81d91a010bee17d825304ae2d8207dc35b187203ec65c435b86b609141298cce86b7312c1268c22869732c41a58cce869b333c65c825717110d2e0ec8c6286470c8c38f434384a6095c5ac433982ce09cc23b422384ca015c111818486630ff42fa432d949a293c2478a5a865330741288b7e862b0c5411c839e862b30fc11f8b68858f0b1c61f8b6904ae3152163c315058e34d218ac25304a22f0217dcc4904a22eca17cc40505e1077e2e481de85d3186c51e42e185c205fc70242df8c3626c215ac5a3056a124448e42b58b46246a159cc8316f6092c64b42ab8db2263a151c193031e2924766818484cb09944fb818484470edc0a641fb8022064c75740ad84a2306200fc0111c26057c0848d76803b03cc16f901d035100467f880110a4e2112008c0ad11220044458801d015a3c3c2c48597115622943108725003e21141e582e9055607ea00fc2a3054a0614422876710e100467d48617088e007c1e58011079e37ac2ab82b314f6121c2c48591003a17c4056872511620bec78783cb056a141417c889d1a5e351c5dd80310ab2140c3f9880d0cce18ac11186d7194a0a1c69e83a111210bee2a388aa856b007442040ad862a02b417d83291f8a0ad217dc0ad10790be62f0889c815b0c5405688ab003a015c38f884505d3165c2c48623003e0f2c1948fbd114a352424a83d31aa6128444e40ad908a1674056426784ce251215ac01d115a0df443040678556061200ec01d00ce22c200ec01d03063eba00ec01d11210a6e14d83ab075e33ba14dccbb075232c2033c52700ce3d0c41840678536154473d829b0aa2007c2b1806702a23bf4174406780ce1da441c42b3803e0f2c1e785571d850a6e0338f43066220e2033cdd51e860a6c541801e803b019c00e429b960220ca033c0570022165c2c482ad0352188c033401d9baa015c00f8597003a0acc11b8fd715ae0a6a159c0570b2e1624311426793f235f45c84067830a059c0338476846f08dc133818484d30eb411841df82de2d320dbc5410a6a129422f416784d21d640c241598116038a067c159019e2d920a7c5511e4d03be14e80ef01e105367ed814d18aa090460f414d8472094c653413b989e334c0e48c7c824304846648ccf0c863342090c1210caa192466a41218672332a078cc070ca219746aa40ef8c96198c6a840cd819a2d1c12b8bc8819b094c1288b4a818b095c66c40c393e22bf412088228147354c12b8d2680eb16dc4fe406784e609c436b405783be019c02b83871ebd015e03a8dd500ae03140ef82b9056a29240af8593020a022c07480e30146) (ReplayFast.packedGroup 6 0x1c6c060401d890e0ad420e8084803300cc1db801d00320ac45b2900101b100ce00c801d090e0edc019401980fe007424382b100ae006430d89210d2e153c48c8571091e138449389bf04fe35b200cc07b00fe1c7400e848700320ac41db83b91262236c08e8109061a23340a388fc823b1c74158870107720edc00e84870e3624c449a86890c5224a427f85e3053a015c08e86b1120a206c40686690c5618c44938a39022e0b0467c837711f9051e1a4851b030e0d120a2c8e111c901fe7a180618562046a00ec01d00ae3d0c15881172002046c00e8057055a040c0308f4300320ac41dc871d00fe0244474902d161104963078dbc821f05840d44061803a0ab40308f430562015c08b90010235043630783f2819f104c6f3407f84a6015a030c0570e3a104c6e0401d9e8600641dc806100f6007402b82ad02c206a42db835b0b0e16142c1818f076e033c7a082b102be0b4408d82f70e361c742a8856d1c261a7c77e853d02aa06ec116814300be01fc11f846718ba076464740cd99de0764639406180ae0ab400e80610199042618b8930819b0ac4222805680ff0fec5cb407b85620ab4474401d82ce09cc00c82ad05620ee402b807b05f60f640668f43003a12cc508407b80fe059c13882ad05620edc1dc8057021e064c2ab8b651d66057c77e88c1013e0424086812500f60522087c27104e60ac402b82fb05722b4203fc2ad0e3a01fc087871d055a1a5c2fc89eb055a0ac446f8a1100ad043e1a289ea80ff015c17d805700320ee415681670e3a043c139807f1421043e80280cc80ff0d841a1801d83b20794604863f18150066136801902ce01fc7038057055a01fc1dc8145021e06a42c1801d003209b4158814680ff064400e801904ee0edc03f8b6504da0ac402b844502be40dc16888c2828f05e47b3851f063e0b440a34191803201fc02b82ad00c101fe00c826d02cd007600c826d055a0ac402b871d003a1a5c2fc807f205a08f203fc2ad003a006402b8061873e40e202fcd29166607bc677401d8e3a006413683b9076e1c6c0b3848300ae158413b827903220ab4158815f057240dc70982db007e007429e8155035206ec03f858700c2017c222869f090a13dc28b856d12263b3c5d9823f194105e665f803b02cd00660c8801900aa015c0948116828f0d5c191412982be3acc040c0390375006613b83b70102174c5b2801881030edc156827702520d8c0c880191b721af435a815f1d6614f429c81550bb206fc21d4019803209dc13682ad05620edc1dc80570102040e0ce815e81030ec41fa88cf02de13aa00cc2ad056200640bc8f6302bd006608185dd00320ab41dc80570a3e02044a78c17028e115c1ff4081803202041dc807b0322015c08b81498aae0842081c01903220ab41dc80570292147c03d81c11b72174c4cf8117028e374421384211ca2040a0e0c3b904da0ab402b80ad073e0f4460b414984da015c58b814902f106762de803f035105e600c83b91bfd05261e880ac828f137c0a48a4b0f4a13bc2ec401984f209b415682b107720a7402b819d03821c7420981171eee1a5c51c8147205a114c0bc844900322c6c11f8af082f30c044f54129870605e409481c4860323ac1808139167e18c4471430192860c044a041c1856211b408d401d8b06163c0e0801c88db09dc1db8b64833b0ab415883b900ae1c6c209811b0322254c0ce8e9488cf119c5bd82571945119e120823f176d114e6468ced047e2e52224c6a1062e1c7c34b8a3912e6260c1808918868b015c2248453068a0ee408b83d8868b114c224805706c60b1c0b383d9068a2844329864704e61142232c6fd0d321bea1a2c6a1041a0d121ecc3430f9502b61ec901f015911766088b7304a2322a224c44908a7015c08b815a88930ab402b81170d4215442248efd02ce0594139815508a208b430d900713be178c50844498aa20ab402b81170d423bf40b3816502be055411685850b2a401c6d98a110d5218fc2244451977a34c41288c508893314c5df82511a65111630d892086c7045c02b423d86c608f21fdcaf303ae2db219ac33517722e543538bba866b0cd4352898687df095c57542078f8e1a8c103423384662e221a1c343172e0944616436996e608e45ac43338666406467686a519e50d9e209876e828f024402a8f63028e0712129c697022d0336129841e815b02b45bd40c5819a0fba007c00f018a2e42129c36704a60da21e4c5130aa50cf60e3833c828b0b5c0a243c389120fea135c3c300ad098e7668262842306ec0b242078ab6081a092c3cf024904fe108813e83fb08440fe4195832a0f2203fc19100fd056e23b826a80fb01f445c88a702b6257221fc463072a1d620fdc05103f505a620e800d02d106960d2826a887704440828020886b325478f880488673b5c58344298926293a211c45910210dce138826f16c904862de8dbc81e316f420b40ef824203bc32b80f081b3036415a422f845e0dca0a2c22f02890076117801c882f08bc6d042c3845e16620c2c22f0585015e02b8184882708bc26d4125845e0492208c22f087d103e1178f7e881708bc56d4409845e2e3a200c22f16790ffe117889487f308bc6dd43f3845e1fd21f8c22f0c29035611780d4879f08bc5f843cd845e15e21e5c22f0ff50f261178872878708bc7eb43af845e)))) (q (q (ReplayFast.packedGroup 6 0xe8c1cf8d290226346a0cfc19f1a52071c0d041c398e6075c21b8cee834316dc003810f00cd067e03285dd086e017a003c00702b5036e0cf8c72818f04e45668068817b0ff4080400780ea2f6c65d80bd18e6062402580c7038e074c0e881d5166633bc694803b05ae0b542db8ba5012a001c68d84211e360f242fc40c780ea2f6c65d80db1a623d443c187990ca2193c02d8d231a6a068406383a3200a0a9c35f829a8343082406340bd83422e9403a8bdb1976036c698865100b6348c0fa85b7017a0ff42138b33021e08920d0c0db1a6232ec0e386510c9e016c6918d35064602f435f842719de07a459940db81b631cc142823681b7036c0ad40dd9e2a346a06dc07501c6036c03a81a101d1036e11b8d29197601d45ed88670f0e1d4c0258ba5012a02cc0b782891a25031e071807581b608dc145807501ba2ccc5d2802501b608dc0ad8cbb1a620a0c639824d03a6024e02486ce80eb036c03a80930c520da40ad4093849e006c39280db049e006c691809306b634a435f829b065a0d1425b80c6812701d406d8d231976064c0ee80930cc634a2049cf1501d501d606d824f0036348c65d865106b634c46948075012640e40e185ef0d7e0a44677829b18e607444e7849513a1070e03a824f01a7006c392409380ea348c06d835b1a52346c049824e818f279c52a40938036064c81c8093018e070c39286bf0536279c06940759a46036c1ad8d29197619446988e4912a201d40ad424fa0b203ea06dc271174a036c599816700ce0abc13b839f18e6346c17c81bf1a51093609c813319de00d616a8bf6800f0f1c16582d5049a33745fb80ed006a001a126c2d705aa0cfc699424b900603ea120c1d3047f0a0c639423380360f12108c1a905aa12020f2c3b305b9052614a892c825f04bc6538257170104be11f8241178103c60f28b0901e2149458140f183ce10aa077cb431a9235645e08c7f04a60aca06cc1ef1ab1016602c843081af025401784328177257c4c1870d12f902e65178a16814316e4092409f842204d204ec4ab09520f92007c30d001d021e2c3858f0be901665c3870114ae245200dc059003202e402c801902b603c402b8087081e161400d814904d63d0c78240338b0a09ac04f80a106a215141c48db08037021c0788149003201640c9805700663d0c0ad83a30076103c2c185850b42035c05c83b504d60a041c080130036028404e809f001604a409780e902ca0ff442487bd084a105429680d909ee1bc438f863d0d42092c1a6834b18c62f4c66a85c90bd23d147a840b982b610dc1dd40058172001405d40878656071c07881490032016402b83bb04660e8c0f982870512093c0198077010e064c077824b069a09345c58bd318c6335404a804b1ea21e1c3a980b708d204a4256424f80320eec0a48289070203c411981f300ae0e8c02c89f304960d340af82d1049e093631f824d1979093e65488fd05c6318a126c2571719092e125824f049a195c5d1424b860a092c02d4305977a192c5db4233803201640ad40f180b200640ad843701e1086e0878056837f16dc08740f1803203c41dd8149050e038a078c01900ae016410d89f3027203c40df421b9c0e2332078c139043603c41258af2843709341f741bf86b22bb20dccf430609052600c8059046d03c659081391961016e65d8d290c9634c202cc05706c63acc29e85390aae055c2a183f90032057c0aa818502c20a8c0a482d50206016438e869701e20d9c02d40598032057c1b18eb302ae015c0aa81850a7a14e42ab854307f20b540b082a30292040c15c8ff103720164078805b0bde1e6c21e84b0837300640af83631d66055c02b8155030a0b547f9405d846606fa02dc1b906c1016603b80e300b6017402c878b04350da63f186971b0d0d8614b821a86b719543318cba860b04e44664219843226e200ec48708c2007215acf7306090ace2d282b283cb2c240f282b486af14c42ab8ad0869326844864345892a10a21a1c26d10f1094638d8250857f055c2ab82be865313044944327841a0132191c1f506e90c7e35f8a0c861b0c34127824b1a690c365e0824d17550c0613986ff0e490ace20285c9056617a217bc3270ded07e63c387531eb1078638081e11bae07e2109c21303c21eea132c06702b106460c883b08327063c0c9826481cf161411640838106237407342df9a12095c5cd42c184e2059a042c0850fbd0ad60ec81ef15fd01ee15a807b0486095c645407b96e6090403d42b5991e2e5c11f8cee856710143ff873f08990946159843704a2056c12882b307661194139816684a30d8c2a78e2709c60e2412886f885670e2473c425384a6358c3548d5884a71aac3538d5684a3150c7094187830e091c12582511595091670688da847b14f40a181ba847308e46ea847884731b840d541c58b6e0652042c085047e11720c8c1c5182a09440c84187830e091a119c2b3047e08d465c4211815a191c0bc41c5876208fc0c841c1838208ec11f8be283832f9c1288be0837f2dec1198ba283230ec45bb823916b9061e5618245157905fe199833504a210b40bf8c590d5631320bfc6a90d4e313a0bcc4c3065208fc11c8b66828f0eec00c83be823b01e429181428213015c507811681b30b7c34a817f081502161b48b9280ff1954324845080f733bc1218b928067) (q (ReplayFast.packedGroup 6 0xe9c65d80011a6209fc13c827317b631cc64c816f0096026400180b30ea21d3c397878d0ff208842be836503690036002890c80070004698800504fe2f6c1398c99013209e4639804b009a071c5a680b30b921d44694872f064e047c67740018006348c0168001000a003402f804c801b000c691800d0406359a00fc1370125000600f8001006a31ca000c00d005e2ccc01d801f174a000c6918001000a016c12d820119323f940cc874301563fac223814480b7000c0168d22805f000c691805b18e600b4006825b005e326202dc01f006b00d413b8cba806b000c3288d22803f2e940018d2300020034315800517b60254235811318e6007c59980471fa2326412d802d8ca232ea00fc18f007607cc05b400380062ccc002801f037233ba00fc003166600340028f43119a04cc01a4003800608dc000800d003e2e9402d8c730b96018c0388bdb1caa02543c08745005901c601d820505ae34cc00281ad1fca109420d81411a362fdc267832880b70034001862b000a139c02d4063803e2e9400180630f021d140388bdb012a00b2038c003001a00ec315800500a2016c1048f7480c732ec2e58cef000206bc7a88d13050e2f6a00fc00d000618ac1d1805a80070034002801f04b6000c599820101b60132001c00d003e09b40c78065000600640b080fb1d1a1384272827100c606ec7094003801a007c1368c730092096c0008005009a07fc1018cef1a5204e4138826f068e2f6c6898787000e1cfc0018068803f007c64c402d80ea003200fc02d003e2ccc301800500be01345d28025012e362c052405f8002001400c80fb1a6a08e412888ea805f00043bc8097174900b6006801f1666000400281ff040607c467780b518e604e402481b10f0e1cfc466806900e22a7c01583fd1b0e346a00fc00d04022e9400280db009a00ec000818f15ba2b7c0af82db1a6600b45ed81ad00a23f94105851f084e105400f813d04c213dc07d8e5f13d500b604b800d1b6e1e446c080748003003400281c7005e2f6c016805f01b601345d2825b012a32646db87911b0200046918075814a02ac01884471e66346a000cdb70f22360404a846b014a00047e8405f805a003402f807504b6326203ac00d005e2f6c02f8b33056a2e9202fc1c7086e043c2db805e805b32ec006818f000a08dc03a8b33005a33bc0f581d11a5231cc1d182f51ed2174c1408123058a0c52016c00d00ea2ccc01d802f17b62e940e3800501060b541658bf719ba03b40c6802d108602546d287470eae1cb407e804502620222041c2d7038e001416a839f042a11ba03ac02f17b632ec5d28237038e0034002804703d207b40e9802519de34a463985b70ba60a0416a807503520a7c004899f0636243203acbf7005e2f6c5d28095001a063c3158057044e08ac0bb82cb1a2600144218cdd031a03b4395874f016605ac04186730ce900be0178b3300ea32ec120823680eb00340178b3304ee070a017c00d00ea09dc5d2800d005e01d40e3800501b6013412d8c99012e348c01d8051011a3d4c3c88d81010e033469484211a3600c422580a8810f082c3fe8bf680eb00140e3803b15ba2b7c65d8237050631cc0ea81d11a5233bc09f81fd0da900be5d28005038e003401d8051011a109c694802f197608dc0ea823e805f071c006800501b6013412d8c99012e09dc00681c7000a036c026825b1932014401d808d0836346c2138d2907fa03347a982d704161e3c699836b17ed00360ad82c117b630ec5d2815b02ce01d4006802f166500fe6ea8251035500be023809504de09b468981a118e500360ad802f02ce30ec0028427041e09b4048800d200a021c06d8c7302621a841d0804b0b96089c13783991a260b2466e82e7036a1e143d3803f19de072c18c403f841e0014095402f82ce056c61d8d29005e073c01f402f82ce056c136802e81b7001400c824901f500be61d8d290b4e2e9401780da80eb18ac03a8ece816f05a4471407580ea2ccc5ed8ba51a4611ac017809504da31cc02581dd039602dc677874f0e8a067c68d844b014d067e2108f1b063e092a03acbdb174a02546918075039a00fa03acbdb03ba00fe1368c72800b00140ef8b32800f011c0b790550fd5001600380e11a4607d401f816700ea2f6c5d28095000a31cc0ee82731a61001600380e1000a067a0fac0051a5200fc61d800703ce073c5998c7301c2067a06ec40308963b547634005974a00fc61d802f02ce01d45ed8095000e09cc1378d311a26077c59980e11a4605bc23580050e9e1d140538447089603720efc07517b600fc0b3800704da31cc025826f1a2609cc6988c3b174a02540d0c1cd03f23d5a089c04b105d00fe0ef8ba503422ccc012807517b6011c7298bf7007e044c04a800700ce0abc05b81a9073e1d442db8d1b0e7a34a4202806c83bf06845998e5317ee00fc0898ba5000e01d45ed81df1a62019c15781a905b60b541cf85a10b6e0b446998cef1a3634a466e8139078e17140c686710d0a18bc2c041df83422ccc7298bf7007e2e940038067055e09e41cf81a918e6346c2db82f91a510686089807517b62e9404a800701c2348c0d08c7303ba34c41398c9900ce09f41d18d1303be34a20eec04b1069068600380e1040206840cfc2791d9d044e0038067000e067c59980e11a46071c5d2807517b6) (ReplayFast.packedGroup 6 0x3c8c14b401d9c26039c0d382a302c206ec29e85510ac20ae47138143013205d40b68297046e1824377801c82db08ac0b6417782c2384c07382a302a605c6132809882db383c147800480fb146417e807c81cf055c0aa815f030a05840ce81a901ce08da0b5c4051969052e10c817d029625f20acc16102a6064c0ac809882d32cd468e84051a5505365888c6d080a31c2014c42f0052016a0a5c181043104260ad8fef04c500462c9801081330aa4084813102fa091404c41498a2e016a0a3c28b04fe098a006c00d060105160068f88828300341a4413f801a078203ec00d00f904f60068f8a824f003409340d1801a034201ec00d007901ce0068072825f0034177412b801a179a091c00d118d047e00685be822700347ad404d801a0132084c00d121903f60068a5c81f700344d140f7801a296a078c00d14c503be0068a5e81b7003453440d9801a299206ac00d14d903360068a58818700344af40c1801a24fa05dc00d0e4502e60068a6e816f00344d240b5801a269a057c00d067502a6006839c814b003451840a390923d046cd40a18a3a224a04fc00d01761db44aa80b8813300340a4408d87861f4c31f87d4811306f4264400f801a1c94133800f0bee1fb2043c69700b5018e11b830904c5017e0068723002d016e02d8f4300be259c0be8e0d1359016e540805b00bf0034529405b83063d0c4b34059801a1c9400b4057889e10145d1403f965a113c5764033801a084a016cf4300350066134800d1e8600645c3401b801a3e3200cca69001a08c41d6805907363e2a006c00d086e003402b8019005a0adc08785c1063a00fc00d8033028e1b1c149400d8066006401682b7007e006c0068a0f06c6017c0a3805b07d23d0c23983792016015c1ec82e1061628aa02fc033001a0dbc01982bb007d00b6019803f00360f14031802c807f00fc019800d141e0d8c00d800f00ad00fe15880188067006412880c0805b006c1e04019803600b4019800d00320cbc1b78470805b00b402b82c7011200ce01980570aa200fc02f836300e33bf4030405f805a017a019c019005a00cc1288dd5035605b2019c08706c6155c00c800d02ae3b6c1ae86d90576021c1b18557001a055c00c8edb06ba023416683548033051c016803300e2006402b805b05ca0b1a038c033005a01c402b814d04a23a3428c81aa810716147c34033805a02642b083630a9e00cc02b841304a2052c47682ad1bce020c09a80ad013e197c304863d09362de2041c14b0826379c048860f014209cc136808302fe02bc07889ed06da278449e88bc8067015c1de818704c600cc0924099801a0dec0a3408d801a1b74016805706a60d3c1118171075e079200cc0190113042400640198466015c00c800d1b9e00b423f82c6810f00b40b340839fb236f203acb11164a0764598402d805a015c00d807502c2040c087815f006a170416a8211028e016c0d54075886e01c60a3826f0465018e15d805b84a20dfc006402d80360ab439a401d8baa18f2006c02d003a16f402d800d00ae164c15b81a8801b0074016805b07a2381c4248f410b7a0d8c2ab800d00ad016e02d801d005a16f410d402d805a098c00e836300ae018617f83ce805b00741b1855700ae00b41be83ce805b0064016813500ad00b600c802d056e007402b8f4106c6155c7a18061051a2124006c00d080101867a1806108e100b600e8363005a018c7a185571bba0b82031cf4305620064030ce61023500b602b89e90032291c01683851cc228ac4dc83710322015c1d98f4312fa0c2c042402d9e8600b41588387023500b600e8363088e051c1978ab501ee1c1200ec01d005a10dc0ad402d803a3d0c02b83b3086e057c0b3811101aa018200ec0630562051c00e802d07aa3d0c1c5811a80c73e4c00ec05700c6015c00c82b1055a00d41398271072a0b1c1cf801d00e2028c5da407186ae1062031c01b001d00b60168ab5065e08cc031802d156a0cbc137814680c7059c02b802d156a01c403180190822381c4be80c305b60b440e286c680c700b40314071805a08cc031c32f156900b60168237005a018c00c818f0d42015c21b807b006a1aac118847108ce0e242db81f6805b018c0c786a100ae006c038826f055a0ac41368273200610dc0168017062225f44f48471062e0b7a016c057086e0e7c13985850b6e170411687c306660cd47828d0512fa27a401682570c8e340a038c01b00c6015c7a1800f0e0610dc02b800f0d420ef44f98381071228b4187839080c7006c0ad816704de0ac480183730235017e163805680b7006c39a403b886e01ea01ac12f140d00be2759011060e11ac5ba8b6b0132044a016c43700ae0b7c016832504ae03645a1402d80ae00b40178257168635246ac8c7f01de00ac202804905b601bc5ff873903660b4c673402f97622f045dd8af516de16a4202802b00923722016c057005a095c09c8af4805b2d0c077813705b62ffa006c1510235000e244843907da12d42a583d3040d00060008d31005a000a002c01b0e41000e6898005000600340028ff511d1000e001890c805b09f41448236801b00b4002800d00ae2432016c2a519760004698800d00ae09f40018d12801b071c0068005054232ec02680191c8e37542fc833d1a51003607d801b000234c407d800d0006344c37987228007))) (q (ReplayFast.packedGroup 6 0x37c5eb8095000e09bc68640598016004c139815d02d1012e0098203037d00ee000801f001600ec0af90390272042c34a403f807e004c13681f104ea2eb4000801f009616dc21b807b02720e9402c81ef1e86030202ccc9704862e8a025c01303e2043a01fc03f002500c604a809717a1007e009801f08fa40440188b11007f07c408140318132007c58c818b08fa40442de800b165a0f1c576801300962c8c02c8b370b5a19c40188afb033a0b540ca81c7164a00a459880df0b922bdc68587810f421f9410f82bc80632cdc338800b165a16b42de83c7006203b401f84c1088e03fc1e5875b166a180c3994059803e2224808404b803e406c808403f80162cb459b809700623ce41ed401f807e0434576801304e22bdc04a8b3104da09bc5888b2b009617240b780b30ea21cbc00f81b507ae01d417382cb164501061578098807f2bb4000800b007e004c1368b1100162cb4018826f04e22cac57b804b012a008e0b7817b014d007e1388f4715ed002e0058098801b2e9c12a8c3c8017002c020815e80173fc40058013003e361c1f1814f002e017c0b3814f04de295c006401f801600040098e49002e034c02f8f43003e1474253855707ba118c19b844102c60414011818f073e080c28440238aae10fc155821c803f0174095400b9fe216ec0058d8707ce0f84011804108ae116c22a8125003d015618f8016803f016c0098b792022101c20983f1082e02b4819808302f22c5c04281c7003e00bc049813703822d3a017cc5b04762daa00fcbe3003e3012005c00b08ae0192005c0650b76002c20b8c46801716ec20b806500f2054c0aa83df0b76002c2b4802f031e06a41fb904300b100be03c815502ae0f3c0a985390a7a16ec22d805500e60f7c22383fd00262de480881790586034c05d81bb07ee0284348903b0d7e1bfc206808504ea405c01740798b76116c03980a2801716ec032845b001601ce29d85370a861002005c07300ca116c02a801301460f7c2dd853d0a7205540a98151058606ec1fb86971366034c05d80a10d221bfc005840d04ea1aba039c06508b60154009807307be115422d85bb07e20b0c092811301a602ec30580a10d22028c29e815502a606ec1fb840d05da13ac5bc846b02f101ce0a7809880cb33840af40559efa005a021c56f022d004e0098043000240e40958f4300aa004c00080432072017620581830d290156009815b0aa205640b240438026056c04c80430b86017400e809d094e005c02a87e280bb004c0ad80991b12361c522801302b6361c00b8055899a034a009c05504c600740448f8f0112016c02a807900ba004c032840500e5022600e807d013101e600e809900f201f6253811680f3007402a826310921f3c04c82a3022e0fcc209836708b212a424e8d91002e1ad435e80f50022026c2068161004101ce5768235163101965cf8235192501861ff85f480ab043402a80290b76049202ac5f7013201540328117048e2afc05d80610db2055c21140658952045a02ac10d0c1e026400b84ab0952016c3128c670b761fb478886610025014e2d984a70c49004e58e816b1971003e64b8405192500160af801500720a8c082810b000a022c7f2400b81ee05f44b740058016057c08580050089002e0af810b00a6004c00a8039000a0a8c15c815105d205cc7598d711e0a002c27284f501d2109c02a800f04510156365867f05b60422029c0050031004e0af80150072019400280f905460c0c5aa8115020a0b54166826303f601cc00982e900a6039c0c28eb3023611ec03e807900aa0e4c02d87ed013e04ba029c0050032057c16a8263002a00e408281fb054601cc00982e905b204547a08b55000a014c08d805580e600540af80391e822d5400282a300f202ec06986910d8210d411e884680a701540ad80890152014c5d58b6901222dba054cbcf17962f74048c1c907560512029c05300aa026403c8091181a02a46d280ab0062111c7278c4481532b4c3a3872f10ce313c81186c3138502467b685a10b5e16c41f38d4a81132f545c88c271ede336a03ecefd0a5e057c166847b0072041416a826303f60a8c00982e9022a3d045aa832105e6047408d4073802a057c16a826302b60a8c094843b022e08a2028c1050222022c04c40458296006a00ec0eb0131005600482a3013200440af80bf0875002604c80110546002400a808a8023038c04c40059c2600740ad80af0aa23d0c151815f007206ec028814302da0154131860f02123f7c1f58daf0b7200440228573093e145c002863d011201cc14c40119c26055c0aa8f431ce201f409683970d3a032c00840458572384c151815f015e00e40dd8f43012205d402d8551003a056c028814302da04242dc85a104c6183c6d783eb00aa011407381571c1a04fc31e82990152035c71384c90009035e28c856d01ae179409d40d7824e05c40bb819b0ee61e0c06b8f49179d035e7a880d716dd05de61f83ab184d05c65e18bdf01ae315a0b6cf4308ae06dc0a78090828703a42b88517012102be70981550546057c057843a81a30d0c04c40af9c26039c0a982a3001205c203ec0af01e500760bb815f1c26039c0d382d5054605840dd815705a2150c7a18e0d00aa014400e84e30a32145c17e807d0122053c074856d0bf2050c12f82f7015203440d14143846e) (q (ReplayFast.packedGroup 6 0x5400481bb02c206940078029005d00560108025054500367a1800d0089000e1af80028017186c00a40038006002c73880db001a3d0c09e400b801602e2001c01501aa005c00180190ad2013c380802720b1005e00680b48007006400e850f000603f400b80f08007006c05a8015003215a407781490a1e3d0c02780c301b2046404786410005007600f8ff1003215a400d8f43005a0074011801701f5008e00a80190ad2013c07e8017802a057c00b80f90119007e74980188037383400cc00d003d002e7a180c3001a1b8400d87010016006200dc01b002e00c200dc1310036005401180b501de203c3e8882d06820042018c1310089008e09880450dc215440138122803b0054078811f016d0056011800d002a05f47a1801c80430094709815f000a05540a98020805f056c01c8262802315440084007800e045a016c007007900a60038dae8047001c066401d800e25b200ac0071361004e151800502be384c00e80370101004677e802e8017375c0194007802a155c77e802f001a002c0148011004a004c0034011802a3acc0aa85571dfa001415181850062004200ac02b000a0a8c011802b0029008e011812880270d7c016400b8aae0c4c005803b005601042ab83f3082610242d983cd0c16183430790070662117c043839f003204d401f80bb10a61ae435980f2801700ec020802b0aae004c005860905720fc2005c557007600ac0208013001616ec1cf81250069004e230839f0672004c17d403f858604942098409109204d408982be80770a8c002801d006e04a201cc25d01a2085c00240378046007201ac179015a19245bc40318046063c09440178aa2005a017c0a5005e3d0c4ac4011802201440af400980560022010c03900460082017c17d001a266a015c067013100a62548098804f128c04c402581c20262011c077013100360068098800713f4001401f8032050200bc05b13120262009c07f1421003e1158262801b1cdc15c900101923bac79884f3001a121414486370a52018a006ceeb019205447098019200202ec006806704de045c01a400d82a2384c8008fc30009002e15c845e800f009404c80e5001e001c013801f0132002c61a800d002602b4202807d00b5004e0098023003e0094003800f178e02641578027012a011c006800b0ace00a40bc8017010a04e401587390d0a01ac80b83fd162d00ae02387830e9a0d1c0598c0502de09d40c84017801a004c04c8017022d00a62d9860900a63662013c00d00560034307800b07e600a2007c099001a003c013802b822e11640384027804a039200bc4a709520152007c02304760034003801f0026026400781e703c6073413d8c8b005e2c5c6dc851d0d7e010c00b400f8046007c012800709d608ec0058c930b62159c007808502722b34342400f801a009c22383ff000e008c009801f004a13ac11d800b192616c42b3804702020ff400785b32065009e0098023003e009400384eb013208ec0058c930b62159c06e8b79008e00c40068027191620dc39d806d07fa003c18f85b3041a005c2548060804f04e44508684804b004c01280df01310096003800d002609c40a3817904ee008c00f800b0ace00a45bc85b301320abc01d88d1004a30d46028403004e107c35f84130be5009e024802a804b08ec0178c9308960b3a011c01300462d2413b801300462d240058b9f000e2d6c2d8801f0ace2dac0e6827f174e36b47ab4023803e011c0058b9f000e2d6c2d885670026008c01281c7017a071c02385b100b610145d1820d018e2e4a012c00b173e003400f802507fa10140678ba2804b02640058b9f000e2d6c2d8800d003e159c02d84a70956005c08081e703c62e8c5c986bf0751008e6bc8098801b001c009802305f600040b3864304e60032011c00b000e00040128167003e159c00980270132037c0628047012a0954227826f004630ca015c77f1ead009e000800b000e00942d4801f0ace004c04c80df018a2d6c0b3800104da09cc5b5884d001900965cf82551869001e003800b00260094025805700510096009829d032e001c30b802504b21e5c3ec801f007e2dac024818900162e7c01583c70b7a01340e3820303fe2e8c5c982eb0fd610142e485a5088e1e043c387890c4a1ed439f87e70bfa00dc03780270bd21f942a58679071d012e2438013053a065c0038617004a09643ca880b003e00fc5b5804900162e7c01580df1692012c5d1840503b6016c03684ab0e7208c43c18f510cd5012e02b8012804b001c009801f007e009402580578406040a025c00b002600a404c80df17ae2f6417c8bcc804b004c00f800b0096011c01280070b7a00fc02c805b029a017402b8ced0272075c03487390f063d4420b8d2a80bb011c20281db1e8e1e1c39f8069026604e45f982d519d1016604c800b009600a403e800680af07fc081404b813202c400380e50026080c03e8083024100ee3808231045e14640214007807e007c0058013000200ec025802900ba05340248007080a015c04c8ba301be2f6404a826f00b20e340eb816f19da02cc16a82d70ea22fd42218d2c800f007c01f800b0096004c000803b005201740a68b9f1a32001c04c405d80ba2e7c63682f11a31017604c80df00ba22a43dc874100be2f645e681db0899017e04a810680bb2e8c8278b6a800f) (ReplayFast.packedGroup 0 0x2800700160004001801100190016006855102ca00ac1518013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22399 : (runProg 6 (evenMask 217) (s22399,get4 s22399 0) p22399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h70 h78 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R (R Z5486 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1849,Z7399,Z1849,Z1849⟩,(R u49 Z2688 49)⟩,⟨⟨Z182,Z4536,Z182,Z182⟩,⟨(R u87 Z1185 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2046,(R Z7569 u94 94),Z2046,Z2046⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4854 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1412,Z6781,Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z7755,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3264⟩,⟨⟨(R u16 Z787 16),Z5055,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u87 Z1603 87),(R Z6970 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2505 49),Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),(R (R Z5685 u62 62) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1879,(R Z7425 u94 94),Z1879,Z1879⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u65 Z239 65),Z4640,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 Z1214 56),(R (R Z5845 u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2082,Z7619,Z2082,Z2082⟩,Z3052⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1443 90),Z6825,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2278 107),(R Z7782 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R Z908 u26 26),Z5269,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1627,(R (R Z7003 u70 70) u94 94),Z1627,Z1627⟩,Z2522,Z3555⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4040 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,Z5738,Z1104,Z1104⟩,⟨(R u109 Z1925 109),Z7469,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2842 56)⟩,⟨⟨Z330,(R Z4735 u8 8),Z330,Z330⟩,⟨(R u90 Z1281 90),(R Z6052 u70 70),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2175,(R Z7659 u94 94),Z2175,Z2175⟩,Z3097⟩,⟨⟨Z605,Z4943,Z605,Z605⟩,⟨Z1468,Z6877,Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z7819,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R u87 Z980 87),(R (R Z5325 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z7033 u70 70),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2557 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z5774,Z1134,Z1134⟩,⟨(R Z1992 u70 70),Z7507,(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u56 Z2858 56)⟩,⟨⟨Z398,(R Z4791 u8 8),Z398,Z398⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6597 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2228 107),Z7708,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3211⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5023,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R Z6940 u70 70),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7849,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3434⟩,⟨⟨Z1002,Z5400,Z1002,Z1002⟩,⟨Z1778,Z7189,Z1778,Z1778⟩,(R u56 Z2645 56),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z5506 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1858,Z7407,Z1858,Z1858⟩,(R u113 Z2708 113)⟩,⟨⟨Z188,Z4560,Z188,Z188⟩,⟨(R u87 Z1189 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,Z7584,Z2050,Z2050⟩,(R u43 Z3005 43)⟩,⟨⟨(R u78 Z496 78),(R Z4860 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1420,Z6788,Z1420,Z1420⟩,⟨(R u43 Z2250 43),Z7765,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5205,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1607 87),(R Z6977 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2509 113),Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1071 87),Z5699,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1883,(R Z7444 u94 94),Z1883,Z1883⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z270 u8 8),Z4676,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u87 Z1229 87),Z5854,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2090,Z7639,Z2090,Z2090⟩,Z3067⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1449,Z6844,Z1449,Z1449⟩,⟨(R u45 Z2311 45),(R Z7787 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3318⟩,⟨⟨Z932,Z5276,Z932,Z932⟩,⟨(R u16 Z1637 16),(R (R Z7007 u70 70) u94 94),(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u49 Z2528 49),Z3599⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,Z5746,Z1108,Z1108⟩,⟨Z1950,Z7475,Z1950,Z1950⟩,(R u56 Z2846 56)⟩,⟨⟨(R u87 Z334 87),(R Z4746 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1306,(R (R Z6068 u70 70) u94 94),Z1306,Z1306⟩,⟨Z2202,Z7673,Z2202,Z2202⟩,Z3101⟩,⟨⟨(R Z616 u80 80),(R (R Z4950 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1477,(R (R Z6892 u70 70) u94 94),Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z7829,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3378⟩,⟨⟨Z990,(R (R Z5361 u62 62) u126 126),Z990,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7078,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2579 49),Z3675⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4252,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5781 u62 62) u126 126),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1996,Z7527,Z1996,Z1996⟩,(R u56 Z2862 56)⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R (R Z4797 u8 8) u62 62) u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1383,(R Z6716 u70 70),Z1383,Z1383⟩,⟨(R u107 Z2233 107),(R Z7734 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3235⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z5031,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1576,(R Z6945 u70 70),Z1576,Z1576⟩,Z2435,Z3462⟩,⟨⟨Z1006,(R (R Z5410 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1782,(R Z7229 u94 94),Z1782,Z1782⟩,Z2652,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z5662,Z1035,Z1035⟩,⟨Z1866,Z7413,Z1866,Z1866⟩,(R u113 Z2720 113)⟩,⟨⟨Z192,(R (R Z4584 u62 62) u126 126),Z192,Z192⟩,⟨(R u87 Z1193 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2057 56),(R Z7597 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4868 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1430,(R Z6797 u94 94),Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R Z7771 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5248,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),(R Z6981 u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2513 113),Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R (R Z5715 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1887,Z7452,Z1887,Z1887⟩,(R u56 Z2795 56)⟩,⟨⟨Z300,(R (R Z4704 u62 62) u126 126),Z300,Z300⟩,⟨(R u87 Z1235 87),Z5861,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2100 u120 120),Z7648,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3077⟩,⟨⟨Z565,(R (R (R Z4901 u8 8) u62 62) u126 126),Z565,Z565⟩,⟨(R u90 Z1453 90),(R Z6851 u94 94),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2315 109),(R Z7791 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩,⟨⟨(R Z959 u23 23),(R (R Z5290 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1647,(R Z7021 u70 70),Z1647,Z1647⟩,(R u49 Z2532 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,Z5758,Z1112,Z1112⟩,⟨Z1964,Z7483,Z1964,Z1964⟩,(R u56 Z2850 56)⟩,⟨⟨Z341,(R Z4773 u8 8),Z341,Z341⟩,⟨(R u90 Z1341 90),(R Z6316 u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2206,Z7679,Z2206,Z2206⟩,Z3105⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4992,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1506,(R Z6913 u70 70),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7837,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3385⟩,⟨⟨Z994,Z5377,Z994,Z994⟩,⟨Z1731,(R Z7098 u94 94),Z1731,Z1731⟩,(R u113 Z2604 113),Z3684⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4308 u62 62) u126 126),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1177 87),Z5789,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,(R Z7534 u94 94),Z2017,Z2017⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z437 65),(R Z4808 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1391,(R Z6726 u70 70),Z1391,Z1391⟩,⟨(R u107 Z2238 107),(R Z7738 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3244⟩,⟨⟨Z750,Z5039,Z750,Z750⟩,⟨Z1584,(R Z6959 u70 70),Z1584,Z1584⟩,(R Z2483 u80 80),Z3473⟩,⟨⟨Z1016,Z5451,Z1016,Z1016⟩,⟨(R u43 Z1793 43),Z7253,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2675 u120 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1039,Z5671,Z1039,Z1039⟩,⟨Z1875,Z7418,Z1875,Z1875⟩,(R u56 Z2737 56)⟩,⟨⟨(R u1 Z206 1),Z4604,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1199 87),Z5836,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2076,(R Z7601 u94 94),Z2076,Z2076⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1437 u26 26),(R Z6809 u94 94),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2274 107),(R Z7777 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3297⟩,⟨⟨(R Z904 u26 26),Z5258,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1617,(R Z6999 u70 70),Z1617,Z1617⟩,(R u113 Z2517 113),Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,(R (R Z5723 u62 62) u126 126),Z1100,Z1100⟩,⟨(R u45 Z1892 45),(R Z7456 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2831 87)⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4728,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1253 u120 120),(R (R Z5868 u62 62) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7655 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3089⟩,⟨⟨(R u16 Z582 16),Z4934,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1459,(R Z6855 u94 94),Z1459,Z1459⟩,⟨(R u109 Z2321 109),(R Z7796 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351⟩,⟨⟨(R u87 Z968 87),(R (R Z5305 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1669,(R Z7029 u70 70),Z1669,Z1669⟩,(R u113 Z2553 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4214,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1121,(R (R Z5766 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1983,Z7488,Z1983,Z1983⟩,(R u56 Z2854 56)⟩,⟨⟨(R u87 Z346 87),(R Z4781 u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1349 90),(R Z6458 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2223 43),Z7684,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5010 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),(R Z6936 u70 70),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7845,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3417⟩,⟨⟨Z998,Z5385,Z998,Z998⟩,⟨Z1755,(R Z7140 u94 94),Z1755,Z1755⟩,(R u113 Z2617 113),Z3713⟩⟩,⟨⟨⟨Z174,Z4496,Z174,Z174⟩,⟨(R u87 Z1181 87),Z5797,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,Z7552,Z2025,Z2025⟩,Z2949⟩,⟨⟨Z459,(R Z4844 u8 8),Z459,Z459⟩,⟨Z1408,Z6751,Z1408,Z1408⟩,⟨Z2242,Z7744,Z2242,Z2242⟩,Z3260⟩,⟨⟨(R Z775 u80 80),(R (R Z5045 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1599,(R Z6965 u70 70),Z1599,Z1599⟩,(R u49 Z2490 49),Z3493⟩,⟨⟨Z1023,(R (R Z5471 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u107 Z1828 107),(R Z7264 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2679 u120 120),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1028,(R (R Z5492 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1850,Z7401,Z1850,Z1850⟩,(R u49 Z2694 49)⟩,⟨⟨Z184,Z4544,Z184,Z184⟩,⟨(R u87 Z1186 87),Z5810,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2047,Z7573,Z2047,Z2047⟩,(R u90 Z2992 90)⟩,⟨⟨(R u78 Z486 78),(R Z4856 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1413,Z6783,Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z7759,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u16 Z796 16),(R (R Z5056 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1604,(R Z6972 u70 70),Z1604,Z1604⟩,(R u113 Z2506 113),Z3501⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R Z1064 u23 23),Z5690,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1880,Z7429,Z1880,Z1880⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R Z244 u70 70),(R (R Z4642 u62 62) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u56 Z1216 56),(R (R Z5850 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2084,Z7623,Z2084,Z2084⟩,Z3057⟩,⟨⟨(R u107 Z548 107),(R Z4884 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1445,(R Z6830 u94 94),Z1445,Z1445⟩,⟨Z2294,(R Z7783 u94 94),Z2294,Z2294⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u90 Z920 90),Z5270,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1630,(R (R Z7004 u70 70) u94 94),Z1630,Z1630⟩,(R u49 Z2524 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5740,Z1105,Z1105⟩,⟨(R u109 Z1930 109),Z7470,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2843 56)⟩,⟨⟨Z331,(R Z4740 u8 8),Z331,Z331⟩,⟨(R u90 Z1283 90),(R Z6054 u70 70),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2176,Z7668,Z2176,Z2176⟩,Z3098⟩,⟨⟨Z611,Z4945,Z611,Z611⟩,⟨Z1471,Z6880,Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z7823,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R u87 Z981 87),Z5353,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1676 u80 80),(R Z7035 u70 70),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u113 Z2558 113),Z3656⟩⟩,⟨⟨⟨Z139,Z4244,Z139,Z139⟩,⟨(R (R Z1142 u70 70) u94 94),Z5776,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1993 u70 70),Z7508,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u56 Z2859 56)⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4792 u8 8),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1362,(R Z6598 u94 94),Z1362,Z1362⟩,⟨(R u107 Z2229 107),Z7718,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3220⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z5024,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1572,(R Z6941 u70 70),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7851,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3436⟩,⟨⟨Z1003,(R (R Z5401 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1779,(R Z7193 u94 94),Z1779,Z1779⟩,(R u56 Z2646 56),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R (R Z5508 u62 62) u126 126),Z1032,Z1032⟩,⟨Z1859,Z7408,Z1859,Z1859⟩,(R u113 Z2712 113)⟩,⟨⟨Z189,Z4570,Z189,Z189⟩,⟨(R u87 Z1190 87),Z5818,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,(R Z7588 u94 94),Z2051,Z2051⟩,(R u43 Z3009 43)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4863 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1421,Z6789,Z1421,Z1421⟩,⟨(R u43 Z2251 43),Z7767,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5206 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,(R Z6978 u70 70),Z1608,Z1608⟩,(R u113 Z2510 113),Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1072 87),(R (R Z5700 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,Z7448,Z1884,Z1884⟩,Z2787⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4688 u62 62) u126 126),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u87 Z1230 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,(R Z7643 u94 94),Z2093,Z2093⟩,Z3070⟩,⟨⟨(R u107 Z557 107),(R Z4895 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1450 90),(R Z6848 u94 94),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2312 45),(R Z7788 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3319⟩,⟨⟨Z936,Z5282,Z936,Z936⟩,⟨(R u16 Z1639 16),(R (R Z7008 u70 70) u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u49 Z2529 49),Z3603⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,Z5753,Z1109,Z1109⟩,⟨Z1956,Z7479,Z1956,Z1956⟩,(R u56 Z2847 56)⟩,⟨⟨Z335,(R Z4748 u8 8),Z335,Z335⟩,⟨(R u90 Z1335 90),Z6302,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2203,Z7674,Z2203,Z2203⟩,Z3102⟩,⟨⟨(R Z617 u80 80),Z4961,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1480,(R Z6897 u70 70),Z1480,Z1480⟩,⟨(R u45 Z2334 45),Z7832,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3380⟩,⟨⟨Z991,Z5368,Z991,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7081,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2588 49),Z3680⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4280,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5782,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2006,(R Z7531 u94 94),Z2006,Z2006⟩,(R u56 Z2864 56)⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4798 u8 8),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1384,(R Z6719 u70 70),Z1384,Z1384⟩,⟨(R u107 Z2234 107),(R Z7735 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3236⟩,⟨⟨Z724,Z5033,Z724,Z724⟩,⟨Z1578,(R (R Z6950 u70 70) u94 94),Z1578,Z1578⟩,Z2456,Z3463⟩,⟨⟨Z1007,(R (R Z5415 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1784,Z7233,Z1784,Z1784⟩,Z2663,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,Z5667,Z1036,Z1036⟩,⟨Z1869,(R Z7414 u94 94),Z1869,Z1869⟩,(R u113 Z2726 113)⟩,⟨⟨Z193,Z4588,Z193,Z193⟩,⟨(R u87 Z1194 87),(R (R Z5830 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2061 56),(R Z7598 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z503 78),(R Z4869 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1431,Z6801,Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R Z7772 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3283⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5255,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),(R (R Z6992 u70 70) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2514 113),Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3984 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1097,Z5716,Z1097,Z1097⟩,⟨Z1888,(R Z7453 u94 94),Z1888,Z1888⟩,(R Z2813 u23 23)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4706,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1239,(R (R Z5862 u62 62) u126 126),Z1239,Z1239⟩,⟨(R Z2101 u120 120),Z7651,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3078⟩,⟨⟨(R u16 Z576 16),(R Z4902 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1454 90),(R Z6852 u94 94),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2316 109),(R Z7792 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328⟩,⟨⟨Z960,Z5293,Z960,Z960⟩,⟨Z1656,(R Z7023 u70 70),Z1656,Z1656⟩,(R u113 Z2549 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R (R Z5759 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1972,Z7484,Z1972,Z1972⟩,(R u56 Z2851 56)⟩,⟨⟨(R u87 Z342 87),(R Z4774 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1342 90),Z6346,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2212 43),Z7681,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4997,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1507,(R Z6932 u70 70),Z1507,Z1507⟩,⟨(R u109 Z2360 109),Z7839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3388⟩,⟨⟨Z995,Z5379,Z995,Z995⟩,⟨Z1742,Z7114,Z1742,Z1742⟩,(R u113 Z2605 113),Z3707⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4362 u62 62) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1178 87),Z5791,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,(R Z7535 u94 94),Z2018,Z2018⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),(R Z4810 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z6727 u70 70),Z1393,Z1393⟩,⟨(R u107 Z2239 107),(R Z7739 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3246⟩,⟨⟨(R Z772 u80 80),(R (R Z5040 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1585,(R Z6961 u70 70),Z1585,Z1585⟩,(R Z2484 u80 80),Z3488⟩,⟨⟨Z1018,(R (R Z5452 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1807,(R Z7258 u94 94),Z1807,Z1807⟩,(R Z2676 u120 120),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1040,Z5675,Z1040,Z1040⟩,⟨Z1876,Z7419,Z1876,Z1876⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z231 65),Z4612,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1200 87),(R (R Z5837 u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2077,(R Z7602 u94 94),Z2077,Z2077⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z522 43),(R Z4876 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1440 90),Z6813,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2275 107),(R Z7778 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3300⟩,⟨⟨(R Z905 u26 26),(R (R Z5266 u62 62) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u87 Z1618 87),(R Z7000 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2518 113),Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z5729,Z1101,Z1101⟩,⟨(R u45 Z1898 45),(R Z7457 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u87 Z2833 87)⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4730 u62 62) u126 126),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1254,(R (R Z5872 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7656 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3093⟩,⟨⟨Z589,(R (R Z4935 u62 62) u126 126),Z589,Z589⟩,⟨Z1464,Z6864,Z1464,Z1464⟩,⟨(R u109 Z2323 109),Z7803,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨(R u87 Z969 87),(R (R Z5310 u62 62) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z7030 u70 70),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2554 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,Z5769,Z1122,Z1122⟩,⟨Z1986,(R Z7492 u94 94),Z1986,Z1986⟩,(R u56 Z2855 56)⟩,⟨⟨Z385,(R (R (R Z4782 u8 8) u62 62) u126 126),Z385,Z385⟩,⟨(R u90 Z1353 90),(R Z6460 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2224 43),Z7687,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),Z5013,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),(R (R Z6937 u70 70) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7846,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3420⟩,⟨⟨Z999,(R (R Z5388 u62 62) u126 126),Z999,Z999⟩,⟨Z1756,(R Z7141 u94 94),Z1756,Z1756⟩,Z2626,Z3716⟩⟩,⟨⟨⟨Z176,Z4516,Z176,Z176⟩,⟨(R u87 Z1182 87),(R (R Z5800 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2032,Z7553,Z2032,Z2032⟩,Z2975⟩,⟨⟨Z463,(R Z4846 u8 8),Z463,Z463⟩,⟨Z1409,(R Z6755 u94 94),Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z7748,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3261⟩,⟨⟨Z776,Z5048,Z776,Z776⟩,⟨(R u87 Z1600 87),(R Z6966 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2491 49),Z3495⟩,⟨⟨Z1024,Z5476,Z1024,Z1024⟩,⟨Z1833,Z7274,Z1833,Z1833⟩,(R Z2680 u120 120),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,(R (R Z5497 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1853,(R Z7402 u94 94),Z1853,Z1853⟩,(R u49 Z2699 49)⟩,⟨⟨Z185,(R (R Z4548 u62 62) u126 126),Z185,Z185⟩,⟨(R u87 Z1187 87),(R (R Z5814 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2048,Z7574,Z2048,Z2048⟩,(R Z2993 u126 126)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z4857 u8 8) u62 62) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1418,(R Z6784 u94 94),Z1418,Z1418⟩,⟨(R u43 Z2248 43),Z7760,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3270⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5198,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1605,(R (R Z6973 u70 70) u94 94),Z1605,Z1605⟩,(R u113 Z2507 113),Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),Z5695,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1881,Z7430,Z1881,Z1881⟩,(R Z2783 u120 120)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4644 u62 62) u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u56 Z1219 56),Z5851,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2086,Z7626,Z2086,Z2086⟩,Z3063⟩,⟨⟨(R u107 Z551 107),(R Z4886 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1446,(R Z6839 u94 94),Z1446,Z1446⟩,⟨(R u45 Z2306 45),(R Z7784 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨Z921,Z5271,Z921,Z921⟩,⟨(R u16 Z1631 16),(R (R Z7005 u70 70) u94 94),(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u49 Z2525 49),Z3575⟩⟩,⟨⟨⟨Z88,(R (R (R Z4044 u8 8) u62 62) u126 126),Z88,Z88⟩,⟨Z1106,(R (R Z5741 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u109 Z1931 109),Z7473,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2844 56)⟩,⟨⟨(R u87 Z332 87),(R Z4741 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1284 90),(R Z6056 u70 70),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2177,Z7669,Z2177,Z2177⟩,Z3099⟩,⟨⟨(R Z612 u80 80),Z4947,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1472,Z6882,Z1472,Z1472⟩,⟨(R u109 Z2328 109),Z7824,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨Z986,Z5358,Z986,Z986⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7036 u70 70),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u49 Z2576 49),Z3671⟩⟩,⟨⟨⟨Z141,(R (R Z4246 u62 62) u126 126),Z141,Z141⟩,⟨(R Z1143 u94 94),(R (R Z5777 u62 62) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1994 u70 70),(R Z7522 u94 94),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u56 Z2860 56)⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4794 u8 8),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1365,(R Z6599 u94 94),Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z7726,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3232⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z5026,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1573,(R Z6942 u70 70),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7852,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3437⟩,⟨⟨Z1004,Z5403,Z1004,Z1004⟩,⟨Z1780,Z7217,Z1780,Z1780⟩,(R u56 Z2647 56),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1033,Z5653,Z1033,Z1033⟩,⟨Z1862,Z7410,Z1862,Z1862⟩,(R u113 Z2713 113)⟩,⟨⟨Z190,Z4572,Z190,Z190⟩,⟨(R u87 Z1191 87),Z5820,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2052 56),Z7592,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1422,Z6794,Z1422,Z1422⟩,⟨(R u43 Z2252 43),(R Z7769 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3274⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5220 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1609 87),(R Z6979 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2511 113),Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,Z5701,Z1093,Z1093⟩,⟨Z1885,Z7449,Z1885,Z1885⟩,(R u56 Z2789 56)⟩,⟨⟨(R Z272 u14 14),Z4700,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1232 87),Z5856,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2096 u120 120),Z7644,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3073⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1451 90),(R Z6849 u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2313 109),(R Z7789 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321⟩,⟨⟨(R Z957 u23 23),(R (R Z5283 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u16 Z1641 16),(R Z7012 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u49 Z2530 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,Z5754,Z1110,Z1110⟩,⟨Z1959,Z7481,Z1959,Z1959⟩,(R u56 Z2848 56)⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1336 90),Z6304,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2204,Z7675,Z2204,Z2204⟩,Z3103⟩,⟨⟨Z618,Z4963,Z618,Z618⟩,⟨Z1483,(R Z6905 u70 70),Z1483,Z1483⟩,⟨(R u109 Z2356 109),Z7833,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3382⟩,⟨⟨Z992,Z5370,Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7086 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2602 113),Z3682⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4304,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1175 87),(R (R Z5786 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2012,(R Z7532 u94 94),Z2012,Z2012⟩,(R u56 Z2865 56)⟩,⟨⟨(R u1 Z414 1),(R Z4804 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R (R Z6722 u70 70) u94 94),Z1385,Z1385⟩,⟨(R u107 Z2235 107),(R Z7736 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3237⟩,⟨⟨(R u16 Z729 16),(R (R Z5034 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1579,(R Z6955 u70 70),Z1579,Z1579⟩,Z2478,Z3465⟩,⟨⟨Z1008,Z5416,Z1008,Z1008⟩,⟨(R u43 Z1789 43),Z7234,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2669,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z5669,Z1037,Z1037⟩,⟨Z1870,Z7415,Z1870,Z1870⟩,Z2731⟩,⟨⟨(R u1 Z195 1),Z4592,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1195 87),Z5831,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2063 56),(R Z7599 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4871 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1432,Z6802,Z1432,Z1432⟩,⟨(R u107 Z2272 107),(R Z7775 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5256 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1615 87),(R Z6996 u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2515 113),Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1098,Z5720,Z1098,Z1098⟩,⟨Z1889,(R Z7454 u94 94),Z1889,Z1889⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z322 u8 8),Z4708,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1241,(R (R Z5866 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7653 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3083⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1457,(R Z6853 u94 94),Z1457,Z1457⟩,⟨(R u109 Z2317 109),(R Z7793 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3335⟩,⟨⟨(R Z962 u23 23),(R (R Z5296 u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1658,(R Z7026 u70 70),Z1658,Z1658⟩,(R u113 Z2551 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4116 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5763,Z1114,Z1114⟩,⟨Z1975,Z7485,Z1975,Z1975⟩,(R u56 Z2852 56)⟩,⟨⟨(R u87 Z343 87),(R Z4778 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1347 90),Z6404,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2213 43),Z7682,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4999,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1513 u94 94),(R Z6933 u70 70),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7843,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3412⟩,⟨⟨Z996,(R (R Z5380 u62 62) u126 126),Z996,Z996⟩,⟨Z1753,Z7117,Z1753,Z1753⟩,(R u113 Z2612 113),Z3708⟩⟩,⟨⟨⟨Z172,(R (R Z4364 u62 62) u126 126),Z172,Z172⟩,⟨(R u87 Z1179 87),Z5793,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,(R Z7536 u94 94),Z2020,Z2020⟩,Z2942⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,(R Z6730 u70 70),Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R Z7740 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3252⟩,⟨⟨(R Z773 u80 80),Z5042,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1588,(R (R Z6962 u70 70) u94 94),Z1588,Z1588⟩,(R Z2485 u80 80),Z3489⟩,⟨⟨Z1019,Z5459,Z1019,Z1019⟩,⟨(R u107 Z1815 107),(R Z7260 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2677 u120 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5678 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1877,Z7420,Z1877,Z1877⟩,Z2770⟩,⟨⟨(R u65 Z232 65),(R (R Z4616 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z5840,Z1201,Z1201⟩,⟨Z2079,(R Z7604 u94 94),Z2079,Z2079⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z531 43),(R Z4878 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1441 90),(R Z6820 u94 94),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2276 107),(R Z7779 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3309⟩,⟨⟨Z906,Z5267,Z906,Z906⟩,⟨Z1621,(R (R Z7001 u70 70) u94 94),Z1621,Z1621⟩,(R u113 Z2520 113),Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z5730 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R Z7458 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z326 u23 23),(R (R Z4732 u62 62) u126 126),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1276 u26 26),(R Z6042 u70 70),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7657 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3095⟩,⟨⟨Z593,Z4940,Z593,Z593⟩,⟨Z1466,Z6869,Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z7811,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨Z970,(R (R Z5312 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1673 u94 94),(R Z7031 u70 70),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2555 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4220,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1125,Z5771,Z1125,Z1125⟩,⟨Z1990,Z7497,Z1990,Z1990⟩,(R u56 Z2856 56)⟩,⟨⟨Z386,(R Z4783 u8 8),Z386,Z386⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z6586 u94 94),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2225 43),(R Z7701 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),Z5018,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),(R Z6938 u70 70),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7847,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3432⟩,⟨⟨Z1000,Z5394,Z1000,Z1000⟩,⟨Z1769,(R Z7144 u94 94),Z1769,Z1769⟩,Z2628,Z3718⟩⟩,⟨⟨⟨Z179,Z4524,Z179,Z179⟩,⟨(R u87 Z1183 87),Z5804,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2043,Z7560,Z2043,Z2043⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4847 u8 8) u62 62) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1410,Z6760,Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z7749,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3262⟩,⟨⟨(R u16 Z783 16),(R (R Z5049 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1601,(R Z6967 u70 70),Z1601,Z1601⟩,(R u49 Z2495 49),Z3496⟩,⟨⟨Z1025,Z5478,Z1025,Z1025⟩,⟨Z1837,Z7286,Z1837,Z1837⟩,Z2681,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R (R Z5501 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1856,Z7406,Z1856,Z1856⟩,Z2705⟩,⟨⟨Z186,Z4552,Z186,Z186⟩,⟨(R u87 Z1188 87),Z5815,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2049,Z7577,Z2049,Z2049⟩,Z2999⟩,⟨⟨(R u78 Z492 78),(R Z4858 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,Z6786,Z1419,Z1419⟩,⟨(R u43 Z2249 43),Z7762,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3271⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5199,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1606 87),(R Z6975 u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2508 113),Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1882,Z7433,Z1882,Z1882⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4668 u62 62) u126 126),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z5852 u62 62) u126 126),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2088,Z7629,Z2088,Z2088⟩,Z3065⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1447,Z6843,Z1447,Z1447⟩,⟨(R u45 Z2309 45),(R Z7786 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3317⟩,⟨⟨(R u90 Z927 90),(R (R Z5275 u62 62) u126 126),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1633 16),(R (R Z7006 u70 70) u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u49 Z2526 49),Z3585⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4048 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z5745 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1943,Z7474,Z1943,Z1943⟩,(R u56 Z2845 56)⟩,⟨⟨Z333,(R Z4745 u8 8),Z333,Z333⟩,⟨(R u90 Z1287 90),(R (R Z6066 u70 70) u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2178,Z7672,Z2178,Z2178⟩,Z3100⟩,⟨⟨(R Z614 u80 80),Z4949,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1473,(R Z6886 u70 70),Z1473,Z1473⟩,⟨(R u45 Z2330 45),Z7826,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3375⟩,⟨⟨Z989,Z5360,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7073 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2578 49),Z3672⟩⟩,⟨⟨⟨Z161,(R (R Z4248 u62 62) u126 126),Z161,Z161⟩,⟨(R (R Z1145 u70 70) u94 94),Z5780,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),Z7526,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u56 Z2861 56)⟩,⟨⟨(R Z402 u70 70),(R Z4796 u8 8),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1371,(R Z6600 u94 94),Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z7729,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3234⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z5027 u62 62) u126 126),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1575,(R Z6943 u70 70),Z1575,Z1575⟩,(R u109 (R u107 Z2421 107) 109),Z3460⟩,⟨⟨Z1005,(R (R Z5406 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1781,(R Z7218 u94 94),Z1781,Z1781⟩,Z2648,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z5658,Z1034,Z1034⟩,⟨Z1863,Z7411,Z1863,Z1863⟩,(R u113 Z2714 113)⟩,⟨⟨Z191,(R (R Z4582 u62 62) u126 126),Z191,Z191⟩,⟨(R u87 Z1192 87),(R (R Z5821 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2055 56),Z7593,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u90 Z499 90),(R Z4867 u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,Z6796,Z1423,Z1423⟩,⟨(R u107 Z2269 107),(R Z7770 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5247,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,(R Z6980 u70 70),Z1610,Z1610⟩,(R u113 Z2512 113),Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5707 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1886,Z7451,Z1886,Z1886⟩,(R u56 Z2790 56)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4702 u62 62) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u87 Z1233 87),(R (R Z5860 u62 62) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2099 u120 120),Z7645,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3075⟩,⟨⟨Z559,(R Z4897 u8 8),Z559,Z559⟩,⟨(R u90 Z1452 90),(R Z6850 u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2314 109),(R Z7790 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3322⟩,⟨⟨(R Z958 u23 23),Z5289,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u16 Z1642 16),(R Z7018 u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u49 Z2531 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,Z5756,Z1111,Z1111⟩,⟨Z1962,Z7482,Z1962,Z1962⟩,(R u56 Z2849 56)⟩,⟨⟨(R u87 Z340 87),(R Z4768 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1337 90),(R Z6314 u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2205,Z7678,Z2205,Z2205⟩,Z3104⟩,⟨⟨(R u45 Z634 45),(R (R Z4964 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1505,(R (R Z6908 u70 70) u94 94),Z1505,Z1505⟩,⟨(R u109 Z2357 109),Z7834,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3384⟩,⟨⟨Z993,Z5374,Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7094,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2603 113),Z3683⟩⟩,⟨⟨⟨Z165,(R (R Z4306 u62 62) u126 126),Z165,Z165⟩,⟨(R u87 Z1176 87),(R (R Z5788 u62 62) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2015,(R Z7533 u94 94),Z2015,Z2015⟩,(R u56 Z2866 56)⟩,⟨⟨(R u65 Z434 65),(R Z4806 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z6724 u70 70),Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R Z7737 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3242⟩,⟨⟨(R u16 Z732 16),Z5037,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1582,(R Z6958 u70 70),Z1582,Z1582⟩,Z2482,Z3470⟩,⟨⟨Z1009,(R (R Z5417 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u43 Z1792 43),(R Z7248 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2674,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z5670 u62 62) u126 126),Z1038,Z1038⟩,⟨Z1873,Z7417,Z1873,Z1873⟩,Z2734⟩,⟨⟨(R u1 Z200 1),Z4602,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1197 87),(R (R Z5835 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2066 56),(R Z7600 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,(R Z4873 u8 8),Z512,Z512⟩,⟨Z1433,Z6808,Z1433,Z1433⟩,⟨(R u107 Z2273 107),(R Z7776 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3296⟩,⟨⟨Z883,Z5257,Z883,Z883⟩,⟨(R u87 Z1616 87),(R Z6997 u70 70),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2516 113),Z3533⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1099,Z5722,Z1099,Z1099⟩,⟨Z1890,(R Z7455 u94 94),Z1890,Z1890⟩,(R u87 Z2829 87)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4724 u62 62) u126 126),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1244,Z5867,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7654 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3087⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨Z1458,(R Z6854 u94 94),Z1458,Z1458⟩,⟨(R u109 Z2320 109),(R Z7795 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨(R u87 Z967 87),(R (R Z5301 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1660,(R Z7027 u70 70),Z1660,Z1660⟩,(R u113 Z2552 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,Z5765,Z1115,Z1115⟩,⟨Z1981,Z7487,Z1981,Z1981⟩,(R u56 Z2853 56)⟩,⟨⟨(R u87 Z345 87),(R Z4779 u8 8),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1348 90),(R Z6416 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2222 43),Z7683,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5000 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1514 u94 94),(R Z6934 u70 70),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7844,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3415⟩,⟨⟨Z997,Z5382,Z997,Z997⟩,⟨Z1754,(R Z7138 u94 94),Z1754,Z1754⟩,(R u113 Z2614 113),Z3712⟩⟩,⟨⟨⟨Z173,Z4476,Z173,Z173⟩,⟨(R u87 Z1180 87),(R (R Z5794 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,(R Z7538 u94 94),Z2021,Z2021⟩,Z2946⟩,⟨⟨Z455,(R Z4839 u8 8),Z455,Z455⟩,⟨Z1407,(R Z6739 u94 94),Z1407,Z1407⟩,⟨(R u107 Z2241 107),Z7743,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3258⟩,⟨⟨(R Z774 u80 80),Z5044,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1591,(R Z6963 u70 70),Z1591,Z1591⟩,(R Z2486 u80 80),Z3491⟩,⟨⟨Z1022,(R (R Z5462 u62 62) u126 126),Z1022,Z1022⟩,⟨(R u107 Z1819 107),(R Z7261 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2678,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z5684,Z1051,Z1051⟩,⟨Z1878,Z7422,Z1878,Z1878⟩,Z2779⟩,⟨⟨(R u65 Z237 65),Z4632,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1212,(R (R Z5841 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2080,Z7608,Z2080,Z2080⟩,Z3047⟩,⟨⟨(R u107 Z545 107),(R Z4880 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1442 90),Z6824,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2277 107),(R Z7781 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R Z907 u26 26),Z5268,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,(R (R Z7002 u70 70) u94 94),Z1625,Z1625⟩,(R u113 Z2521 113),Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5733,Z1103,Z1103⟩,⟨(R u109 Z1924 109),(R Z7460 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u87 Z329 87),(R Z4734 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1278 u26 26),(R Z6044 u70 70),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2155,(R Z7658 u94 94),Z2155,Z2155⟩,Z3096⟩,⟨⟨Z599,Z4942,Z599,Z599⟩,⟨Z1467,Z6875,Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z7818,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R u87 Z979 87),Z5324,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z7032 u70 70),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u113 Z2556 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R Z5772 u62 62) u126 126),Z1128,Z1128⟩,⟨(R Z1991 u70 70),(R Z7503 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u56 Z2857 56)⟩,⟨⟨Z389,(R Z4790 u8 8),Z389,Z389⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z6588 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2226 107),(R Z7704 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R Z5019 u62 62) u126 126),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1521,(R Z6939 u70 70),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7848,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3433⟩,⟨⟨Z1001,(R (R Z5395 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1770,Z7171,Z1770,Z1770⟩,(R u56 Z2633 56),Z3719⟩⟩,⟨⟨⟨Z180,Z4534,Z180,Z180⟩,⟨(R u87 Z1184 87),(R (R Z5805 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2044,Z7563,Z2044,Z2044⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4849 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1411,Z6779,Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z7750,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3263⟩,⟨⟨(R u16 Z784 16),(R (R Z5054 u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1602,(R Z6968 u70 70),Z1602,Z1602⟩,(R u49 Z2496 49),Z3498⟩,⟨⟨Z1026,(R (R Z5479 u62 62) u126 126),Z1026,Z1026⟩,⟨Z1841,Z7289,Z1841,Z1841⟩,(R u49 Z2682 49),Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22399 ok22399)
