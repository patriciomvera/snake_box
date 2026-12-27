import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s30043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 10478164980977407000588) (lf 9371846788543219826704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 138550679928886) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 93467615510536) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926016521) (lf 107212047613968) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 7822257240352062128152) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 9371864822732938641460) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 936826794798612494) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 12214255651) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 131953878056988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1080980471687053376) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523833459) (lf 792724800862027814) (lf 8523833459) (lf 8523833459))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405017) (lf 1080980469405351966) (lf 12282405017) (lf 12282405017)) (node (lf 6510288969) (lf 1310803) (lf 6510288969) (lf 6510288969)) (lf 3293461))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 8191075032088930599054) (lf 900803493189877784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 138551351017536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 8781289767206029213708) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 900827138058944536) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 9298113859841822457880) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 9371783759039157452854) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 11007164452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927820697673220230) (lf 15033983072) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 1135023662652096540) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 9371954907919625748556) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980599021) (lf 129753781469226) (lf 16980599021) (lf 16980599021))) (node (node (lf 810731505810817156) (lf 131956429316192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 138549740404776) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 11811840048) (lf 1810587) (lf 1810587)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453030032) (lf 9371657641756916432920) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302198343) (lf 139651802185806) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 8707628891700623392780) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 109964249595932) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 900812289282998300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898132620) (lf 9371954895824997842998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374734) (lf 13154648132) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 88520417992845) (lf 837769590141796387) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 116558836432926) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 14966587475) (lf 1728707) (lf 1728707)) (node (lf 2089185) (lf 114361960628286) (lf 2089185) (lf 2089185))) (node (node (lf 12282159251) (lf 131951059238928) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 8265096200508301541416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 15839518828) (lf 6241820749) (lf 6241820749)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 123155503644696) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 9371765743541136310324) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 882793497424855054) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000833945388945089052676) (lf 954849988058570782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 15033171996) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717255) (lf 1135039059975962682) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329415253) (lf 7010555471708161441828) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114909770817673) (lf 954865386523361338) (lf 114909770817673) (lf 114909770817673)) (node (lf 12148056213) (lf 8264961087021922041886) (lf 12148056213) (lf 12148056213)) (node (lf 680007) (lf 14966423564) (lf 680007) (lf 680007)) (lf 3293443)) (node (node (lf 720660063086346376) (lf 16107307024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309471) (lf 102266661453876) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3359055) (lf 548875) (lf 548875)) (node (lf 1302559) (lf 1080977169930895376) (lf 1302559) (lf 1302559)) (node (lf 1581217) (lf 112162668904506) (lf 1581217) (lf 1581217)) (node (lf 1876163) (lf 104462731952136) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869319544422404) (lf 878300893047848976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 7379562404179991855128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 1080987067951611956) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 936836693356052500) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789794823) (lf 12482797626) (lf 43432789794823) (lf 43432789794823)) (node (lf 1450033) (lf 954868679756480540) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 9371954901322555981888) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980599027) (lf 114360350015526) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496389) (lf 1144024267454660680) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282306713) (lf 9371954882630858309662) (lf 12282306713) (lf 12282306713)) (node (lf 761931) (lf 116011228725310) (lf 761931) (lf 761931)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 1134990677302804504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 16107765832) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 792721504743063564) (lf 7852630117) (lf 7852630117))) (node (node (lf 6198790635083801870468) (lf 1135014318682636312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653543) (lf 9371954879332323426328) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 8265006136212335362102) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538450182222) (lf 11141382182) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (node (lf 864788446778294416) (lf 1144052852273938460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085524113) (lf 9371900865823608832078) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902529118) (lf 107763951239216) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954862087250813060) (lf 139654084190334) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909018) (lf 8264952085320225423400) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728715) (lf 122607358509104) (lf 1728715) (lf 1728715)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 9297915701458217795608) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 139652204838996) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 104463000387596) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 16107724828) (lf 13624270987) (lf 13624270987)) (node (lf 837764100167843978) (lf 11543085084) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61028331806735) (lf 1080969476167958586) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107217) (lf 15973220462) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 97316511015049) (lf 864791194952532022) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273753084066) (lf 139648580960286) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 950349690455752712) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072801) (lf 114362363281476) (lf 2072801) (lf 2072801))) (node (node (lf 1253401) (lf 9371657637358869921808) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 100067101294636) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 116011228266558) (lf 6241755165) (lf 6241755165)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699792580) (lf 9371783757939645825076) (lf 114362699792580) (lf 114362699792580)) (node (lf 16846266603) (lf 91268994875406) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 131954482855966) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 819754091852234780) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 7822320312737077985344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 107763145932836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 918839882200645667) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680279) (lf 1080966175753977886) (lf 34638307680279) (lf 34638307680279)) (node (lf 581655) (lf 14161133582) (lf 581655) (lf 581655)) (lf 3178761)) (node (node (lf 1946378251) (lf 9371756716550672252944) (lf 1946378251) (lf 1946378251)) (node (lf 864796144299327646) (lf 123157382692916) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 10738532360) (lf 1843297) (lf 1843297)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 1135039057157390352) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 138550948364346) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454791) (lf 1144021517400522768) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 9371810764144247308312) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1144046258828066868) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 96766955749396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113809185431691) (lf 12885450816) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416572945) (lf 918844280247222300) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 9371864833728054919240) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114816747) (lf 855775195645329446) (lf 17114816747) (lf 17114816747))) (node (node (lf 46732801187861) (lf 131955087138892) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148088985) (lf 98967321215016) (lf 12148088985) (lf 12148088985)) (node (lf 679963) (lf 14161313828) (lf 679963) (lf 679963)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 6641539518842936737816) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399558) (lf 1335324) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 756691601501437980) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323533) (lf 8265060179407863906358) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090831) (lf 11409817642) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854089) (lf 17047249022) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 7600815249972386922526) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 9298167936022699835476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 115457101795695841518534718) (lf 130853695766576) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677910023) (lf 7084234350616960499728) (lf 1677910023) (lf 1677910023)) (node (lf 105015911276715) (lf 9371765736944066543656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 14161526846) (lf 1663131) (lf 1663131)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 16913399932) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760168) (lf 129751768203276) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1155085) (lf 878300893987373086) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 12080021532) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 9371864826031473524794) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177937) (lf 91270471270436) (lf 16175177937) (lf 16175177937))) (node (node (lf 114910844559503) (lf 954870335600754742) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 1080962877219045406) (lf 1482805) (lf 1482805)) (node (lf 120960574963908) (lf 9127485448) (lf 120960574963908) (lf 120960574963908)) (node (lf 1843393) (lf 13959495760) (lf 1843393) (lf 1843393))) (node (node (lf 1261056275853262856) (lf 98965710602256) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823350956087) (lf 16107536428) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 14160920680) (lf 14832804045) (lf 14832804045)) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113757855906) (lf 9371756720948718764056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699776136) (lf 8265006135112823734324) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943819) (lf 97866064740366) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 11274838056) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 1144013269854748700) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092016033906830) (lf 8265060184905422045248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724904574675183108148) (lf 130852890460196) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7674638256168252833928) (lf 954870336271843392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292339) (lf 7600959365160463040542) (lf 12819292339) (lf 12819292339)) (node (lf 1728663) (lf 950349691261059092) (lf 1728663) (lf 1728663)) (lf 3326217)) (node (node (lf 10671579283) (lf 7084387473004291375120) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287656606) (lf 102266795671606) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 88521357582479) (lf 774702701744455704) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 113262583201856) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 720654015100207116) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 9371864807339775852568) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 7527109351664846848054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 129752305074196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369129474381381648) (lf 1008919572671741980) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 132505178595473) (lf 1144046260170244168) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372081034555501134010) (lf 104465013653546) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581225) (lf 113260972589096) (lf 1581225) (lf 1581225)) (node (lf 1827037) (lf 14161330214) (lf 1827037) (lf 1827037)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837821472912) (lf 7822131139562495524888) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 116562057658446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 100066497314844) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 11274616860) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 8265096208204882935862) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773485263) (lf 936845490254381104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361882121) (lf 918841538447507508) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 98966650126366) (lf 102816619602099) (lf 102816619602099)) (node (lf 696403) (lf 9372081013107238862932) (lf 696403) (lf 696403)) (node (lf 1148555359906676926) (lf 104465550524466) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671562903) (lf 9663905808) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 8265006128515753967656) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 14161674320) (lf 6510321749) (lf 6510321749)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 109961363914776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353596925313064) (lf 81373390077966) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 42333143965709) (lf 878301993499017246) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416811) (lf 13422362652) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644899552838074382) (lf 9371900854828492554298) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919390896) (lf 6494019616045590200356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 97317584773261) (lf 1144014371850010678) (lf 97317584773261) (lf 97317584773261)) (node (lf 64324987297813) (lf 7379517371482252951582) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 122604674154504) (lf 729171) (lf 729171)) (node (lf 3195139) (lf 15972810856) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 112159850332176) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 9371783753541599313964) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 76974940848136) (lf 794719) (lf 794719)) (lf 3359031))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (node (lf 10846928731713944436742) (lf 9297978751853001097240) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893214411) (lf 8265042163909842763828) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 9530310670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 11544059948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577741) (lf 1144014369366392860) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523155985) (lf 8265069192104676802624) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056315) (lf 93469628776486) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 131954483134528) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 9298077834343338311710) (lf 12282290327) (lf 12282290327)) (node (lf 122059885166742) (lf 950373880517230612) (lf 122059885166742) (lf 122059885166742)) (lf 3293453)) (node (node (lf 12550627467) (lf 7527136352371890192400) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 113261912113206) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 738665112659066888) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 1279072873654468628) (lf 8265060158517142978576) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691323553) (lf 139650191573046) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 96766150443016) (lf 1892581) (lf 1892581))) (node (node (lf 40134926082057) (lf 878288798419763216) (lf 40134926082057) (lf 40134926082057)) (node (lf 819747502366670982) (lf 1080966175351324696) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8634004080183119200394) (lf 8265096207105371308084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429720636300764741676) (lf 8781587005880947834894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 1062946280693907596) (lf 1135009369000722460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395921) (lf 9298113881832055013440) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523833451) (lf 97867675353126) (lf 8523833451) (lf 8523833451))) (node (node (lf 1220629) (lf 927851487487967304) (lf 1220629) (lf 1220629)) (node (lf 1499317) (lf 9298113863140357341214) (lf 1499317) (lf 1499317)) (node (lf 6510288921) (lf 1728672) (lf 6510288921) (lf 6510288921)) (lf 3375385))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104918) (lf 918817891967795224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 139650862661696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 81373255860236) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 954870333587488792) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 9371900836136794882072) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 855774099891798052) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764490) (lf 1966115) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751733905) (lf 1144030862041055260) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 1135039061183922252) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484317) (lf 130853293113386) (lf 16980484317) (lf 16980484317))) (node (node (lf 954846693886673028) (lf 1135030264486920288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 139649252048936) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 14161412144) (lf 1827019) (lf 1827019)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 92369177608216) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 123159530176596) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 96766418878476) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 116559171977244) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 927833887449874460) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854107422429315212) (lf 9372080996614564446262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341966) (lf 13959954512) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97316511015053) (lf 837769597188259894) (lf 97316511015053) (lf 97316511015053)) (node (lf 133602945163411) (lf 123155906297886) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 116011228192830) (lf 1990867) (lf 1990867)) (node (lf 2089153) (lf 12751536190) (lf 2089153) (lf 2089153))) (node (node (lf 10671546503) (lf 86871082516496) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 1080980470076440616) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369941) (lf 15973638254) (lf 8389369941) (lf 8389369941)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 16107372568) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514274869385) (lf 8264979113515059462196) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 936836692953399310) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017446539126980612) (lf 954849988058832926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 1966108) (lf 59926672416805) (lf 59926672416805)) (node (lf 113813078204559) (lf 1144046259230720058) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415221) (lf 792723701350400036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114910844559497) (lf 954870335869190202) (lf 114910844559497) (lf 114910844559497)) (node (lf 99517749035156) (lf 9297978755151535980574) (lf 99517749035156) (lf 99517749035156)) (node (lf 974931) (lf 116007872921612) (lf 974931) (lf 974931)) (lf 3318163)) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 105565196386356) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 7674485120582419595272) (lf 1827023) (lf 1827023)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 9371873810140984098832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953460897) (lf 116560715481146) (lf 12953460897) (lf 12953460897)) (node (lf 1876131) (lf 107761266884616) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209030) (lf 878307490117713936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 7822284261949826400280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 9298167918430513791028) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823917) (lf 87970863185940) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961376916589078724614) (lf 13087752250) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416605737) (lf 131954280759324) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 1135039060378615872) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980599019) (lf 11140923430) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004497941) (lf 1144024269602144328) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499305) (lf 1144046257351671838) (lf 1499305) (lf 1499305)) (node (lf 1007709) (lf 122608298491966) (lf 1007709) (lf 1007709)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 1143997876691763224) (lf 88521357598865) (lf 88521357598865)) (node (lf 112713432342661) (lf 138551887888456) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 10738565132) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 1144021517937393688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 1135039057694261272) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 9298023804341949300790) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648386740300103782) (lf 855775199403425830) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475564863656) (lf 92369580261406) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178546321) (lf 1135039061318139982) (lf 132505178546321) (lf 132505178546321)) (node (lf 14093884496544902398014) (lf 114361021104176) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 139654084452478) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 9371756729744811786280) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056403) (lf 14161428530) (lf 2056403) (lf 2056403)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 16107962464) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 138551552344092) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204834) (lf 900814488306286620) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028197556295) (lf 9371810782835944980538) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 1310836) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697059465) (lf 878307492667850806) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 6715425577628246376478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1004392885984198664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072769) (lf 13154189380) (lf 2072769) (lf 2072769))) (node (node (lf 1261021641035644936) (lf 92368640737296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356244511) (lf 102266124582956) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 1071972722542493758) (lf 8389369885) (lf 8389369885)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 8264952076524132401176) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 7379562419573154644020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 93468018163726) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 1134996726899245086) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 864790088797028380) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 8265042170506912530496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 64328208916533) (lf 114360215797796) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7674638247921714299016) (lf 918839888039215168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65425170161703) (lf 9371783745845017919518) (lf 65425170161703) (lf 65425170161703)) (node (lf 974871) (lf 950363984509779982) (lf 974871) (lf 974871)) (lf 3211529)) (node (node (lf 3959660571) (lf 6863008529720864587792) (lf 3959660571) (lf 3959660571)) (node (lf 1144019871287689398) (lf 16107601972) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 12986944728738600517712) (lf 855771899257929736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 88521357615255) (lf 1144046256412147728) (lf 88521357615255) (lf 88521357615255)) (node (lf 1614019) (lf 139650460008506) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 130851011411976) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499207) (lf 107212584484888) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241189) (lf 9298059816646293913624) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 9372080995515052818484) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 97866467393556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 11215908654132547092496) (lf 954875276826345500) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178595529) (lf 9298086864632337252424) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114816699) (lf 936839988938145830) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840614172431630340) (lf 1144026468625399884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482921) (lf 100066832859176) (lf 1482921) (lf 1482921)) (node (lf 614427) (lf 14966620196) (lf 614427) (lf 614427)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 6715326495137909162008) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 16107798604) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 6493992581253686394892) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399556) (lf 1597468) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342749833) (lf 10603446300) (lf 11342749833) (lf 11342749833)) (node (lf 130306960629957) (lf 9298077847537477845046) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735783) (lf 1062942981286101034) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898505) (lf 878301994975412276) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284441139) (lf 7822176178857304195102) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855446076609906933904) (lf 9371954912317672259668) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114816751) (lf 11812110384) (lf 17114816751) (lf 17114816751))) (node (node (lf 3691192343) (lf 7526956208386795044880) (lf 3691192343) (lf 3691192343)) (node (lf 105015911211163) (lf 9297996775047603634216) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 14161576004) (lf 2056347) (lf 2056347)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 17047617662) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 9396191244) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143932939) (lf 819741997224189982) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 12214255644) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1080977172749467706) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177905) (lf 7010510435711887654948) (lf 16175177905) (lf 16175177905))) (node (node (lf 88520417976457) (lf 1008906383028650038) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 9371756724247253647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 14161084424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144052859925168320) (lf 129756331606096) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 1261056275853246472) (lf 100065222246416) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823350956063) (lf 138550008840236) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 5239505895649074839560) (lf 16980353237) (lf 16980353237)) (lf 3309875))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 6863008534118911098904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1080969475765305396) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 104463134605326) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 900827139132686376) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 837769590141796380) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 8523800691) (lf 11006804004) (lf 8523800691) (lf 8523800691))) (node (node (lf 1204243) (lf 1008913531800387648) (lf 1204243) (lf 1204243)) (node (lf 12282388647) (lf 9298059819944828796958) (lf 12282388647) (lf 12282388647)) (node (lf 1827015) (lf 950350790772703252) (lf 1827015) (lf 1827015)) (lf 3178765)) (node (node (lf 10671579275) (lf 9297996761853464100880) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 6493992579054663139336) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 105014166282383) (lf 10200776728) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 6493893502061884063756) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 878300893584719896) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 9371873814539030609944) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 7600896327959819272246) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 9933062164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955783) (lf 14227767331) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215908654132547092496) (lf 1144027563506122780) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556937) (lf 1080977173957427276) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072701) (lf 107763548586026) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235077) (lf 131955624009812) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581209) (lf 116559507521576) (lf 1581209) (lf 1581209)) (node (lf 1810643) (lf 116009617653798) (lf 1810643) (lf 1810643)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079192) (lf 8264852997332330070040) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 123159127523406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129757741613220) (lf 91268860657676) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 2885804043) (lf 107214597963804) (lf 2885804043) (lf 2885804043)) (node (lf 10994520700901422022666) (lf 810740295393411100) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898132676) (lf 9298113876334496874550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452495) (lf 1062946279820984368) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44533509398541) (lf 954870335466537012) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945179827) (lf 100066161770526) (lf 133602945179827) (lf 133602945179827)) (node (lf 680003) (lf 1144046261780856928) (lf 680003) (lf 680003)) (node (lf 2089213) (lf 129754318340146) (lf 2089213) (lf 2089213))) (node (node (lf 10268893319) (lf 837748699420655632) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 1080969474959999016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 1728616) (lf 6510321741) (lf 6510321741)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 112160387203096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 7822239241346715402292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 792721504877281294) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 878307491057238046) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 13690830876) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 1080987068354265146) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 93469494558756) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817677) (lf 1144021519950659638) (lf 114909770817677) (lf 114909770817677)) (node (lf 1387137825643986964) (lf 7527091324072197799966) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 729159) (lf 116007604486152) (lf 729159) (lf 729159)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 113259361976336) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672799) (lf 8265042159511796252716) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 7231754255613330292744) (lf 778319) (lf 778319)) (lf 3408183))) (node (node (node (lf 40133852209157) (lf 107213658325027) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144912192706764834) (lf 9371765728147973521432) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772262603) (lf 9371846808334429126708) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 810742501865848876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 864793387331960860) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 9298086860234290741312) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523849851) (lf 96768163708966) (lf 8523849851) (lf 8523849851))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 9371864810638310735902) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 116008409694228) (lf 6510288981) (lf 6510288981)) (lf 3162383)) (node (node (lf 837756402512576650) (lf 7600923328666862616592) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028272) (lf 116560447045686) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 6494001586253917896712) (lf 843877) (lf 843877)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 90119) (lf 90119)) (node (lf 1279072873654468620) (lf 1080976070419251216) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953460897) (lf 105565599039546) (lf 12953460897) (lf 12953460897)) (node (lf 1925349) (lf 792708308187611144) (lf 1925349) (lf 1925349))) (node (node (lf 79790579942186610048679940) (lf 9664225296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981128999074) (lf 9297996766251510611992) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679437) (lf 1080980470881746996) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 10738630676) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 12214362166) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 1144016568389681180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 9371900858127027437632) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523833403) (lf 104464745218086) (lf 8523833403) (lf 8523833403))) (node (node (lf 15944596496403) (lf 954873085252239432) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953510041) (lf 9371900839435329765406) (lf 12953510041) (lf 12953510041)) (node (lf 5973286937) (lf 1826976) (lf 5973286937) (lf 5973286937)) (lf 3408153))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104910) (lf 954846689523630104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 113263120072776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 738678309214519308) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 1008913529116033048) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766245) (lf 1080987066072563736) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871693) (lf 7527136373262611120182) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 90170691747876) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394321764486) (lf 1966147) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030800529) (lf 1144037459110920220) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 1144046260438679628) (lf 132505178579089) (lf 132505178579089)) (node (lf 139105000063196) (lf 11409457194) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 954862087250813074) (lf 1144037463741677664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439015923739) (lf 6862999535715749363752) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056415) (lf 14966718512) (lf 2056415) (lf 2056415)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 6641584554839210524696) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 16107864148) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 7674638245168773726220) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403045515) (lf 116561319460892) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 131952669949980) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 7822284280641524072506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 1310824) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059469) (lf 878304194132918326) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213598867) (lf 16107421726) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 950337595827666952) (lf 1728659) (lf 1728659)) (node (lf 17114734817) (lf 129755123646526) (lf 17114734817) (lf 17114734817))) (node (node (lf 12282224791) (lf 6715326490739862650896) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 9298167911833444024360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1728628) (lf 6241820701) (lf 6241820701)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 1080966177230372916) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181262891) (lf 87970460631054) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136398098442) (lf 954870333990141982) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416781) (lf 16912449564) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 9372080998813587701818) (lf 131405532717199) (lf 131405532717199)) (node (lf 64329148440629) (lf 8707655926492527198244) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114910844690577) (lf 1135014320964337722) (lf 114910844690577) (lf 114910844690577)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 122606285078542) (lf 679959) (lf 679959)) (lf 3350935)) (node (node (lf 2080612379) (lf 139647641436176) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866527) (lf 112162266251316) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 720657313366704136) (lf 2089183) (lf 2089183)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 1080987065535692816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 1008913528579162128) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 8265006119719660945432) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 9371954894725486215220) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 90169885884436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593089371192508422) (lf 12885426211) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941055115281) (lf 1135012667535654940) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595533) (lf 9372081002112122585152) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980598971) (lf 129753513033766) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190542357) (lf 927853686511222860) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499289) (lf 9372080983420424912926) (lf 1499289) (lf 1499289)) (node (lf 761883) (lf 950356289404665892) (lf 761883) (lf 761883)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 6198817661073102192664) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 139651399532616) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 936836692819181580) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 107212987154460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342766217) (lf 1144046256949018648) (lf 11342766217) (lf 11342766217)) (node (lf 130306960662733) (lf 9371810780636921724982) (lf 130306960662733) (lf 130306960662733)) (node (lf 1648378493627318350) (lf 91270203375654) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 26939175854093) (lf 16913031292) (lf 26939175854093) (lf 26939175854093)) (node (lf 1080969475564863632) (lf 6641584558137745408030) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353681) (lf 1144046260572897358) (lf 132506252353681) (lf 132506252353681)) (node (lf 14093884496544365527102) (lf 11812012080) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677910035) (lf 1144052856904466556) (lf 1677910035) (lf 1677910035)) (node (lf 11585104749883086422042) (lf 7084369471799921393704) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728667) (lf 11946156082) (lf 1728667) (lf 1728667)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 8264916047727113371672) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 138553498501216) (lf 15503777927) (lf 15503777927)) (node (lf 130857387475110) (lf 114358605185036) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 13624500363) (lf 139651063988252) (lf 13624500363) (lf 13624500363)) (node (lf 1053936882281627786) (lf 918828887084204060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028197556239) (lf 9298059835337991585850) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194289) (lf 104464342908990) (lf 16175194289) (lf 16175194289))) (node (node (lf 97317584773263) (lf 900827140072210486) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061900174174208146) (lf 7822230222052832739358) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632852) (lf 950356287525617672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974497) (lf 129755526299716) (lf 1974497) (lf 1974497))) (node (node (lf 10330573011789929414664) (lf 7084306408210998558736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956091) (lf 105564659515436) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 116011228364862) (lf 15101305045) (lf 15101305045)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 125905692565637) (lf 1080962876816392216) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 7527136372163099492404) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726059) (lf 96766553096206) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 1135014319085289502) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 1008905279020367900) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297806) (lf 9298059838636526469184) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798484) (lf 11006705700) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7674638256168252850316) (lf 918841539252813888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544503578646) (lf 8265006123018195828766) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038938879508502) (lf 950367283044712462) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3227913)) (node (node (lf 2080595987) (lf 9297978747454954586128) (lf 2080595987) (lf 2080595987)) (node (lf 9371810785588751548574) (lf 138550545711156) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12986944728738600517712) (lf 936836692550746120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 88521357615247) (lf 9372080975723843518480) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 109964048269376) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9127755784) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 878288798956634136) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663433) (lf 9371846792941266337816) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 7084387493895012302902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 104463537258516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431687) (lf 13423370312) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369129474381414440) (lf 1008918473160097820) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912858284177) (lf 9371873840927309676616) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315707) (lf 96768432144426) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516071190675) (lf 1008922871206674467) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482905) (lf 102265856147496) (lf 1482905) (lf 1482905)) (node (lf 1007643) (lf 116009483436068) (lf 1007643) (lf 1007643)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 123705863905425) (lf 7379409281792660979736) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 138552156323916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 107214463729692) (lf 1138699) (lf 1138699)) (node (lf 11879653513) (lf 954849988058529820) (lf 11879653513) (lf 11879653513)) (node (lf 121509793800333) (lf 9371864823832450269238) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 11812470832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398543) (lf 864790095440904244) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031301390908245950482) (lf 9297915704756752678942) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8855446076609772716176) (lf 1135039061720793172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114816703) (lf 855780693203468336) (lf 17114816703) (lf 17114816703))) (node (node (lf 3691241495) (lf 9297843639466133225488) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 7379562412976084877352) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 14966882372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 139654889193596) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 8781587004781436207116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944059559941) (lf 819744752982736926) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131685) (lf 12482723868) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 8265096210403906191418) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 7674593222366639472676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97316510998665) (lf 1008913531129298998) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 120960574963860) (lf 14966390792) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162371) (lf 130855843250256) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 102264245534736) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148511) (lf 139649520484396) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 720652915320127496) (lf 16980353229) (lf 16980353229)) (lf 3326259))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526037914533249156) (lf 7822239225953552613400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 9298023803242437673012) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 107761669537806) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835717) (lf 918841537642201128) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 864791188308672540) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 9371864829330008408128) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800679) (lf 855774096133701668) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422724115) (lf 131954280759331) (lf 3422724115) (lf 3422724115)) (node (lf 12282388631) (lf 9371846796239801221150) (lf 12282388631) (lf 12282388631)) (node (lf 1826967) (lf 950356288330924052) (lf 1826967) (lf 1826967)) (lf 3195149)) (node (node (lf 12550660251) (lf 9371783738148436525072) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028272) (lf 109963377180726) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304993) (lf 90169080578056) (lf 15101304993) (lf 15101304993)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 105014032031887) (lf 810731499300290584) (lf 105014032031887) (lf 105014032031887)) (node (lf 55530505183301) (lf 123158187999296) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 78074720927756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 878301993096364056) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323595) (lf 8264979114614571089974) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368015970476) (lf 747687708834709540) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 711647915559436422) (lf 14227767363) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390276241) (lf 1008922871206674460) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178579145) (lf 1080987069562224716) (lf 132505178579145) (lf 132505178579145)) (node (lf 1711436586065756252) (lf 114360618450986) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 117110136316053) (lf 1135023667417153620) (lf 117110136316053) (lf 117110136316053)) (node (lf 1384601) (lf 123156577386536) (lf 1384601) (lf 1384601)) (node (lf 1810635) (lf 14161362986) (lf 1810635) (lf 1810635)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453079184) (lf 1080950782188306456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 16107814990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 6494019602851450667020) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 107214866432028) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380184383522) (lf 819747494782369820) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8117504253868195217548) (lf 9371900852629469298742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374758) (lf 11946688562) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398537) (lf 1008913530995081268) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 102265185058846) (lf 102816485367955) (lf 102816485367955)) (node (lf 942163) (lf 9372081019704308629600) (lf 942163) (lf 942163)) (node (lf 17114833137) (lf 11946328114) (lf 17114833137) (lf 17114833137))) (node (node (lf 12282175639) (lf 864770297587531792) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 9371864816135868874792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389402717) (lf 1826920) (lf 8389402717) (lf 8389402717)) (lf 3309867))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 113259898847256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 8264961099116549947444) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 10738581518) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 900827138461597726) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 13825064988) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 9298167921729048674362) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 8707628904894762926116) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844559501) (lf 878307492936286266) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170917) (lf 7600878300367170224158) (lf 12148170917) (lf 12148170917)) (node (lf 974937) (lf 950340894631034892) (lf 974937) (lf 974937)) (node (lf 3252619) (lf 15838642284) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 116557896908816) (lf 10268876937) (lf 10268876937)) (node (lf 11732696719070832541726) (lf 8265096202707324796972) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1040479) (lf 720654014831771656) (lf 1040479) (lf 1040479)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 7379535382582227583000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 7822338320538517733428) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 9530408974) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401546) (lf 878300894926897196) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 954865381221548060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523123217) (lf 9371873836529263165504) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389615723) (lf 7010555472807673069606) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 1144019869408149568) (lf 12013723795) (lf 12013723795)) (node (lf 12953510069) (lf 1080977170870419486) (lf 12953510069) (lf 12953510069)) (node (lf 5973385289) (lf 1062965520469164052) (lf 5973385289) (lf 5973385289)) (lf 3293455)) (node (node (lf 51129237020685) (lf 8265006115321614434320) (lf 51129237020685) (lf 51129237020685)) (node (lf 21475369008) (lf 123157516910646) (lf 21475369008) (lf 21475369008)) (node (lf 876645) (lf 91268592222216) (lf 876645) (lf 876645)) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 1279072873654419468) (lf 9371864802941729341456) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581233) (lf 109963645616186) (lf 1581233) (lf 1581233)) (node (lf 1990885) (lf 97865662087176) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 13087408144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 9371783742546483036184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551710789) (lf 9371900851529957670964) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873069) (lf 855771900063236116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789794827) (lf 13087719478) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062946280693858444) (lf 918839882200645660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396576851988690042896) (lf 9298167925027583557696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114833147) (lf 107763280150566) (lf 17114833147) (lf 17114833147))) (node (node (lf 29138736029715) (lf 1135017070347386952) (lf 29138736029715) (lf 29138736029715)) (node (lf 1581239) (lf 9298167906335885885470) (lf 1581239) (lf 1581239)) (node (lf 761939) (lf 104464342736958) (lf 761939) (lf 761939)) (lf 3424537))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843072142) (lf 1008889885857382424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 123158724870216) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 765699906978791436) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 131954482806808) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 9298167903037351002136) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301381) (lf 7822284278442500816950) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291535) (lf 1062939682751217700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927828394254614662) (lf 1966275) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607889) (lf 138554572242972) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 9372081008709192351820) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089087) (lf 104465416306736) (lf 2089087) (lf 2089087))) (node (node (lf 954862087049461892) (lf 138554572824700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 67623924949035) (lf 7084360464600666636328) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826971) (lf 116010288742448) (lf 1826971) (lf 1826971)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 7084306412609045069848) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 138552693194836) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 8707655913298387664908) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 123158389325852) (lf 11476787339) (lf 11476787339)) (node (lf 129204227498123) (lf 1144006672784883740) (lf 129204227498123) (lf 129204227498123)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 15839002732) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417992841) (lf 864791188308672547) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 138549069316126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 950340894362599432) (lf 1744981) (lf 1744981)) (node (lf 2072817) (lf 12751634494) (lf 2072817) (lf 2072817))) (node (node (lf 12282159239) (lf 9297870661063897497616) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1826932) (lf 8389369933) (lf 8389369933)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 139648178307096) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 9297996781644673400884) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136398098436) (lf 1008913529518686238) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 17046683676) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 7527172407557188288576) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329300565) (lf 97867541135396) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6493974569610265067656) (lf 900827140743299136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 7084387480700872769566) (lf 34638307680295) (lf 34638307680295)) (node (lf 778263) (lf 950349690858405902) (lf 778263) (lf 778263)) (lf 3547567)) (node (node (lf 1946378259) (lf 9297969740255699828752) (lf 1946378259) (lf 1946378259)) (node (lf 140200551833759) (lf 116560312827956) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 792721504474628104) (lf 1826975) (lf 1826975)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 9371954874934276915216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 16107651130) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9127657480) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 1144003925214478352) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663461) (lf 1080969473886257176) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1135039059573309492) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 93468420816916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 1144019866924613660) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858316945) (lf 1080976074177347656) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114816755) (lf 130853024677926) (lf 17114816755) (lf 17114816755))) (node (node (lf 46732801155093) (lf 1008918479804039244) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581237) (lf 94569274638376) (lf 1581237) (lf 1581237)) (node (lf 1007699) (lf 1004399484933111844) (lf 1007699) (lf 1007699)) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 86871619387416) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 116561923440716) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1062937482385784844) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 286748) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653541) (lf 9372080980121890029592) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 9371846809433940754486) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203907735787) (lf 792727003643379754) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564830864) (lf 6715371534432717832222) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8265082710607389065360) (lf 1080987070099095636) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 14093884494345342271550) (lf 129754184122416) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080579607) (lf 5829855753602429288464) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124557991190806554) (lf 9297978760649094119464) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 14966734898) (lf 2056395) (lf 2056395)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 9371720692151699734552) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 139653010145376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760200) (lf 9396092940) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 1008900880973791260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197523471) (lf 9298077849736501100602) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 6494001601647080685604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114909770817679) (lf 918841538581725238) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 8264952079822667284510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 1004399483054063624) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974465) (lf 130855037943876) (lf 1974465) (lf 1974465))) (node (node (lf 1261056275853262868) (lf 7600815242275805528080) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 35738356211743) (lf 123156845821996) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 130856044576872) (lf 15101305037) (lf 15101305037)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 9297969744653746339864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114362699792520) (lf 7822284277342989189172) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846282987) (lf 7674638246268285353998) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 1144021518340046878) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 1135006070465789980) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 9371846814931498893376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798452) (lf 129753378816036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7674638256168252850312) (lf 954868685058244672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512784544503480342) (lf 9371810767442782191646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728711) (lf 1004417075643023374) (lf 1728711) (lf 1728711)) (lf 3293449)) (node (node (lf 3959676955) (lf 9371765723749927010320) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287689374) (lf 139650057355316) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348696) (lf 87970057879560) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 105014166282395) (lf 756688302966538264) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 936823496263729160) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128487) (lf 9298077831044803428376) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 7379535399074901999670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 114359142055956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113810124972175) (lf 13691805772) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369121227708629008) (lf 1144026463994478620) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085573265) (lf 9298167929425630068808) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846250171) (lf 8707655929791062081578) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108257235091) (lf 1008922871206674499) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953395353) (lf 105564391079976) (lf 12953395353) (lf 12953395353)) (node (lf 104576584825608356753915930) (lf 122606553202724) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745617040) (lf 7526983234382605828120) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7822338331541218279556) (lf 139651667968076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 7231862344203410636812) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 100059182293020) (lf 1006739467) (lf 1006739467)) (node (lf 792726454291169416) (lf 1144001175226662940) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 9371873831031705026614) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 855780696961564720) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175837705) (lf 878307492533633076) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 94568603549726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 1144046260975550548) (lf 1728595) (lf 1728595)) (node (lf 17114718399) (lf 936845486496284720) (lf 17114718399) (lf 17114718399))) (node (node (lf 10268893331) (lf 9371630615761105649680) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 7527136365566029725736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 13959323728) (lf 1810525) (lf 1810525)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 105563317338136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 6863008549512073887796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059530792) (lf 720657313769357326) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 24740957921293) (lf 819741998096760862) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 12885426204) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 1080980471284400186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16174948529) (lf 747687705076613156) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697043081) (lf 1135014320695902262) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 7084369466302363254814) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112082825364) (lf 116007604387848) (lf 117112082825364) (lf 117112082825364)) (node (lf 3187075) (lf 15838576744) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 105562780467216) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705591) (lf 6862999537914772619308) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232471756) (lf 6493884492663606050824) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3391797))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412526040113556504708) (lf 8264961083723387158552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181295691) (lf 7822320306140008218676) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 114358739402766) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 1144021519011135528) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 1135007169977434140) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 7822347334334842257472) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 936838889426518052) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 131954281570368) (lf 10134659219) (lf 10134659219)) (node (lf 12819292327) (lf 1080976071358775326) (lf 12819292327) (lf 12819292327)) (node (lf 1630359) (lf 14161182740) (lf 1630359) (lf 1630359)) (lf 3244301)) (node (node (lf 12550627475) (lf 7379562399781945344016) (lf 12550627475) (lf 12550627475)) (node (lf 21475369022) (lf 112162400469046) (lf 21475369022) (lf 21475369022)) (node (lf 15101206689) (lf 7231862342004387381256) (lf 15101206689) (lf 15101206689)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 864774695634042904) (lf 105014031999119) (lf 105014031999119)) (node (lf 42336097181701) (lf 16107700288) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 878307490654584856) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 1080980469002698776) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 9297996782744185028662) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 792723705108496420) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600770206283894702214) (lf 14228676692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 131955623100444) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724066449) (lf 9298167931624653324364) (lf 114912724066449) (lf 114912724066449)) (node (lf 1711436586065690716) (lf 11409358890) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 117110136283269) (lf 1144030866671910996) (lf 117110136283269) (lf 117110136283269)) (node (lf 864791196094234776) (lf 16107503656) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 2056413) (lf 14966669354) (lf 2056413) (lf 2056413)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 9297870665461944008728) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 93467883945996) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 107215269134364) (lf 10403029131) (lf 10403029131)) (node (lf 10994736873683535806474) (lf 864783491727163420) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707800064226900869260) (lf 9298167919530025418806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796814) (lf 12751994942) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 79724190736521) (lf 1135014320561684532) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 105563719991326) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745107) (lf 1144052859924365436) (lf 1745107) (lf 1745107)) (node (lf 2089201) (lf 107764890763326) (lf 2089201) (lf 2089201))) (node (node (lf 10671546515) (lf 927820693310242832) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 8265069178910537269288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321693) (lf 15839420524) (lf 6510321693) (lf 6510321693)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877768) (lf 9297978767246163886132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 855771899660582926) (lf 7315742795) (lf 7315742795))) (node (node (lf 80999653353768227677749252) (lf 918841536971112478) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 14227767324) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 9371954898024021098554) (lf 131405666967695) (lf 131405666967695)) (node (lf 137455262646450) (lf 96768029491236) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 97317584773257) (lf 918841538850160698) (lf 97317584773257) (lf 97317584773257)) (node (lf 12148170901) (lf 7822239229252087496734) (lf 12148170901) (lf 12148170901)) (node (lf 729111) (lf 14161117196) (lf 729111) (lf 729111)) (lf 3285391)) (node (node (lf 10805780617) (lf 123154966773776) (lf 10805780617) (lf 10805780617)) (node (lf 106115691405471) (lf 100067638165556) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 6493893499862860808200) (lf 778271) (lf 778271)) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 7527109335172172431384) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 8265060178308352278580) (lf 15772278987) (lf 15772278987)) (node (lf 68726792429613) (lf 7674728318260832927758) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 1144008874291871788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 1008908577555300380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412305) (lf 8265096213702441074752) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 7674638259462424887334) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 1144021520621748288) (lf 12013756563) (lf 12013756563)) (node (lf 12282405033) (lf 8265096195010743402526) (lf 12282405033) (lf 12282405033)) (node (lf 5973385241) (lf 116008409792532) (lf 5973385241) (lf 5973385241)) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 1080969473349386256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575585) (lf 16107618358) (lf 12953575585) (lf 12953575585)) (node (lf 942183) (lf 747672311913824264) (lf 942183) (lf 942183)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p30043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ece7d983c0a19b0f241fb50cb8666203a864c5e707ca3daa2aac19d0aa9431e2a185b4a18b146427750c38316080a842c5e721093dce37d8f731ec143062c085050bd942161ef8f6aa0c316fc83047958fda1fcc439882f0f2a20b4842820ca02f14fc80b50bfa0c206bc418820d0f3f1fdc3cf50bd8b9e148c2fc47dd90be1f7285dc5bf0b0641840e790b9905242de42f8786a09721cc8254f739ee6419281fd03f041942d637d905ca1671c1482e50b18fda1fcc439882f0f2a20b4106858d0bdd41761e8905d20cd424e2ee85bf212541e683c8794a15f160c2ec81ef1eee0832856c4df0d7d42ae388870f0c3942a602481a1003e03fa853c5430e1e1b7a836c5d90a0217b22abc53f0aad1e763ce906d07f142962f2871307ca1ce2851c11709d5428629f85d10aa9427e29f8554a13b109c2a8509b80e6074284cc53f0aa1425e417882ca12b05ec1a350938b06424683885eea11f07ac101508d8406422e8218784a06f07940d7903704193dde7bb81cea11306bc82c5087838602ce2238578816302c400680b2a10b157c2f75083831a412629c9048a1031bfc38e507f86663ce283ec339077d41ee35786b30c3941de2ee9076a0f321cc412504b8bba412a83bc5ef104a21cc825c79510e2412a83ac1f3021e0882826c57f0a7241323efc7f70fbd41ce7b1907187ee41be416906d905e1fca835c82520d321cc43850678bba1bdc1e8872aa0cb177437b83db0e55418e1f081c51ed541862c185eea0bf1cac82ec87110e61fb41fb43a983de1bfc2ef81b506660f541d487e310d21e5c106505b888611ba433c86910cd41662ef83cb03de083282bc86b102a153282ac8271ec5414e40b882f10da1c72828c71d1f063d8a40ac85f10293e2e29c857b0a9a3e2c7b1504f8bba1bec81d872b10ce21a443a504d8a9a073c409c81310d21e12825c20d0ad61caa824c54d102a217c3c782029f073e0c4335047905e1e72822cf850405410e434878ca0830f3c7b6903f87ee40f63ca88730fd940ee37d871ca07307947b69037840640d63ca88730f1540ce0dc8f6a8d431784350503183e6088a12dc03f04b540be2e884270aa540b60608fb08f57021c3d588610ed140ae33986bc9ff709343258ffaa02b09342bc864b202940a630a861902fe0d32813c6190c1a018c1435025818203da811c14301ed3f767ee87a28203032c2da40fd81fa003c08044c58c9219cc262828aa04319b4165501f8cc640625c8cb9317220ce45ca501d823a406e0338578a03302ec15f50178b9a155280ac06f050d404e06382cca02301440d34e378b6a38dc25180fe9003208c400500f9fb21e82806c44508dd402e02481a0a013190432a5007896a16d2802c4470051400e2078549084540060378fff80da15e27fec0b7025a037a7fdc06f05113fe63258578908321744204ff78cce1a627fac1f903ee00a27f9c05700511dd643187749f5f1ee43ae8fae9fe301a4166860d05150c4e09683129fdf07dc1df47598eb2002a7f6c6370d31087e10f811c9fd718fc3284fe98cea16d27f3cfcd063110f620984b708791096207862f0a9210927f2c5d30aa93f8e25984a10b691f2e43087ca8f1307443b3c7670f11216e2d784c08fff104c21e475f80de15e2378c7ff0ebe216c3784fe180d20a1a7efc7751fbb218c3e14fdb85060a1400b860d05a1213e27385788ecb1d944274fd990c21eaa7ebc24b00a618e413a47af908e1a0a3abc7570f551d763ae87ae907718043b2883a9fab105403584e70c8e113a7e9c6971fa319a433585b49f9f0c547e6c7ab10c21f027e5c7c1062d1d5e3ab8fc9907a19427e2c7ad0f6f218c3db475580161bc47e287549f7f0a8c1258fc704e6180c3028fbe9f8f003400782870c1a0b327e2c86110ad3f0e33682cc8fa31d7c3e847738f6a1dca3c0c41300a618e421c47638826014c31c843a8327064c3b187808f6b21843da4fc18f5a1f3643187cc800f09240038057066a0d941444fbf850e131600b82cc897f13142ce84be9f7b11f42604fbb909a1de641187788ffb1ddc42e87fc9f73092c029863904e53ede42587a590ba1e927dac677019a0b3a41bc75d106e18027d9c0c71f6319cc16646a18b9a17e234ec69d0c0a1a827d7c24700ba09f2092c8730f29048e091801702493eb602d864104f93eae06685b49f5303242da4fa7818e19b41684fa58c92199c3624fa38dae0cba7d0c5e11f3f14fc2bc4df9852e0a3c6fc4f7d8bc63df27cec0c105d603da7cdc6730d7d3e6633a82cc9f2f0f0c7cac7170e2a18727c9cf6f04523e460f980289f1f1114223828a9f1b19c433785b49f17209c32cc8691025195e32c85fb0cad3e260f980ce9f0f205442f878e9f0b1e347c1c869104d30b623a8496980f301c1f28c2c9f030f845fe45678ad6159c3954f7f8bc6110c23c850909d53df622184ee9ef71c343924f798e261b741a646c38ce60b42360c6c30c1a1b027bbc79510e61e0a7bac72b1ee71e744178876901f07ac1d443bd8ff6218c40743bb877a16cc1dd4f718c7e198c3564f6f837e07c41144f6d8bbe07947b24f6b83ea088a7b4c3c91ecf0ccc1b64f65879e3d827b1c5d90af616e42f74f61836a08327afc5bb0a06125a2f5c5830bd538de05f80c30b6937de121825a9bb737dc01b80311bb537de71b802d1bed) (ReplayFast.packedGroup 6 0x443432c9171904e17b28b7c1bf005145b637d872aa2d7089c8b4c22103ea0faa8b3d0f90e3945962c185f290d721ac38e516388f213a28b0c47509a5457e2c984d2a2bb189c6fb515b837e06028acc6490515455e3b08820a2ab172c8405153818203fa8a8c0530c7209da8a7c47509a145368218df8a29716fc8a15149a132427c0cf8438a18b4314071514788f213aa24ec49d0b6944e60f68f86a18b002c3bb50c3888611a2860c05f00ca13aa85dc183214142c602180470aa5421e0328578a10710c484c50518306155a824c1c1005140de2ed9138a043171482450198b7a41427f8c5d921753f6e2ec90b09f8f177c81b4fad8b8a420a3cac5d90f29001e12680069f27179c7c94f8b8b723e2a6fcc5cb218521ce2f190c490d31764860486386162f4212dc63304b521862f3908690bb093c7ed4859849e3fc2429c24f204121461229018898b093c2624849852a37e2422c2991f5920be1278fc685970934165420f8bbe083a13cc24504f117ce2ec85f2866b092419a433784920cda13ec24504f909ee122827a857f091c15f42bb848e0aea15ec24705790b0612382c08843103c2104423881e108a12cc24304b1097e121825e89a7176c269454d8a7215322f8c5d90be11cae2ee872a8417177c10542118bbe0842396c5dd0e591ca62ee87288e63177439844d98bb6136226bc5db09ad13462ed84d089ab176c26a425d8486097212bc24304ad2076417881c8f2320bc3c8400b90ba002a3b6c85d0ed9207e431881e8eb3218c3ac483990c621623fdc8630ff51e8e43187a2906b218c424475b90d21d6a403c869100d1f5e43487d6903721cc40d47e190e61f823f5c7eb10a5208e3f5884490071fac4014811904620423bec8230ef91dbe411876e8c032184300483390c221423bdc8610ef518064198600904320e4300481f906a18022cbc8210b2d207640f85969037206c2cb475b903a165a005c75b001545160da820d8bbe08328a1c5830bdb17642f6509d8ba24272397c5dd0e5d3d962ef8f64a17b178485e50318bce40c284ac251212940ce2f39032884b00f4212501f848e407a809c24f20253f861268fe0a05b093c8164fa7849e3e9a7c7c24d1f1d45063248f9a9f33093c7cc4f7984a23de2361c24f0d8509de125827684eb092c13a4435882610d221dc41308751b7e2a186de830315140c04271849609c2139c24b04e509be125826e85130934144428b849a0a2a164c24f059117e62f085f8850f09341434285849a0a12141c24d0505154e29f85528907105c2414437882610da21cc413087113ae2f184ea889f105422742d1849e0b4289fc24f05950b3e12782ce859b093c16644ed8bc613b2274c5e309d113be2f184ee89e3178c27847398bca1ce21a6c25106990d3e128834e869709441a5434784a20d1a1a4c2510691089e2f382268443179c1104f6b8bce3daa111c5e7044508962f38224a1c30f848704fb5849e3ed27dfc2e91f7d3dbe2f38f6ea27b06dc0f042298bce08a289dc4450af144e6105859309a51456221851508dd44de0d985eb8b0617640e890b90bd544d62c187891ec544ce23c84c08f131e2441850af835e42ba898c041015110b629f842ca25f178c2218578a0eb179c83a50578dd2415a2a8c5d90aa144b62e5908ea24b1ba4892512b83ca3dca82bc5390b96415a894c81710d9415e38e819120ad41862ec9060a24f043c0898028a24b172c82450c9837243222f7c5d90bdd448e84681caa24308bc831511f8bc208bc8194f878bbe06bc106485f8b8a063484747098e161c2430e480590be20122a5c539031a423c7c3854aa23b42e40e547878f0e217c3f883f68fef0f3438290910aba417a3c9c7f70f25446e2e2818d2233072c845908ea22f06e411580a303c121c643985dd10e21caa848c5bf0bb20f3484847cf90ba1f3a88ac7050bba0f5c37b872aa22716fc38281eb07b241de83b91118abe15747ba510f8e0a0f5c86550a38bce110c28a90a281e303c4014510d8a72152a885c0d9040941360c6904c8f3b177c3ce51098b5215e2883d0430fdd117e220845ea1bb172486e510583063f923c6c3f7207e1fbc2b5886920be1e3487c504983224122881c191040544061ab82028ec3002c4118760a1ff16fc0f290bf8bbe42fa7d8c24f1f6143f60d781cea1f707e423e85b4a0fb060c1014f618bbe0f6c7b04817905e205a404c87310113f0e386907c83a7093c7e141cb83a6157c0e550f98b2a162c10150f7839e43d685b87f0a13b14fc84e502f8a7e40ba2a8c1b3217510b621685509f673ecc85250d18afe43422aac53f0ba61552879c74717a120b6416882f0fe60ff2878c5131ef943be0c68202a07f177c81f50ed8a7e1552875c12b040943a61e581af207b0fdc81e9058a1cf172c0c590c321cb422c0e74fb38e260f8c0fa8fb321c13dd62ee8f74a0bf177482f50e3833e066401450e18bce07140fa8228a1bf07ac86150dd81b2080286dc4790b6943661b98362a19f17642de86fb219d3dd67ba820ca1af167c2d083bea0c7179c831479d8f3a083286ac099011e00a23edc7db0fc721a43f147d990e61f6240cc4410adb21cc40c856ca0cb41bc1fd48558b2a41923fac7f70fe9203642a880ca1a701fc0e850d1831a073a7b9c5df07b63dca7f2c53f1fc9433e395906b0bdd)) (q (ReplayFast.packedGroup 6 0x17497452eb80ba09f2974c64304f94b9e02e864104f94b962f185e525bb19cc96e52e3818e1b0a970c82523d315ec8f452df8dee15ec86752dd8c921b12212c48d08491db63b687c4a5b7194c41187b2a5b319247f052d7806e095a3fec03908421ff407052d3806237da7dbc06f00d213aa176c66d05da404a316c62d25ae3edc34150ad81724b4a364c6670c921b2485652d7806e37da96ac4670f014b4e331831724320afa967c05d259d4b4618b8fdf01c54b3e3208fcd862e3f3413e4425805e11542128087259b200c3b852cb846a42f2964c44109f6134a948c041027e4a42963c6670d2d4b162e99098a5871ad422484e8a583174423c850d0d1210c425d52bf8d4613c295ec58109f617b295dc179018a00a2942c58125094ae62c085f2a56f146419086d8a0f3156c2b485ed20f2083204cc0990336078295ac5bf256741c42f752b19c863b7c1738f2e9d9f44fc16880c1060d3ab6336863705e21a6a6fdc2ef1be7012c07f4d0f88a6343a6f8cdf3053a0a5c1508df09be737cc14f82931bf537ce7678df29d4b3bb472782e11e5937be6f78ead05223a92957c043015d4ab677582db1c994aae955929f1c7e0b7471a529f85be4a7a955ce511dde0b6c790425985260962954c00f003e068a953c293052e3b7a952c63704e53b8614982971dc14a8e1168222a5433bac72682e11e554a7e1738edaa53b012c137520fa41e1e5a8b8d04322e14a6e339913e9d9f0a647675299a3e6437a872c1b311fb160c872488991fa22d406b888884e318dc13851b58092069a103c649236907fe0ff858d040d4a5e2c485eca52b16ec2f6506d8b7641b208cc11b023200a2949c04d252302f407c528f849a092c15b528d809e014c2a9528b8c22185c35f5289884e48ca943d1ef0bdd4a162de85eca50741a43945281a13249ec84f527fa11644b293ed09f213205ec93dc051034149e62cf85a1078149de295846ea4eb14ac3c052739ff20a2a938cf6f24de08a47c985b1089613aa937c577038613ac936c481005149ae27784ed0aee16c4114466b8cd6120a893d255224e3e4692a8227044a070c7c8526981360244014522580964892933c0bd024149968a882b6a4c7160c2f752618ca6497e41187a8a4bb16bc25d51e583ea08928a2d1e52289496e225811509d548ce0529232a4b33af474283531d41495e37b90cea4ab07c40df8222a4a71ba47c551758b7245d28ead1d50841456e0f8915aa4a306fc842524f835e480a926c1af1fe1492e329808724931dbc42152478366480a872c18b0b7e4392922c1f10b69439687290dea487137c2985241808203e226ac4f708ea135291fc18b1d0945be0e1916e9eef06342bf81e51eed443e88787e310ea445240cc5db103148f6052846ea09b17140d9904ca47707947c34f77836a3ddc8a25053a0a6153291cc7110e711dde3d28776a46f1a0438f523585fa3e9c18352338a5611c2916d22d246a48cc78a523585aa0b8471f523385b6390a916cedf245a3b6a918c2d505c63c82917c2dd1e5d48b616b8e34a45706bc7bb8f86a45301443ff4dc79b8e3b2a913c6f710e321c42f652258c6e0bec13b52238366073a20dc41b221944a6894903aa4430f6c5fd521f877e3e641dd521d81760aea6e3cebd06aa3a826d7cdc71b260d546d7521b85e6074a162c2c50c391f7e3ef88788fb706cc19983d70dee443c3ed836ca4331edc3e152178366434290ac1eb0b96081270cce191bba04dc72d52138886144c23751bf8b7e46fa7edc3cf036a3f6c1fb47658eca1a0a908c18b039d483e821820490e321c4412520d8f221f9a82ad04320a906a62ea868d097506960d480110349482e0c68ff0a41320ac26b48218d4e2082903c52502d5481640d878aa407062c7f85201809603da8ffc0c7005121660638858a3fb1bec82b51fb831a15427f6c66d1fd947e60c685c503ca47de8229060a3eb44b48f9cf8520c147c606082cca3df215441251ed8a1a13b2898c063226147ae20b85b4a3d316e42f651e78d6e13a28f2d0791ec5478e3749080a3c319dc06682cc9f8707d47e151df83de0f643829076a3bb18dc8edc04b04ed476638983bea3af1ff421051a5820a469426a420b820a082a8eac8030f51474e31a8438a3a3079410651cf889e15e28e6c6ff1035472e1e38f6aa39346fc7c285eea38f425c2f751c5817a03da8e1c7130e71470622184e8a2cf410c4339166a37f079410151bda12e17c28ddc475103546e62d884c0a36f0414107514f8882453a8b9c5b90af6140420d9172a2eb45d42a651b580d20a2a8d9d1990e491ebe30087ae8cbf197c40d51b1a0f217b28d7c1e3045146b637b916ca35718e43ff482b901a20aa8d4c4f7229d469e1ea81ef228946962c9820aa3470f9c11151a1884e430a24bc419092d467e0268438a33b02f407d519b900a11728ccc5af0985465e2fb8240a32b0f9c39c519380be02aa8c8c0190341463e406879a8167019c059518d808e010425f4f61809203da409c81303952156092906910aa3d828c5c683106a20fa8c4c3b90b69461e0fa8228a30b010c0555183803e06828c0c0c71f6113967c684e5090545fe22084d2903f194440f883ea2fb11ec2da5049817a03fa0e3c1c7209145ee2df85ef03ca45e64128125041545de0528514a2eb196441385eea2e7) (ReplayFast.packedGroup 6 0x147ca0251c38d220c84183514187c6470c1bd91410789117622084f508b950ee89e8028a87318d484c51478a1e451a24bc475092d50de8f99214a86b183434c50538b86414a80dc06b203542fe2de90bea867111c093543180be00a2a17c51f08dd50b62928170a8570fe48838204a71f07dc9c754298e8a3142a13c1b50f39215e3008856a84b172406e8204a84730fc08289e2a843149425f419382ea064a218c4310aa5507e292816c903b20743f3541d8c4e097a2fcc5cf0a4217e20c9c1930fa5506e0f791b6a833035c1025417814a05c2a0ac3cf15a5504e034811ca8230dfc143514f89ea453aa07c31107f950362b785b4a8171d749745409884e11c2a03c49b0b69501607981708a5314a4350519ba33620a2a01c5bd0bdd5006245871ea7ff3f542bc53fd95a2063452853fb87a62fba8b0c4f722c14c9e1ed9326a7c311d49f053f998961adc61d53f7814e484a9fac2ef01f54fce1888b9ca7e30f8c8e153ef8c6a10d29f6c5c7246d4fae1e98a66a7d319dc24144f989f230b29f3cf950b694f9615c83aaa7c71e0418353e189f2134a1bac3750af1401620a9004a7bf1dd43b547f18fe20fea8e6d1cd060d414e0c79052a7bb0f4c1e78cc0a7b7091402d87aaa7b30f4c627427f84fe00a2996c3c3265a0f029ebc3cf17f909fe0e3827f012204549eac44b00e14f4e0b884df02cd381630d8617082e381235ec611082a185c20b86bc89e313c436584eaa7a302f402f811ca357014c8d553cf86c2013c13a43af848e09241d753cd817a04729e5d0951b8d4f2630286070e314f1e0bd834ca78b371c5d453c3889615e29e0c283050a01b47fc53bf819a0b429dec24b049e0bf29ddc3db17f94ee60bd835f06954ede31b82748d2f19b434b53b58cda0b429d9c10509a54ec602f80a8a75f121c40d53ad8dfe1bec67151cd8c0e185434b45df8bbe47329d5c44708dd4ea627b9294a74f18dc13b40fb818203ea9d2c2c307814e8e33d8302a7433f5c238539f8a3213b29cec44b09e14e6e19e8028a7331a1c30e52298c6a48a29cbc06301594b1e96392390d2d4c262f287131f560f0285cd3530e5542c685c9262a0b742c40f04b6b879e0f2c65048c5a61223145b545118a22416a9cac34d06f54e4e7a28f2107463cea9c8c0e901de00a289ec19722794e3e19e8181836e06029c6c1bb00e14e0e7948f330a923a42462c3cb2705230e02f8041015922ee29c85c10eb522e646188c50051023645d88b90051022e0458001011947360f791cca717235446c802891d723ac4768028a7130f341e48af8a70f145c2fc53858b62088220dc5c108354e0e1e483cd16c918b6173862ca59f0a5c96753818b7e4a1a885c5c9221548460d99210a0331ba480c4b6787a22d9a12cc62704b148be16a922ea6ff17949b6537d8df6419a898c2ab22614a8e0dc92a29bf703046fd537b818e0b228d1c1c523453f0e1f08fc284b7090c12d5085837242128e4c19123914de637d83d320ed49b627784ed089649b2842c22d21094dde27d844109a14dd609285df0dfe41640f78565103513962da80c909c94496892859520ad4dce0fa85e70e1a17542da537183ea08828e4c5b90af647229b7c47525914db62a084150af14dae29284bca0a71ba482953698b9a426276bc51f1e01381638c85b48d7b1af42784dff856209ca6f8c52b1e0121266f88e0510923b5c14d8dfea55b4ab478e536787b21cac9b2c56b04194d8e29281a887670ecc2da53619d9e0bfa8dbc3d9236d479e28681a8931b13cc9af81a91307263427b8501130526364c684fb130106a6209841703513c062098415014611aa771c417082a479a702cdf11c0a3b8c1488f00a6bf104c20a8468a6bb150420a935b837a15e29acd14b1f0a437a9abc18f031623129aac1910b8a40e2088c111090213aa861c51321853eb62bf8faca0d741848359114a6a7162c2ca90bea69336949a48d9e887b013431a843ca6a312a43c0492b925624b430e532ba65635829a7c251049e0f0a90dc0c124354d366cf82dd1b81211602e8fcc848b0914422513182aa44c26a7c0630151352e6a58d4ea697183416652ef8b4e16942f285e725de0efa92fd25f0ca14d2616a8d92a68f004c07f53459b8236941718d92a54b012c95253438af64a1a9a0c15904794cfe06082c8a67b012c139533b82a608f299cc14d02450af633182bca66f1b6c19b53319ac24cc46c95335853a0b845c75333802e0b32998c2e11b494cbe0228272a65b0ce41f8532b9b260b9c6e050ad810e36a63b787a69b2f183434d4d8f85ae42b26acc5e50bc21b5c3a94d4b9a96356414d8d969a970a746a54d4f9b1e353c14f8da892bb17942f3895d12fe0f6446d5329820a3592665cccb16dd4c9e1ec8c94a64b198415f532388020fc26a5c2a11a954c863248284a63f0d741df531d80d20a0a98dc3d307b62fca98cc4c91ee14c5e1c79315872a36142f085e704754c4e0318286a623018c141530f82560164042530da01e4bb2985c393172d33a62c08ce8a6130f4c1e883cd16a92e662648b988eef1ddc06f53078b7e16049434b6787b60f5c5b3530580b64ba2665c3d519954c0e30282d0a6030aac97fc06325fb192414352fb81760afa97cc4590ca54bde0948122a5eb198c15f52f38c7e194a978c12901f14bbe1bb83f0a5db))) (q (q (ReplayFast.packedGroup 6 0x1d5c13e4de39d02378c22b8e7e9bb700cc6ed550f8ba2109c25d550da45a0bf45e6550ba6fe25fa20dc18d0106106a88ed11d0bdd54268389060aa0f006c0108120aa0b11f409043c584a2093c1e255038a860d32a80c1b9044153fe0648120a9fb38a40958de6a88b511459d83c916794d6e22b87fc9dfb17949ad4ee19dc23bf276cc2df1db150d63019434a9f7301459f83d517e548c636b832c979f0f4c0f286fb20be15ac81f459197a22f3a2c3c1b32422062c3c187850ada410c2c8858704052f463a68bd0a45f05640a182209db73b6c918922f1e293b6e76f8eef05b23b6aa7ccf73189953de0f98220a74b00a47fa93a4a74314ac9d08848a9eb023c05181d7239d440e2e29102a19308ac86454f3867e1b7a99cc21b267119568d28654a9e3077402182b502924ec2a77cf3d278153b60dc822f26e153ae2c190cea3eb062c8fa480f8dfe203aa74d38f07f1471e2ae91c6a9cf0f341fb517da2fa18727d7c37f1f5d539637b83d128a9463e2de8583271e4332888d111231e2092837c58320de0fda8cdc5810882466aa4dc0ed01ea00a2986c4f7252a526c4124faf8e724b641bd48519f5e214297dc66125f51236246845508411a6e169869a8de315243789002a2d313242834fff9d7e0e8c7584f3d86f24052779c1bd22753b9e34884be85133fec7ff828884bb4c3412e49db826a13244ed4e9ba2d20fc2749c017001e02b21a9c3531d1a3bcc1ab8ee686a70d4c74983551d350d4e1ac83531e790cd636d8334a9c702ec80f810d0efa1ef2a70c7b30f7e537e13e8005057d53760e287390b6608a2869c58521a5536e8028029012a11aaa6cc0510979204e02f92668afb07c4110441b9026106a28bc5170af9535e0dd822b02260882a6ac371068d534e4f08311183d534600c801f0241533e0bc81fa962716e42dd85bf162545e60f291790be11e76374879ca99b17242e58d1ea997410c41385f0a71b4f049c654c9973a0c2c5e754c78c4a115c04594c5a59a1082a61d3b7060609baa60cf85225952fe436909723d152f62a2853f034d416e0cd905aa2e3171c06c9171242952ee02c802d0256021a97cc6210c824be23fdc625048a10843fd87aca973077c05454978c661e8c3fd949704b952de06382d0a91b13fc5b552b1a5625232a5ac1f50e2642948c083c0a96719d416754b18b86457aa56d043295952be3c594ada25a52ae0c19016a95313a4276844b0239529e7d88017050d529603182a7015d4ac6a5292b105c23942a52c2e705c6390aa46ceef291a4ac2a51cff9239d0dbe37b836ea94319d489f549f83163f1aa4ec5bb0a0617c2a4dc5db0b7646ea2b0c1790341132e2b084cb0eb542462c190908afb045c2be82330b3a168427594998aee0882810c3772041525e0c78422a903115c21053bf85e24e9a810c2a505051e760f59020836b0f3c0da81e50f39413e2ae904ea70f19b480953798b7e17ba8afc18d1f8d08461e9821092930e344a4511183de1c1488885f2842341a40928210901b2024092880c96d716f42f8420fa2be209410748c596d623122bec233270d106e2be841a918704fc46146778cee4efa937c5bd26f146de0df926ea0f306cc873479b87b207bc08284ff236e41e43cd467988f619e29d9c07308d94d9e2de8f82a31f07bc83481250e0a4d9a35dc5e50d7540ae324902a8b1306d4a40420f820a13fca4a85f30b1a16242ad820f231e4ecaa45c8552915412e1e9904a8423083c10885950acd525627f85f122be2092a49c6910a3a1302a48c5910ad940de27f81050b0221a422088250f36202481b5365824a41a4396872f0b2a4d92a47c303276e0bf2a46c2e51c69522e41285f0a913013c13b54878cda1a62737c6fb0e3d387e70f81371cdd215e2a2854306951bbe42b86ee9fb7160c7ed52638f0642dc092882924c54e7623c939ca90b01f40e85047a12e411c931d2630b1a3e1aa41c583035e0f6c37b928726a616347ba54818dee3dd2a3fd1bd10ed458e04191368e2f1c5c3589162a2bf202409281050422083c2b4915ea81b160ca0151638bc611e4286940d22c541be83785f2a8fb041c3539156a7eb012c9fa547b88fa033aa3cc691098212fc23d93bf060a0c0c18f8fd6a3d715048f5547788921c22a3ac5bd207551ce23c84eca8e31a543924f839f061c7aa22c3cb288951be23c850d098151b61878311171d51ae28e86d8a3db11e48f652c18a7e178c23c850d25864b0286dc5e321b54a5e2198552a34b1fec41f480d820a46942b484d68a1311e428491c08d7711e435d90c68f371e6c092880d104a4a5c26953e78bc64b0c8634d299a2a40bc69452c1a5824f9a863c61d1f2a431aa34c44910e5466e27d919b25793bde41592bc9c2f385c77b82911e25519e2248578a0f7429c83d5465831a1532a31c18d237d51860c68c6ea8bf004c01281a0a8bb06348b95405814a0c74a02545b88f2496aa2cc6350ffd515e16e8eb0a8ab417ca23d44707ed514e41281251eda294aa28c2e71d75513e3f587b2a89b110495c8825101246a29c7d1c70fe506560ca938ea0fb41f484f544b84a209341bd544982ce05c408184f309a5511e3f7904321f151161e78bf096d70f4c5b547958f2a0fdaa21c37f040d48ae0f2818b2455510614a9304a87f2bc40c78b22a87b094412783baa80b) (ReplayFast.packedGroup 6 0x44448ef898d0b724142780c3cb20e65642468c5bd11a20f2c0f7879491a340f437f8413002a009c011801d1e0223bc4129069222a4e2c9ae8599262e4264468901911c940f69bf81ab082a150477e8015004e008c00e903d27160f248388f018b7a4af42f8948d11ba13cc7808882a07b0f2c81e48a1a57a22842f855958a422262450c8a109e64d7aac9c5bf0b72566a508c919257a261c2f884f309fe26347808a10aa63148444c94e78bce06e49b6498d923213ec279898d26be261a828c41313364b144d34521ab26148448c4f75879a54c47ba875a8b8714ac9af4521a1d222cc828852129ce564438285c32122561aac8c413133e4b144d6558788265672a73c57f10be06343c79043216e209c911906126d226944ad81c52b0d4da642f90430fde539a828c521082600540138023003a22b447788eb079a4b14472885f2086237e3f783f68a43148446f88ad2b322394413936920c2239a46fc6ff0bce170cac18015004e008c00e95910826172c46f959520a2254246fd0b5231e26922e1d3692b0a267c82e89508a4322cc37f958d0b8615fc29c861b0742185c38d87190bb607ac42f818d0f161e3c8218793103642dc413886f08ea488c830871f0cf6237c29095852b29148620984172b0a253c2e784bb0a4256145ff48df91a2237c47393170b9e553aac9d5932b2e22b439d88ed2b32209c830874111cd5666209904310be44b482888e4ab2f104c1e595970e825664acd90ff2b3b268c9628998ab37104c00a80270046007445c92c5119556668448125104a54a4acc55978e8207bc1e590bf21121e5c8218413118e217c89690511331564eac987412b36565c42f9043104e3d8c39d89a2ab371d04ac9857f1166217c821882728062482acccf63118d565e39d88caab27247c20985570e8256142f2936d0356060c20992c5213216dcaca959313463fc44655595802a009c011801d12aa51940465593a31e231c847910721995646463918f01194da62099368ab1f0794846d08d21f956263869588ab1b15fc829528ba14a1cfc945558b87a2495aac4c5e703ea47aaac3c5e126d95506aa08ea0ab0b179cac1c1c526d956062d585a50af11fa600587e8a247020c891557f82b603f29ccc68b27311dfe32e877ea007188c22b9002aafb0ba46ff54bf895603e28f1c5bd297e478a6eac12d1ba955d65fe9575189d55ee4139043242955e6a01855d22d955de3a8874b189955d65308be90fb62b82ab9c5d521b51f7e1eb86f70fbe4452ab8c18b21e955be237847108564012377c86b2a4a18bc377556d8b6212ea3efc7df1ecf06cc7b3555daaba5272ab5c0d9293a3e140ff5569833a4282ab3c3291d6955960dc83eb0445558e1e9915eaac3063c87e54a38b8a43ba907c5c901b207949078f64a06b086c091475f8ebe528a106c1e5237e40d4106555f8a8a4912aaecf8522153da63ec8f68aab706cc845c85f2116434276ac0331da9556628f84c09da70a74769555786ee4c82aaac5832421554e2c181b329094b062e892c0aaa3172ca4f41d583aa15e2aa7c023004e07ec8f5554d8a26470288cc5bf03164462a54d28d04dd457e2e2915e8c5b1244316507f879241fa873c1e5035e439a687c05908ae021c9248656843b123c68740c5843a0314a548122aa9713ac3624e37809a38daaa4c8410cad551e104810aa8af0574aa345ff8bfe3ac416c945705a63a847608eb5055e3ee2aa3c4ab01f91bc631f86f0a5b73f64122477f8c86132408686ad0fd61dfa749c2991d2517fe75882d928ae3a8475a85ff051a0ac41518de91d8a3aa4749c64108ae18ac378d2db048917fe33d94571d4254ec0258eb105b23ad4169826f1d8a551c7428ecb06a20b4c749803d0c56400c37888010bfe210c327554785a6012caa2c36104dd3a4e22884571d2637a2801c03d20053a4e0aa8e9283af01840eb80a8aa87005c07b4e939d2603da3abc64100ba1d5a99bc175266d408e05e9022aa7754ec7155541a8ae3b1aa4bc83f1086525c3b78088aa7f19043ab4dff808a37faa9eceb105b63a82a9cd53905a654ec369869d0e960cb2a9dcec705be3ac2a9cceb31d773ad471582d71d613ace16980fc9d5f11440554e2785a63abc07e8e269d5f3acc17282df1d5d3ace75982d71d75389e7148e2f05b2389aa9bc7f5219954d63bc80e2aa6708cc83147f18fe2072a9b2c3d326c93dd62b285631ee954c643a87970e0a159c82c552f80d20482a96d1a30b664652a95c241047a06e48c34f77879e3ddaa94c5c5031a0f2c7e35527a2de15e226bc44109fa135a91bc5cb246d54960c6910caa470f4c87f5465a3e6423a9f6d4250b2a4fb28c4c3b7231121ae2e29464902b20542ca886aaa43062ca9081ff0f1e410c85b87ef039604f41fe5521827604e487ac3fd21ea072aa8fc01701f108062e2818d040113e62e480d909f148162ee85c50a7207ac42f8705240954762e985b4aa370794937472b8f16410c83488270e5615742f7551983ea06e41158222aa2f06e41159370aa2b07941e982050f16049483491d10ad645b2a89c103025a08a41e383f8aa2304dc1fe47f1a16e1fc28d9c3eb1d7d1a562ea86952365537e2559292a903137c3604ed58c4a5202740c1f50e260f941e04e7f8c86198ca6f4e179cfe3b5414c8e169cff094c14f8e168eaf)) (q (ReplayFast.packedGroup 6 0x154a3cfc73f124d0f561ea928b0f3e234448948819182160c76b88928f3f418c48384170a824dcc1ec90b512610f5630b861107aa1e7c35f90a48f3f0f5411885e9082e15049b9875287ab1cfc2928413046208ac2f485c1082e15049b9891907aa25fc45f889f12f61bec44d88272086219c38f867b284212ec06885d103fe06344b843d58e7e1494209822b0bd2170420b854126e62464440942107aa19ec444889b104e410c433889d1cde1c7c455879f21f1227600a8027034622a44c6899d031a3a5a44dd061114122262f485c1119615944668b6b0df63e0a440c73f045617a42e084170a824dcc00a802700460074068814121c2220c44088cb011a42d446648839152228444e88ab104a41a49be4881a0c2209c82181ff030606343cf90a1133a42d44a847dba29a209a3cdc023003a1cc609090e08bbf16fc87743d98c2e186c308860912550f5620984170ba24daa116c5d3082642620fdd1f310bd07be29280f31dcd06f61f394dc835306a4489874307aa0e3c48c81ef07b213fc0d481fb037a08b4398897b0b7a477c4ae85df11b51cc61ec81bd0352227c2c181ef123213fc0fd822d08264b144b885b923d21e6c41288db20d244542efd58512950f660fd83d503520e3c4b943d5923206a40fd81bd03de08b41ec8015004e17040d085df09fe0f5444d8893221e444c44e958511290f564ae83d5126e0e1c49943d58826478c2ab83d48bbf229449e88c703d61f6c6fc89550f160494a0d85de87b306a40fd83d912e61d2c4d143d9923207ec0de81ef09fe0f6449f88a90b824d6446543d9923207bc27f81bd08264b14398889b114616e444981eb03220f62398c91903de13fc0fd81a90b821cc449b9359117d1cc627f8413258a0f548a18827208604a439888b503d608040c690dd01a2222434a89388e6313fc00a8027004600749ac93570e6206cc1c3808c8e63450c41490b70b06073a1eac015004e008c00e88b926b224ea116c8ab134a13fc46681eb0b7e452c41390430f3e080a0f7c1bd03f624640f7822d07aa22ac44889a5119a1cc48a5882720861e7c896874b13591e7e2098183031a155c4cf473189f6262c2e189aa8acb13ec46085c311910f563a1822d83de06a44bf81bd0352227c0fd8973117e41844139043045a1cec4bd422d882644b40c1818d0aae25c20f7c1bd03f606a4209822d12e6227c2c181ef11b656144a583d7117e495c4bc897b131a4b144b885b903d60634822914a83df06f40d4822d113e07ec0f78972845b08b41ea85648997561448343d9a08a47a2116c3d5045a229c44388b303f6246438285830dee0f5c2e083d90366176c0f59257131a450c412882720d21cc4265856d0a7222ec11884011b0d0f6683588c887ab08b40fd892103df0f640f78583217e3e1c09288251ec617cc4c69050845b22640dec1bd129e0f54200822c87ab07ec2e088eb037a24644b3888311d6259c1ea81fb037a170448c879f111a220488988908f3f469c3cf8879222a52544d2488391ce220c47784ff12b9259e3a1894e87ab0f541eb88ee929f06a448c81fb11d606f4445894f11b606e4a85897309fe17044aed47f2229253e4b984ff07aa083a475c1bd03f606a448c8023003a0e6c445894b26ba561446d811f047a4ca2116c023003a08b40dc8121044d23463a789269177104c00a80270046007447292c511d5229e0fd89208b83170446385cb0b8a561a39ec413130a4b144c345dfab0a239a2e0c5bd2b2515964839585119d06f60fd891903520e6c4538973082615944bd92c512e216e42e0812520d2177c0de88da8bbf56140dc894b222a542a2e0c97309f64b844b841bda34e477c4a581bd2a1515964b9856512da3b5c4b3858109f6177c46d85bd236217022efc5bd0dfe1cf22e0d1a7071a252a2b2c9730b7a0e8423a88bf1176170411593a911b6209409285df234e15944a591d112ba4d7245dc9730b02229e4b38df112f1170627b85bd0dfe170446d873dab0a06e44a5950b07ae489a2e0c4750b7a4ea441281250bbe469c6a0935d1295148611990bc83f706a43a88912835307ec0d487490e9a269a0fdc1a90a42229c0d4953111a224642e085e126ba0e8400a8027004600740fd808d0b961d0437f871b0bc207bc1d085db0a8238144ad85cf1eea11d44a745c1835254c446889190b820e84013802303f61d3439e47738dfe172c90a912d0e3e00d405c80e30ee64c9239ec71b0bc20e842a089910b9e28422e0c6ff03de176c23a85c111761e5c7b245c18e3617841d086170c361d043a6871913361734aa741a9aa62234439e85211232150420a88a5035217044d28efd131e25524d0c1832071263e82088c68b831c1423a81ef0bb61704ac385c71ee91706382847503de176c2e08f7483531cf44c7873d134254c4468873d118e148445283cb07e60e8448c8023003a06a411e811f111a041472f8d6526ba1cfc1f641a98826105c2a084150a4a06a44d185cb207a255477e935d134a166425e80d12a2940f60d489a3234e1e7c43c937d0e7e2692780d043211d229e3a688a694231d0470248d18e7a239c3a688e88e7b2464a98959511a21cf4476874711d11cf648c95312b2a2344209903d1e024dfc0d59059024a20947b1911114224b1439e899aa22316fcacd503d87962464a98959511a2) (ReplayFast.packedGroup 6 0x12062f1856f09c616d208ec5f3090204722f9c06700d6178c2bc43b59b5202221d9c663260a3f1415f4211876a0eca107d3670be506a61c9838b0691009e0fa91d8803b249c3a38927041e24b449381a9004e248449380150422144c48a858109e6143448b9295104a41a428c85e326fa241c00e9583119d007600a8417082a008c00e820926ca047495f4211804e248449386170c361844304821126be24542828501110e245c459888112550846493861b0c12185c30882110e8e24aa108c927110624c4013892111a2244c00a8415082e13ac08185e326be2454942882520d208449be88cf2b06241a459c015082e10542758117119e249c441893109d21a8c081802712421bec9af89150b0222cc9bc917b104a15ac94148cd817a051426f952e91970764a8f918491931b3c92148c7a88a53ea460c3e529691fee01987fa917f00cca6348bd8a0645c22c7c03f0b1d22ee016930e847315ec11c48b98b9639ba45ac57f2a491236315848c915b0b6497d48ab85e23fb2454c357266d229e0398dda914b0514a6f48a3827e4f42435c57f10d5228602294a4913f16fca6646bd8d7a005244dc2fb2549226606693e8912b174484148839dc60052440d1e7002921f67f0860d20251aee352947c8d731ae435d487b8e264502438c1f92611207e07991c28f3f160c87e479b814a49da39ec3d3264d1cc60dc8099224d17ae02091c48b8729c40c68af08b830104060815701ed163e31991d504b5163602795448acb10041f544f9809a12dc23791d2899f0b8c1728e24899b10bc21585d68997174494b44958bce16d42b88222881b093c0078023018e3e421cbd255009e10342d08561034e0e5c22dcfd7213110360279255254606821ecc6910a4a1b621eac57b20ad08e60c691748417174cac44107aa564792055c74d00f742d45ff4015802a009e3a68926802b248403d80150aca4a2c49840158aca0054013807b122e246426586f7015613dc2dd85db0416160c0d985ed10e220942c7856d0882041a105c20b0b0213dc2dd85ed104a20249b781032a2e2262105c899124e37c448a40abab0a0f1c105890707a202aa105c4f70b76479481988990206160c2f6882510124dbc083c79f122902ae118891280f7249c4678919002a009c2e1898304161d3c39f807b1262005401385c3130602ac4c0894d0b76522a055c5c313064ae44128855120d01ee39f85c3081a08e42c181af1226041c14689310d4e1a941e993530be6411c9318825104e20a443b82112096201c40290b90212133c266858d03da1bcc48a887d122e0744055807b08b61074a3e4107835e041c4c9898b11ee16ec04185ea820f06bc2c1840d0d4e1a941e993530be6411c9318825104e20a443b82112096201c40290b90212041c26784cd0b1a07b437983d511ea23cc43d80ab03a201ec8ab841d08b50f560e88083122908e61c688988417082ca2689168417170c48a40279232221c01389270416083e39f8930841713fc467820f07a606a63a78912823f17a43a94027924e1d1c00a802707b102ae40f86250c421252013c9270e9e244c38d89190352221c01385bd09fe1cfc2f8879b105242dc209841529ce220c2c180ab12b606cc86981d12766262a055c4ff0b7a17c4412906926fa241a013c5bd12be1cf44139043100e219c45e841301b213e488581ff0b2a060c38e85490aae258a00ac3d5110e00541ea80270bd2539c468823c804f539c48c80ab0356009c27f85e9119e17048bc88b281572464a738027003a0f54011811f1aca4db2046c8951315009e08288ce802b226411c83d5003a159410580230e62246444e83d5002a009c0d1801d015617a4011888117fe2534046895100fe06346f2874f048122062c184ff0bd217042f68829216e20942ed8015004e008c00e81b3110222e446088c90a72110439f856d0dee2332440c1b30b06488c0c690d3130908e61058583123213fc2f48413082a2254ac285c1113a17b441490b711922ffc11c81b32766073211cc583082610540c689510366426c236420b87aa17a448c8015004e008c00e811f0b82227411c81a311022254474858309fe17a42e085ed104a04942098015004e008c00e8105035e082c7308e5703ca22e42a48e649103160c27f85ed104a049400a8027034617a411c801d015622040d7820b206e0794460488191ba22b4472807f11011cf627f8413291a1cf244ac51d26bd22060c68de48e7b47a44b292c512c50f561ea85658352242a1eac565071a24642f485c107aa22cc44d88272086227439e479f8b86249a39ec1e5123e177c44c43d587aa159448c8015004e22b439e838d112a227447281a3031a23a42e1852511ba13ec744473d87aa159439e83870ac91cf62f4838d047515963cf85e9123200540138023003a170444f873d0aca233404683db0dee228437d88710b022202450c5e90b824d0cacd473d913e17a42e0879f1232228c452873d12ae4d8c45048a583ca256c4d69591228a0f3c3a5897e914317a42e08bff0e7b07941ed938110aa520c8a28581104a228476b873c9147227c0f2879f12623dcc483489f8f3e0f5400a802700460074477938b113e236c3a788e8913f1bdc1e8889f1dae23742c090cf11da4d8c474489f915a225444e81b32416239244ec4131127174484c48898ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c3bc8ebd06661dec39a82228ef706ac0dc88fd14f11de6389870f0b66468c1a487071d7a0ccc3a08cbe8ca31f843f644c58e0e2b921ffc2991e590c4e14f8ed084f33c1479382971e85095e2a29502843b1c141e681fd87ee417c8e387f281c7086c0a7823c800f09e40038d9d01c619441b140e386a2087413c831301c6131412b87a9104607f41ff8dcb1b92189c7f543ff83fa16ac39c83fe8ccb2e8c1ed8b2a87ff08741a8827907fe150c2a2866506c643641a783a107262e421ffcd9906a2087413c831301c6131412b87a11fb207f433283ff04f619046e74665843a0e3c1c98ba307a22e5a328c5430a8a0ec41b8834e8c630f44629454187423e9a058c1df0161131613c8d9081c7038c13cc1fd000e36742b785410c6209e426246318a8208740fe80071b3a15bc318827984f20a943264541843a07f40038d9d0a822e3c17886318a7e36fc6e18dbb0cba18fc3108651107e20d41d2868311da36ca2a0c56f05a613147dc8d771b7618dc13c8db3006a09cc326804510fa354c6b481371a1d14de7ef8316898b0b946df43a78c560e9210ec21d052e36ea10ec21d1b310e9632e84930d05087610e8d91053a36ea129c253053a0a6c6ab42539a920a846ca421d843a23d41298d5284f3093c2a185410cda097e31b861c843b0874129c2a11b7508766a98603051a001c6ce804504e60bc46df80071b3a01142a08545049e018c01480c71ad236ec14680071b3a180c02282730a821514127806300520b0c42e82d30c7a35dc0fe862106ca00d41a8853f06ba0e046e18dab1b8a197412481750db60cd43e987d50ef220ec7fe8909112e446c48e41fd9aee094c18980071b3a093c18480d106a207f4063918105a60c1c3e88d991b2209e412b87a11fb2097c1f98dbb0c8203442d485410a8a15bc2cd824504fa360c6a980570d8e077c0a38029232e011c6dc84691b6612f410e425f9b3209e412f8d83081214fc60d8b97031a0e4452b425f9b3209e456b8399157107f6129831304be07f46c882d306a20a3c12b87a30f8635a41d1c12d062d07f612f82530626001c6ce830901a20b4c339824f06a2150c2a08d911b320c1c324861d1b7607f431a83631b8a1e9c6d983731002400c14282ad1aa5097e0038d9d04be36643248fb1098a005ca08425f84a60c4c12f8279851e23aa12fc25f06a20e8c6ca805d025a02dc1708257171e1e843d383991fb21dec3bc8bcd04f2042c8208ffc8747359c1708393171d097e1a886411b2235a41708257201e4baa129c0071b3a0d7412f82bf1b5637146bb8dbb1b3209240ba8035052e19041d18d69016e017497587ad0f9a1d6445488f10742094a1d1c035049e36ec2a0853f0a8a031c8c092e304d20e8401488a900ae017c3e98d5310021dbc09b9003010e239c6d942bf854a555a12fc35d000e36741a885ad0b560efc97182bf1b5637146bb8dbb1b6235a412f8d98857f19cc12785430a82192430e826b2535097e0ba8367052e4b9c7e0833484a7098494d40e385c23642003c007057e001c12982d7006e02e41a885430a8a07f43d087b51b764cd41bf80e283fb50740fe825e84a7094c15c830901a20bf2189c037006a35c215dc53f0ade0aea15fc35d1b21001e0038daa857751649f7804708dd038e1a783a10575001e6bb8007006e0b5c05c835101c64bd43dc87a504ae097c14e81fd8c623742071c0070f76038c1d183a105ae07f412982b90612034417e8b8f06fe23ca0fec29d051e366a071c175000e00dc3dd83a3074a0e9c16b80b906a214dc0718d431b9a18c412f87a10f4e1e8c3da87cb0ef21f0c19a83650f9e3ff415f81fd06263722071c175000e00dc16b83511b8623dc96b86650f4e1dbc3bc82d70172091c29f83772aae1f4415691591a8a003402b81370ec2021c071840f08a2121421b8d6c91ef0a34aab4665825a0b5c96b87a30f860c5a189c29d05ae199418995370b2d23d61539312906f086c11d47cf9ad6081c6e543ff8c8609ea003c2d701720ffc6c888f50cc64bd43dc87bd0ef20b5c05c82b9048e0c2406883510a7e0a946bb8dc5006a05d40038db323563ee4242830301c612a409d8db8800f1b6c3e7840f0c5e1d8441b863d000d23d63dd83a3054a36c4aab8dc287ff0ffc6c848eb852e36521ffc7bb07460e846d883ff070623aa1ffc3ff1b0523ae6cc8db105ae02e447992f50f721ef43ae877d2882354c6c180450566077c4758d6907d204b402e954691e7370c6d887370ac91eee16b80b91aee1eec6e247d18c92510c7f047bb91521f443dd82ba91df011415994b891db12148d548eb828e4ec2474c53f0ade11b423784ab2355239e228876291cb189c149900891bb114405848db880e3e8a468c4590cad1fee22b87fa919f41947b148b382a23e8a443c0590262021a283c0410a82151405e9430877b10841de85069107174426048818c864bb430dd44f0d59185e2648611a5da1ec43be810c8c133cbc72182df1e29100e20182e105ca0b5c76e4403880638e416a8e4088070b641718e3087e31e0484c42378c7e00c414f8459023b49846fb40c58436100c062814d046e08f43a683f107120cba062c403029a086c11e85f70bea4ce408e80c48be71b5c29a40c5829a1cdc06293390e6a120439b814d043617dc274811d8b520472271c0bd2825) (ReplayFast.packedGroup 6 0x105c274801492f70cf47f749798e1a52824afc0c112bd25ce06082ce92e310544a7801492db00849a349679e66394c16b8f2492cb36946cf82d71ac11826304896512ce0b5c72849679e42259617282d91c7d257e02080fe92af14fca8e49558c1e4e524a8cbcb178e2b24525836b0b21253e28c84ea929b004c01281a69297427451a493f8322062c54044cf927e133c75382e11c5d24fe74f94511c5124f608b939e92334ff45f344038806246249dc479258524e60c8818b1545246648c893905ce3b6249cce3305ba38f249bc01f002203da499c1d90087010c0d04931808a09ba496c309027a04c470f492b9ff24c4a490c5d528e11e46436879103fd19963328b928f5f18a43d746518792432c32883f68ee7122c3b9465f8dfa197c38f491fa216164c7af84190aad24662018ee51e2e0b6c723491783fe080c0e5802d03d2079c03e8079218924561fc87ed0fe6244e83490972af107e616691e1227e07e42da4871a27e21c4166490b8b96459a013c3e5004d241e02f84df029623da47ec62b0072108247bc0c7024123ce4798135027a3772479cde70266396a478c21b024d23b631b82f71bfe12a4237876291d7189c14f8df691cf35f42488d789153180c6cb483b853200b49ed481d8286499a400d56117d11f9e2e89132843f019c10f47dd80b6091422c802f0f551f4616c8131115a1eee90c83168f4f16fca6581fe8ef34a040d2470f9ffe3af22c3d1c5001a499a1eac00d23210cce34880f3098109e63a187790b0e1eec13c870f0e261f743e887410fce0d941a48c1d06661be41ea859f1d7a1e9c60d47e78e7e1f743f2c38d17fd0ea61d48bfe86270c4c6fe47dd8e821eec3e887790b0e09e460e91f514ad1f5623a881d21951f4613c8be28f9b06440c58a8a8f97003c8c147bb84f21d0c3898c048ef31d0c3bc477ba98654323bcc27915ad1c1e0c78b088b0f1c1c13c874318410fd67c2835686d716fc94c4367802202b21abc5bf10d10cd62c183c92569064e39f8bfe806b05d401a8193066909e639f8beb0e260fcc38785ab0b3e17941fa836706d60d5c39987350e821cfc11d82411e8e1ba42c3838b037a1de40a694ef24fa09e45cd458786923ce45ff833316022a0ca848cda86af1cd4387871303b63a547a383570f763ce222dd12d241a203a189c3131e150f2e86a81e086d70d9c39a8ebe86cf1c4c387859f06ce161c1b583cb278e0e2c22d8dc687970dac2cf909e86d716cc1b3858723460dac1fa87130df206941e587411d0a40640c8818f144d0f2e3bd923f14720f2c540458786ce0e2c2c347118c8e113a2c3c36b078e1c4c1f987110b0e1f2c7bc801f00221f447b7874104820b440a681412986523c9168ac88f970dac1b383c707e61de43e6477b95fa0f2c55a47798b5607143bd458786d60fcc2c382090f99161e3bc858707e60dac3e645878e820f1c2d98367038a08a41b583f50e260fcc38787110b560904a5b814d02821dec7bc93c700223a3c7488e23291e161c16b94c923ea2f2a3bdc5e50fa91de61b58367078e1c4c1f9870f0e2216cc2d585e5031628bc0e282290e820904a5b814d02821f742c3d4c3291e48b4525436b871a0d9e1b587130e1e0d241e3836720fe2fec1b386f907ea1c4c3878349078e41fc3a0901917f90dae38983f50e1e0d241e3836720fe16cc2cf909f0e820dac3e581b903b6088a1b5cad314a647d45fe43678e820d9a1b4c36900320a2a1b4c1a1001a0a2a1b3c77b078e1f2c1b3859f0b6608a40dc8f6f25010d9e3bc877b0f961f94389870f069208641b4836b06ce36b4ac0843f0fce2b5452a8c0d0b06161a3f3c59f0f4d0da63bd87cb0fca0864389870f069216ac2f283691e0601a493943698ef21dec3e587e50e26167c1b487a715aa29549018c0c8fcb0f1c2d9859f044649540dc92808f971c4ca2247a783b6427a3bdc3f50e261be43a0877b203230323bdc71318151de63898bf0898b172c2cf904320f90fd61fa871307e61de4262838b07d113161fa87130e0e1c3c608838b03521e9a1fac7130e0e304426287cb0ef60c2438383cb07ea1fb4092908914c9131626287cb03ca1dec18487790e261c1c1c69445284e30023e5c7790e0e2d1a3bdc7790e0e16ac2f294ef0f962d1c3bd83f30e1e1c1c38983cb0fca0e341a483e920fe2eba3f2c3f30e2609e41c683e88f971f2c3bc87d187e61f363a0823a8f9717942d587070e2613143bc94ef0f961d0475a8ea90f9a2ecc59a8a49178a0f2c0c590ae8f9b0a546268c11223229923e5c7070e1e1c4c2cf8eb51d521f2c0ee8de9052a2e823e5ce850322311c2a98fd724b21eee1c683488ef31c4c38383f30e1e1c442d985ab0bca1de43dd81c507ce08a43e585e9296e1f341208141029a1f441c594c30fbb00441a687d5a9de0dea3e8c2fd245a2f4a3e7c637056d1f361c687ba8f971c1ca148c4c8f771de426287130e0e1be43e583c70f761f346088c4d219608bc3f28a65216e1f74908855d1ecd1f363898707098a1de43dd87cd045630448728a648f9b13142df85e90e261c1c3bc87cb078e1eec10d870f06920fcc37c82411822278c0f58333219639c43f381df0f2243ac70347cb8e261c3c1a4877b0e0e1e9a3ddc70718011e9e83f8c008ef31de43bdc7070e2630423bcc7130e1e16cc8d18349098a)) (q (ReplayFast.packedGroup 6 0x162c1ee9063048204a462283830e7e306c624906110621fd441490b7104e219c82185830b7e2f9c623891b123a062c6fc88b907fa07fc88e81e905ca00b43e743dd8aa60e0c1ee47cd8e7e31221eec5e90f7608ec2a98a5f0b16160c1b281a50f9a1f441f18be720c220a485b88272086160c2df818b1d0e07fc0e7911d21fa080c1ee802d035a06c447188e103d21fa23e8cb85190e439c69c47cf922e4b423e6cc1b2a462d023ddc3870aa51c1e5f38b4120c2209c82181e51bf2311a2a9c58b0aa6297c1c78bfb0e0e2b7a078c0eb01e11c1e6239061104a41a43838c490e7e3112383d37d18351ad62bb91868d6312ac183459d8e8631222c5c7471889154e2a98ade88ff0f442c183f708fe41722a9ca5f0a2b2fec8308829216e55545f344818a2a12045af4515a9062d02240d22121fd11fe2c5938e88970f2495a90cd0abe15747b487ec884b04ec1fc441b8dfe19421cfc0a30a2900d60f5880f0b9645548969215220200d21b8c58320e2500a13fcf571dda0b9c727425f91320842128c5cf21b506f6035856f0b6a1204a7f40138a32045c4b88a49002609fc0de832504be0e7c1b8825124d21b1c19281170a3205ac4b891ed24d613b4936847f01de106c3a3869e8837181c3e7837706960d4a1b8c519022e25c413f81bd064a0e7c00983710836054c947441b849e48b417e88fa86e3146408b897104fe06f4192839f1492004c12f8347046249a40b5841b22ee0adc1b88117068e25c428c85170d6e0a2c006925b0896268c938859d08f213e434783c70aa62f8c4d38c8d18ba42d4645441b837a0c9408b851912e249a413f839f056e0ddc363926a873f092c912926902d50dc6439844b051506f60098231149206f41cf425f834224cc024816a837b097c524801304fe08c40de43478d6a51a20dec11721c225c428c85170d8e47b493584ed21e221cc0de859d0b5e11241e3837125021b7c0d2841b04a20d4c9cc827084bf2924009827f0462045c4b885190a2e1b1c8f6926b09da43c4439859d0b5e11fc224839f06e24a0436f81a5129e0d4c128825e84ff0d1c28c8707064a1b6435b80130462292408b897104fe10940a9926925620c1c47d44258a32045c4b88a49002608c438383250db21adc13f86b5251e0adc212800d09c30e2c1454425822e25c428c85e7236e00a492d844b221109fe14681170252092c13f9269074205ac02581a10052015c92d89a322ee11e416982ef0f021eec2128f4d1e5239d43e88e0a884b10943588f2d1d22380c01e8d0e884b39ec72c8de11cee109473e43478a321c1c1928a49022e25c41a387cd049649a40b5804b034200a4270909e8f9b146408b89711492004c38383250f9a054c80588568f9b05ac958830711f249a21a3ca49034a1c1c192811712e21464128926902d6215c025802928b6146408b8971002608c438383250db21adc52481a504a249a40b588570f9a0d1a42bc519064a1b6435a85e706a60adc1b9828b10ae070c9e1425184a2092c1a947cd84fe012c7bd802909c3167492d4347802629240d285190e0e0c9436c86b70462045c4b885170bae13841a347bb9e363c847928e8f1e3a109470046b18f764872270c707064a045c4b8851909c2092c15982a502d626ac6f944e183ea045c87085190e0e0c9436c86b10d6a25c42f3835304a20d2c42b92690c0e0adc863828b09c2070c2bc434784fe0d4c1c5834684ff045c125926902d6012c938827f07d51c1e0098a49022e25c428c870706424adc35887cd049624e4361830302a603bc4d582bf24e1253e5758a6918da31c4635945d18dd24e652480130462045c870839e8f9b0c8408b89710a320c1c17f936102a6093c87089a513551c1e3e6873f0e0d1f3611881170a320c2436c86b50d620b3449c815313461f3249cc3090c1224e2383c231022e1c1c0af815312624ac449cc39f21c22542383c2310a321c1c0ac89a30db21ad481687cd850e4a744248edb171d1c1e08b85190a2e05ac36691ed24d613b487883c70b3a16bc8f08939179a4aac137928d009e266c3838aeb28c229a2383c7cd0e0e287a49cc94f255609bc9468725009e0e7c870899b1272106e20d899e92730fec3f99097127226740c7943f1642245458e499d9442289c511893f8a024ae249cc89f127e24e40c8818b043a2a724cdce231d320b7c747494f971e2f1c1fd87f3212e253c8798bd3133629345ed80832ae1266e48a9509149d253e50c8acf159a2b2c2c1906c8027045c28c899d00261b3450840138a32045c0098577129e16bc4b8899b0b624d3c0e2899d0d6e08943a783ea8027146408b89711336267435b8221044e16c4851874f1d36004c5224a49822e08ac0dc899d044e100435b838d1d352916366816e942305bc020816c935b25c4192926902dd26ae08b816b01de4e448db93d48837269c6418c7918fe2bb420d8a6a934f0fdc3f99097162641cc2f88c770a0231f24d2d3211ff621ca4d1d25b08f226324cfcba5175629145d38abb21222ea2009c01300360e2c1c680ae933b045c28c84ed10e616c4a4c499b822e00a48db938524b5264e00a85e323d526462d083c2931f0a5c7f392e6931b003400b80fe930f016c320924a930b1c341e14971882e25c24c1c2d71e3d260622b883a92ff1df43e345fb8bf617f435644e9882a) (ReplayFast.packedGroup 6 0xfe42a68b4a87db0fb44628ebe8a9b0e3403d8235071a153437f8bff072a1944648454d872a31a43748eca88b7443c64543f98ee618c41fc8aab0ee64da4318877319c20fe653186fb0bba171429c818d0afe15343708c0f03d6217c1e68249a40a152c3c590430f26116c20887e120d21fbc4378249075645b41fc88b90cbe0b64243c6f5090e1eba3b9c02b1a7e1dcc318802b0b8a14e46718aad275a07aca94885f0afe2e2c3c587930a96145c119886f1a5a42f438f85db275e34923b9c6310efa1dcc5328c4d0f1f3d8c413904310be3042272c4e51ec62094413906920861e3c53c911515091e3e42f878e8ee7177409485c50a721bec625857b1ec6209441387e12086219c45c8b9b150607ac1e68a450756206c3b994e89737424460741fb99ca34f40fd8aae8efb00ac3188c4f14ce07ec609410b8efa042a5c8d37d167529262e286e9209e47f2318c631071a29240158c5517220f4c8af8a6497232d2c3189533168e2926318838d0c622d2c5c88a488a9b44a42a64b91979e1beca998a2f0afe414c1c18b38949318c40158b4b172229245334b91aa662d225c7c19129c918c63188c50970b0f4459a8a3e8c632d2c03d8630970707947b98bfe8c6300ac318890ba082300a318c6311692447c1e3839517de0644374890b07ed18c66018aad0c622cd25a5c02b156b0fcc3a946ef8e061bba525c1e5156a0f4c5a58c5d2a36292a5a5d1451ee6322a55acc8d156a3182595ca3b148228fcac58a3296430f4496f48178b8a205c595886d0b2a2c8259ac18d0afe1e1a595c5c51f5a205c53c8a7b10da40ea590c71d197e08e453c4817a12e205c7b1886b14ed2c4e0e283e706be0dea2a9c3e70aa5142e2e7850b2265154e0e2855321c100ae39f802a9603127c25785b495fb00640db91ce94d3151c5344aeda0e629aa272c4e5154d00ae3a0802a84db183c136402b8056312c1ca857b0e7631448928bea959f0f246074acd83ca2ad23b9c2d70ee52b2e59c820f168d293e2d682209217242c3f74a4b997e472462f48e796c22d2c5b1820f8322494a015c74114c600ac1078c4b23f22d12427d4b1197d083e1f982410bca239c10781c507ce54b48d18227206249542d682bb109e264e09086bf00d218541bd83830699083e0c6857f041d239e1f9824107ca3dac0d5920b18951e3e66e91fb193d00ae3a0802a84db185435f402b8f1e00ac531422583ea3dac112857104d9083e1079061104e20a482190b710be175e9118bf089cb3374aad8cbe841f2ff40d9908b181900ae0c6857f0056312c8308829216e488c5ff4055822e451a015c73b005601542bd8aab224a0e0c536405594c200ae2a3818d00aa00ac107873b09ca4184413904310be30442e29061104e196445a841910ce410c0c683e7038a43e42ef81ff0e3e078c068867b234608a40a784be89cb1cec60681eb1f5a0e0c526420f98624184413904310be3022015c3e70e760714a2581290bca0e0c0fa8713230e3dac8528fb3034a050408b814d0226051c087814f002a21ec1a080290056083c13682bb0d7e3e6c333830100a612fa15dc6470af109b62eb84e4841f35d46a38d7906e635fc6bd8d730c460a8422c898680ab06342bf873b0b8a151c24285d700aa312c83088272086196442f88b519c2083c24781fe80ab12141f3873b038a512c2f2838303ea1c4c8c38f6b214a3ecc0d289930282044c0a3810f029e13942a28d5d11ce00a496382bb04da01523c7c73b0e821e3c5278a4b145d2aee8208a76956b0f3c8a24a4b949615eca2993789497079453b83cf1495293e3c78a2f0706293a534c1911231293e53091c914a11e3e3a0878f149e06342bf8b4320c220a485b92231675293e1f9823b031a151c1c181a51d0920065c39125169d1e3e8fc87410f1e0e0c7bb8cbf27ae52c23c7c1e5031a15fc2e282030f1e42dc4004a4d97d21ba46264a4b94a6451453047878f0e488a524c1e50b8a15fc0c6908c841f43e40ff8493041d01c60898070948b07ac1024a2387ca041a510ccb9216a34ca50cd533188500d63f18034934b06f42bc49398902306a383c877212e527228ac01d224d12061cd875115be1d2c52f838f09021454621448194be24e44d2848107061c1c831823113ba30bc5f38a11831655aa383c74f1a5d120652f87070e86310c2408c48935716bc2d883be8e0f310c1be8706934f219c82193ec934b2b7c6058a5f18860dac1c7874f1909268e0f5942492731d442428c4315be0f761ee838d1271266e09d85f087bb0f744cd8bfb1836112c49c839517cd2576382842490f3035c187942a884b07ac2df906712ba1cac43c82050fea10924cfc59f0b5e12f24cec05f2739266e1cd89388c331864014495180fe466a49cc9391889253e41288270fc2410c01ac867006924e61ee874f0e7e297c3a38c1b1892311c48ec3cd06e1246e2048ebe91f7321c1b58aa287bb0f7456f459d8456418a2c5c6a70f5d0f7660583dd0b3a0e34622858b18361cfc62488f997f6238e85a8c4691c32e145af90b51705215e1e88bfa901f46f43f947e9a0822ffa3e8cc492a36311a3e7c1ef1fae207a2cec3dd070e16723ddd04310ce081438f80d1274516762ce908516821d2c2df81e5244241dc37d8c4687bb2b7c1ee8c0a8aa70ce43898fae87bb1eec52f85530bd2))) (q (q (ReplayFast.packedGroup 6 0xac2ed863187ba310a2edc71303ea179c29f85d10b6a4784740458b87ba34ca1f6c6fb2b19079e2ed91ba80eb15f4009402b83ce1d342c5802b03ce01d41f686450e8e18c432f91c92a362fb232fc38d07a6292c9aa8a49197d18c63a3865f170e18c483946e5814649da32fc38d0e36239c59087928b170fb403a81e70056162a322c39507d9162e3a3838d072a1d343d7858b171a083c5a9458b8c8a162c3d7464599864d54649458b841e292a2a5c825024a3db460143ed83ce1d1c0f3802b07da299c3a681e700ea152c1e9858b07062bb45249073154d162e0f380750a96162c32f857b270218ba2c5c075072619142c5454b947e42d451983831462083c3a68a3a87db01d40f3802b0a96558c0f3874d0afe01d41f68383100218c484943ed80ea1b8432283ed0726239a370cb87216a2d822a5c57f031a1714ac78b8d0e9a2e24107854b07062d4a32fca6b26aa29da322cf6310621fd441490b7104e219c32c90430bd217141f6862f16c628cc46988d7165e39bc0c688b507fa07fc24982e5122d18c61e98aca8c5f546ca918a788b870f4c5a1458b8b160fb45b0884f14ed0fb685a83ec8b170f441e98b6080eb079c3a380748a9b1dcc60144e587a22ff226bc3d10ef9130e1e883cd193911de06e8a0287f30b9c715407583ce1d3403a43af83d61f8c9f287ba85bf20948348c11222a3002124c59b0b52130a03ac075071a00ac12482df075e18c47b1882520d2083c9be8bde875f170c85a8bfc874b13f4220917f09ae4f8423b858a85bf313c2a68c5484930e5403a4239925e08d600e80288447539460041fba492022a03ac1e70e9a079c3a38074839b0344a104075805608d40fd85dd0b8a14e4124857b1ec6209441387e12086219c03a8a6520761bec45c86e114aa07ac1e683ab075e48543ad865f219e225c16f848b0de901d601581e7046a07ec12483f90f1e08e42e28f63104e196445a862f0832103c821885f031a20a485b8867104a41a440488310af61bec45c85df03fe19ec24981e30b2607a4068803900ea071411194e90ace1cb417281cd074a04dca9a884c84470fcc1e3822318125084120407581a219ec4a08c99284212fc3b3850d0a3a035c03a8c9b192e21349bb86a50d050926015823503f60924553936919b9092653086fb0bba171429c818d0afe1bbc37087d5181a07ac124885e83f707ec533857f189e500c413904310be304a1fcc36507f242d427243f98f0a2a1c55483c920e508d60f3802b0c8a08d41fc86e714ca06342e283f3189a3d8c11c8825104e41a48218659116a103c3178c0121c2418c120811717da480c372910321f207fc2b581b1035a07a401c8929187e208439446e78dce29841078a508dcf0fe437d85c507e606342bf86ef2b1a1b9c5269403104a209c418880920861964433820303fe22d445c859301a2103c20c84930cf61bac120906310d51baea108be487f331541f983f914e2083c55443f987f217142bf9125191a3184a0190e120c6209c12090430cb2219c0a0814f21f207fc45a871f083219ec24984bf190119160f3802b046a0e0c600838318061bac40b8a530dce0e0c2e2818d0afe1914a018825104e20c440490430cb2219c2ef81ff116a22e42c9840f0832124c435c67b01a224044e98bf700ea035c25f884d0a1a14743418bf917ea1a949bb46eb8706294c1c18c010afe06341c185c50c8a500c41390430cb2219c0ff88b51172034424984190cf650845fb464587062ff211ac02b0c8a08d4532937d10ee425c7b18a60846b06cc85a920b1899079e11a874903cd127e24f80fc8adb269487044d9822e545a0f3c02b0b8a314c625857b1ec620944138809208619642b68beb03222e3c7c5910d211e472410181ff17fe1bac3728c0f168a164c0f481e70072418c870838d0206312c491892507e6298c1208117240630f42b481b109b220863b086a5104115b60158c531ec6209c821857b0b8a15b45a291f9250e1f94531456d846a15b41ca8a628adb248c492802b18a61c6c2b6885f17fe3f0c6074815871a2ff2322ca67031a06cc7f88c4e8a97152c32247af991a2e249aa8cc08f272d3c5c78b608f0b06cc59a908b24160f4466f4645955229045668a7a8a97152c66091f916c9152e7bb8b8923f62d9211ac23518a1121e8878c8e846b00ac11a864518a6303c1e68a49090e0e545f54487981e314c4f085c5079a07ac43c85dd0a72298c2bf885f240a152c7d6892512461e2c3c986e120d221bc8b688b90cbe121a37ac6f50f5d035618880d48ecf42d44f546458c8a3142318c631180119163228b4b0056314c3b38785179e2d123c2d11f078e29245f54767872a1916015864518a2314c53186fb2b1a0e0c5f546ef8b8a1d9a322c81518a115b62ee8539036615fc37b92170f0615b41e887d906de1914826836d0db61e1432c90690b8a2e3c3779066902b00ac5ff90b518a51d9e7d6881510d5035603e90f480eb1d9c3c9820303fe07a40f380d50ec206c403a81cc970b0f3460847d5879a30323bec3cd17e11dce1e48c128c632e3c5f645c3997e2e3c645454d841e2fba1fcc1910b850fb61e88b8503ca3ddc8a28aa6846b00ac31883f9169615341c6823507e60fb496585c50a72145c1ca8c550bba33846478d231a562ffc0f583cd0e0a1f522a6c02b0c62) (ReplayFast.packedGroup 6 0x52bc37f81e718810fc61198529074254cc2ac8c03099a299c2f3874d0e9217340fa861904661a84294853f0a2e00540dc911f29da535c83a809907e2097c0a2814b02a2133c180913d11fe00a230cc53f28723f4a266c1c90b9a405c9408183099a49522acd533074208cc2e685290a2e00541ca9149202e182c0c1819f224e300c53384cd878e1e1c2c28c06890708e40158741189108e6290802b099a08e438d9591189e312429f85d31fca4b1402885590456065c35f81b9045641d42f381f50e1a1364a6b85b50c32120a2accfe5030615643b98a668ca33f940c183830f1e1d1c55645599fca060c2e9853f0bce0664940927d02ee1564328881714f5066638681f5269e06622cbc4f7101d15661f0855386f60e2ca7741998bce174c0fa853f0e1a16d47f292c500a23dec0cc91d310c200a4066835f13091536280916284731334290802b0db608e42a687bb0472154c20d8c4f0cfa0e2c533853f038a179c80a8579087e54241e3837b24fa16841148103022e20e22a9cd33190e336447d844b071a32f22a6c4cd0056148436d82390aa60e0c44f83950ece15642a695088ab317645438aaf14f607ac37f83c9219a4ad43f787f50ab2410c433859728024852400c78f211e2a1a3b3cd2119a22a6419a8383196908e644f81f51002312462787672a321364a6b83c7186e06e4115809920ea0fdc3f990970bde17c42c084f71a2a08e40cb91168ecf313c29f889f0bce1d9c0e2906321c215e40818117029a051c21f838b202a208441c8a9b09ee4584426c82b0be120e6830882510124584620482199022a645de818b0b064e8488e80831a21205e8308583105242dc5f79211180506060cb81809003179c1c18c490a7e0e546278a670fc70e4c9e08c0320c220c43fa8829216e160c0d983fd03a22e8c37ec2a10ddb0a5478546db899a2ad233ecc8119a20dac54c4553989e133639d873f0a42191426687e304f2154c1c683e70e721a8c625867d14c6179c29f81c50af210fc8308825101246a436d8c8f06d6338236dd061104e410c0e286db23ea2faa36dcc6519a637e408b91ae8d530dac5f6467d94b630d460491f517c9154e26685210c8a1f8c29f889f0bce00ac2a98c4b102e2ffc5678801073a08ac9e08ea91d7e0fdc39b87ed0fde1fcc7658ec51d921f6443390970c4619042f785f10abe15742c084f706da193c36d883d107e20cc41c86a90dda1bf433e871e902f2fdc604844b17c920065368bff08962a0a3f1c383072a298c6258bff159e5422266c645219213343f1855314c51f8e852853f0bce071487082bb022e3e6c7404793885e155a2a9cc4b20c220a485b8bff2aaa2faa275c4eb002913368648c4b14c60f942a9871303ea418441887f5105242dc2c183c50a7e0e4c5ff81b30aa20ff40e88183124e2e7c041909f0aae218c6148e8110c21334161939b004d1e161c68a9c8c8b00ac62245d78056310a290c5210056175c3a384850e7e162c32287850f261eee115838d0f5f0fcc1f5854d1d7d1e4e242858b0a4a313c2df8793213a176a3c9c8272142060c3e585d1112a410c43381ff21f2423c0688ce5112651e438f843304ee0b2494f8bd88f0b191429290a1033e55a40c1909d113a0e0c1f983eb189e24bc3c78785022e49c23c7c5bf0f1d106e20d86f58f5e1e4c0c586f48f5f2a1c53d844b14e11e4e2a88ca106d6318220dccdf1a7a330420d8c8c8f1f41842a888271e0232823c2c5bf150e2a6c54a908f1f0a4af2322c1f50c8a06e411594d7013241d411c8197214119162e8853f0a4a179c32f8767038a418c1f090e10c8a051ca04875f0efb49f41bd4767989e1bae3758a6703162fba375c6511805197e44e81f5070642840c18893213a106462785bf125e4b041c9865114f632bc65b8bb10106466a328c55114cd175e242802b0bae06e411586510e361cec2c595911fca02640cb865f0d7f0e341f983eb125e449a32fc1b9045641d40fa94d7135200a2328c3f30ea608ac1ce81b9090a43241c686512ad222542e8809904ea197c2df86bf17c242840c1908f20861fbc8668bde8d7f4f2c84f465f84563a840dc839d0bce14fc80a8ea9071a432484f8ec5212a0a4c9e24651871a43241ee86eb19aa2fec1ca86ff0ca2320a2ebc4850056175c3b3877d0cbe3f9484e873b03062aa435f8a868efb1ad47f281830e76313c3b9c5bf20c2209c821908f18251d9e2ea84850bce1cec0fa870d0b1614fc318d2c51fc63dea2edc5bf20c217bc2c08a948baf176c55a84850c62175c53090a10306427452a86bf8b7e423c82188270bde160452c45d7890a18c42e8876718961dcc13c85d10a7e179c86d85b508f61afc8308829216e209c82185830b7e174484f81830bad1dce0f892808d7f07141f3873905761afa3b3c53f2142060c84e876703c6312c2df91f68ecf060c3b38c4b0b7e160c83088271052410c85b85d7a11e175a3b3c5e7038a0f9c5898229022e1d7a318c02b0c611bbe2df858320c2209c4149043216e42ec37746f598d20cd463046efa11e488c65045db8bb62ad232fc3dd1539176e015865f0bb51bae1ee8d308cbf197c373c0f3021e11f41618f888cbf197c35ac4850c61197e2f3853f214a0f9432281f50ba23e3435f86470af21c4c00a83c522de10cc84c4645822e1ad402a45db890a)) (q (ReplayFast.packedGroup 6 0xf947b581c303ea1c4c1e290a5113a07a2112d0a507e6288c29f85e7044a06e42bc8fd5213a2812112c3e503ea1c4c1e290a507e6288c1208f6b0386089411c887f03d226ca11cc55121762762112c3e51ed6070c0fa8713078a4294501888d03d322542e884950d725412088c1110e7631220f3d063071a0902088c7cd13ba1ad461781111a5e2a7ca4e88310fea503c1ce8bc282231f341f981c904821ad469b85e707ca1c4c11290a4815700ac0f381110e9a1d240f48239066e02ac5ff855d071a2aaa055c7490e9a02ac5558ce1072a121a055c36501550cde01581110e9a311211cc1e90e921d34622823917fe0e0c2ae8b85066d157660783cd295a237a11cc3d1295613620f4d5330e921d340f48bff0dee0f4411c433789b2062c64742398aba405a0f4c8e300f632ea088c1e7005608e4088833703d23f9496281830826014426785630b7e14a42ca81b90456065c83a838d12861cc401483c729ae0fdc88383f08b2b3f940c185630a520cdc52a4563899e4b1420983370e4e0fcc530822b071a254c2b1456b8456158e1f587308abb060ca2a4529879a16fc382872b211d133e7f2818329c907a611c833703d2133c1c685290b7e157410e8c9e8abb16fc0dc822b01321bec01a89451286449c1e381fc8a530e34115872707e6130c8d944cf84560fcc393836507a246ca0f4ca650472133c53083370a2e0d940f490b5150a112c53744cf84720cdc1ca84cf14c2299428bca55006b1bec2df83cd129e1cacabc803510e9133e1ad85bf216a0874542435ba16a2a9a19bc33706b63f94962805103ea1c3410581b90456535c0cb9075269e00a21adc33703323f940c181f50bce145c1f094e514a50cde19b85bf06b608ac2ce9033078e133c0fe86fb1801133e85a86f70b7e0fdca2a87f30306425c88b85ef0b0230aa1adc529066e16fc393835b0aba294c2f3853f038a15e421f906321c205340a38117020640545218a5d156a133c9d08a5b14b23bdc8b0455d8716294a294c3950706294c1ca835ba16a299219bc3370b3a298219bc1e9045640cc1e383f70fda41a47c0937d189907a655390b514ed044601581e70222072411c85e7066e0d6c2e98529038a0e0c93e81e90aa714fc2a94529a0c2209c82185bf1fca060c847847f17e10d6e19b82390a7e179c2948559038a0e2c80a909320c220c43fa88270fae160c2df83c7079a0dec5f08b950662062c1fe835b053644722acc47f0ab20dac5f8455998ae247462f452987060cdc23f909117e10fc62d081e320f90cde11c833706db3f940c187d509b10cde11c833706da33746458705079a0fc21b6c7d50df6172c2ee83f706da417c3f687ef0306062c2b1904310ce42846318c7f242a22e40f5848b10350cde1c18239035b06b466e90b3197d06b626185dd0b961bec85a8c9d03d60fdc1b6905f0fda1fbc0c185631036410c43390a1148a22e42458cb0822300ac0f3811103ea072411c85e7066e06b428b81e9878e424a0d6c33720c2209440481c9047214fc2f381ad038a418c1f090e10af2051c0818113021e045c0a6814f087e07a461f9161099e30d20f4d44b0a7e15e49b69061104e219c39388b90cf60e2c80a837b068200a455a86d903633f542178470835b0cdc23f8c0108fe418441490b7104e219c821882520d21bec45c94750c521484901818b1bf21b8c0d5856b036206b42b381ff039607a439483c7005a19748c389051202455c08b86a717f1148623f8bde8333082c0cc4337870611fc8308825101208e429f85e707264f048498337120600741e381ab0ad2461c0818113021e045c8718bf9214245845fb44e588fe2e4a19bc47f20c220c43fa8829216e160c0e883fd0dfa2e4a088c02b03ce0cdc0fa81c90472179c08883e109ca145e29f870d0ba616d493e89aa89cb139483190e1029e053408b81c5028e179c29f8517071640546188c3b173a4e84613808309ea383228bc727156913960e484cf8ba207141f0853f0bce0e2c80a877c8223133c11c40138222004a267c4cf18ba062c27284d9a88e0db2267c6f707a242d4a2a818303163f94645433780560cdc0f3419983ea14fc2f3870d0332174c318433787062ff411c86f707a242d4a2a81831fca313211cc239066e2fec26787850fee0e34540448390621fd424144cf9886418441887f50472120e1fb83cd18150fc60c5836da0be0fdc2b5855d21ed0cde11c836d066e0d941f9872707d616fc1e886f707e206e4115907524aa16fc10e945512c2258c0c183ca87e30874540436d87a2542419bc23904d342cc66a4239866e08e42908bfa84730cdc13486b5185e08e45fd90e10206045c267423984720cde19b83d10d6a30bc6218a5f09b2172461c859707ed0cde13483d121260fc2134c48304d23f0c5fd4269872a297c24186b5185e0f448498995132e26640d986f70e1a07d49a783510b920e8482e83f728aa165438087ed0fde060c0c481850fb2410c1b69425040a0cc419b8bdd01a60d8c8ad89850fa609a41618ff30ec1120e35a8c2f0906238c28b88f90a43167452f451797f6438408181171432133e830882510122f9c61c92030ad24582266c3d1216a424c6984483870623e21f8cc830316539211cca191971079e29082390e9a1d2428b82330e82120c61b85c907e2360469f8c1303d6) (ReplayFast.packedGroup 6 0x33321e2d0b513e6112c4f343658ab229e401a8a7286b7121c01a8c98866b0f4423f833512ba2a1219ac47f07a21bec2439257084a29fc2c0909d14f9082e23f90b5136906b601580ab011a04440c9820b102a06b43ea8be914c20aee0c584d8835b0e5410583830359082e15d839504150aee85a845b19b906b60d68a7684170d940d6835a8327277462183dd2aba07ac6054111811a02ac01581110e1a082c0dc8193057614fc2e98335066f1d1c5ff433583ea179c2b642bb83260aec1054193899e064a105c70d03ea179c1f9824104160cd41f9824120c62fea19ac3f304821c340fa85e70326082e29f820b0ba63f94962819928be1f2c02883c483270f444ee8c43098a0f72088c08d015600ac0888193066e0fd419a838d18010cd61fa8335071a240a19ac335090e0fd420d838d17ed106e00e81b9071a174444a853f03ea179c11c8579087e106c84e8bf4883717442f3850506ae209c41890430fea2fe485084d30306544c0ff4335866a0fd60fa90b507ea0f442df853f29ca41741fb81830df213143f9909710d217c427f8c350ba2436c8178d1287eb42d44f1433781560fcc1209063066e300419b80ab07e60904831808d03261bec4e98a5320c20fd4412852120d2480c0d591cb0acd0fd6831858320c220a485b8371078e3dac0d58393290a139219bc0ab011a064c19b847f14c90cde85a808c83270cdc0c98814866f064c1f9824120c62ff20c9d0b5189904464ee81111886064c15dc38d17f5064e1ee949d104a41a49be8c468223277439383f30482418c08883dd293a20c43fa8bfb07a20fda088ca211a610236055802b011a04440c9873b057613ec19b85bf258a10647f2818307ea036420d908f2086209c43487471a4a427468c441b871a32821fac595066f15542df92c508323f940c1833701b20fd4847844b20863204413909d10d231ea1fac74719c50cde4fa844b13d10aee27d82bb07e6090439d8fe5258a014420c84130ba614fc2f38337038a0e0c2bc928128be158406c82210cfa06f4a68889528ed0cde39d86510de90aee2df873b1fca060c4fa9465136d064e4ee873b0b1634cc66c81eb2ab9044604680ab0222064c15d8337083627942e481eb2aba0e3465a85bf214242740c18caf07ea423a2e4c08d0222064c609441b811a04440c982bb066e0e54609844b17dd036606c949d2aba209c2c988071ebd0cde055808d0222064c15d841b0b920fcc12084870bae0e0c3188337155e0dac64943378c6207ac243867d0ba236042f386ff14ce16fc2ec9061104a209c40d904307e20cda318c5bf150e31a430cc58320c254840c588310f4e44743fa95108baf29ec3778cb48b9327d44db89ef06d60e0c4f4441b815602340888193057617241b285bf0836121c3b390a1213a060c2ed8f851001172650a89f5231e26da15dc08d0222064c62741e9a17634820c9c0ab03d20aec39f87e50325165e1c68bf0866b0e344e942bb83261cfc1ca8c0f08962faa0c9c3f30576064c39f8c0f066a298a15dc53f0bce07142bc83e70e7e0904a96822724aa40c415d84e71325044604680ab00562774088858b1a6634e466c80d90a0655ec5b54111805602ac4ee85d70e7e0442262d071293904461ee80d90b7e52744139043148a335a046c0ab0056044404684c503723f9427d85970ba61c342e4853f03ea179c4d245c98b7e06e40c183f3020e4dc41e381d907ee1fbc3f99043212e07fc2f8812f027237822cbc73b13c913ee39d8c4e898b4b147f280510bce14fc38681f50ba6066410583f30482517c3e583c5a2de26949b841e780d6139c47b408d805602ac088808d03ce131424384fb078a165227dc4c5078a0fcc1209063090e27ba262c3c5098a165c0818595037207d42f3838d0a7e256c6618959196a22542e88239196e15e427f84fa8b2f43846014595871a27ba2b1cff909a913161e283f30482418c65a84c51569079e1e283f303ce330226ac53f112a174424acf9522f90f161f9873f03ce2ffa0f4c73f1895023601580ab022207a404683c5090e1cfc4f242258a3a5022046c73f186e04441e284d50372089439f81f50bce1254081856309e6141427f808d18824b048d089888ac7174429f8c55003a24bc9608c410af213ee21f84d2892b04442e88895037216fc39f81f507e6041c9b883c707ee1fcc84b88690be213cc27f849508f23dfc38b898913164f9a24acd29092a345226ac73f186e0d94262c73f0cbe1baa112c5bf0e7e14fc0fa85e7142a281c4478891044a174496081b9141615e421f84c50206134c27d909d1401134e2df85f1104a134c41344c58e7e07d4448888f2582282c0dc83f3020e4dc41e383f70fe6425c2f892bd09e6131450044d390120cdc26944c5a05e125621381d908e10f1639f8c4e83d300ac055811103d20f1469d8a13090f0364a4e956b104e060c8218807123d0f162e4853f0156179c1f98a23214a040c3518c4b078a06e42bc84e7187a11ce27b884d09a90f1624283f314464294921824113c203642818e2d252602f407c80490aad07a608883f303d21d4a19bc53f0b2611cc26285b48473436ca338f94844b283c50389b7217615420f4c53f0bce0fcc51190a502061a8c11281e9037215e421f84e71faa427468e8d231a36523427f920883d30fcc51182411866))))) (q (q (q (q (ReplayFast.packedGroup 6 0x425c4348b72875f1cfc85a8b4886b7109c861422384462712112c07b01562d141128c4a866741044f7951b13d9089611281b517fd089682089d28447272485a89c6840b0814111873f06b5088e102822306661cfc5b1822516c90cce39f83f508fe42d451f42058fd20cca0dac5bf03ca3db43cb9043040a0494412899b03690cce5a18bff147a15440c58b50811b01ec055802b03fa0e5404641e98e0e4df2046c1e90e4e0ccc04683af0b7e18bca8d9523291626d42418503213a2a5a1d7c727079d0cce0f48727075e112c112c2250e4e0ebc2df8333216a418446c88d5138a209c1b88487208623145ad83f1213a224c9608b59083225445ae43338e4e0ebc21689af213a121c51b4225947213345af41e9844a02340f485bf0e7e0ccc6618a152072483c0c190a11a4d0cce0f2845b213a41044f7955d196907a639f8d3d155233049ee8a0f0b96483c0f48fc6811b07944ee808d045b55741ee42259682088c39f89c916ca2904243841b0aa1088e39f83ae83fb1fa403d8b44815701ec0558223045a08940fe8333084a546c1b64425979e3132199c1fd04461cfc48541fd80f602ac111822d03fa08961c6822483fb01ec111873f075e01ec0fe42698a4a0cca0fecb4908922d1c2df86fb03f9089639f8425044a16fc0f2879504d24faa112c4c3044a2f3c553422587a648ec3cc90b7179e322c0c5949f2456072c44f858500e6089468b44c3a7b2130a212c3f3047610942698b47145e418441887f507fa0c2483088270b7e410c41288090b062ce40c592031bf244740ff85690b2601cc0688171289214642958b7101062cc2269c73f09a5135e27a917e884b1cfc1c5842489a72d3c51d8b890316170c26c4425884a0d6e1ad84d3208218ba269c4d3208229ea269c1af1fb6480c63044c3991a2aa4aa88d3c86b74f7410e8abb2aa20d6a212c3af07ea112c85a8b3a87eb29045a9924716c908b61c18395015601ec111873f07ea1094261822d208229e2261d3170a7e546c82087e314f5120e22d822d155e29e49838a9288b7546c2a585da884b1cfc2128b8d08972d8c23f8a3e884b1cfc212873f08932cec1e88b48885b28d42c08b2a884b542451990b51481106e0c190a116f50fd603d82230e7e0ebc1e7c21d078b2f3c8208cc0875f1b845c4422380f6088c1c687e916890db68208c0086cb2dd485a8b588337066c265435b98ba44ac6464337a0822ff2111c3f304461d4a19aca652a4606bc9018c9284d306bc87f920327f5088e111807b189609a416fca63035e480c5f5426998962d1c13482bb96d22d441b58a3c84d316fc1f9823b16a228f40c592030b0641842a8911d0ad22094413883117fe01cc40490430fea4fc46fc81ff07fa164c068830928924f4c5be425f954a43a466d422f8ba24284940927d02ee154a116d52321fe0f3c661422380f62d141c187e8843b410465f420b94c24f5c0f281bd835e40fa055c07b005619140558b410e7e1f420d6c73f11c103e61f9823b0e7e03e40c9951b2a462a820c9caa3249e321a07cc0f9034a16fc5a68a390b0641840c58831223a1fd41c583fd16660a8474540f9832603e48208a7483272d7c5a69247147102ae6988b7f179e02aa07ccfdb035e480c62d40ab8e7e34ca046d041197101ee0468749011a02ac01583f300f603e41178741071a0fac3d784d71d7d03e601580ab011a01ec0c980f90e8206b40de8a65170a0e0c15d8bec837b1d0462a41ad8e9a34fc80b8183044503e60468193005602ac3a6807b0aba03e20c9c08d01ab1d34322407b8bce1d040fa80d500f606e4117911f29da1a841ca819309ba3e820c9c74d0d4252041f985cd0e9a416c29f8193085a0e7484e8fd3065e09d412f8e2705fe2f420c9c5cd20b614fc1d08fa10ebe01ac47b81211d6202d47628ec91d52198c16087b90eba09146f4839d015901ee03d874d18a101ee3a6807a822353447b7407b822203540c985cd0bce01ec0e283e1066901ee03d811083270e0c03d40d5822203546239121216a2fea06ac74d1a6a27740888a9f216a2ffc1c18c8503160e2c06a8bc282231d3407cc74118a50236055802b011a04440c981ad01f2082c1c68fe50306133c2948bf081f306b42f383f30482082c29f85d31fca4b14116818300a214a410e927d25021f2ca2f8561003205dc1108579024206f4224870b0e120b4444a94390c7203e46e392ab060a2f5a10ecfe503060e0c19b85290aa21d1c541420b835a27741ee8483293906b60d68815035a277c105821d0e8e0db4552421d99aa320c5fd8a9d079a062c1c58bc127e601f43f8420b84161554621420b835a310c7f283830306130c26c8a76835b133c134419382220234055802b032606b42df820b05be0d6c1b2821d18210d960e483f5006a165a1adc3f50bce0d940e2835b170a0ebc3548a64875f2a14633952120dd0d6e2df86fb090e0d6c0f583cd006a21e448a91f520c22f1c18483af104d0d6e52a8c0906e217441e38335a4fa154a16fc20b078a106c0e489e3006a2752105c19304160cd421281c9070655a41ad8cb305be5272212c19304160cd41c18c010a2e24745f84335872a0cd2105c20b0706274a20dc41b13e642444da441b93aa424428b420b872a082a1fac3d1216a25741e885bf29ca0fdc26281830fe6333c817909710d2) (ReplayFast.packedGroup 6 0x130c23b81c905a6132c16a869d21523b1c715840b045d0b563a782d3112a5224750825506463ad416a82e31d62521c763432386462e72265c4090325102e3408d1c87e7130c0c5819308123a12117c0dd1a3d03f60c984c308ee15740c984c30316012423b81c90e9e0b4c07e87cb1ec2102471580d7141903f61698e8508163a4411780fd07e6388a117c2d31112454474684cb05c212dc71141938056012426184771a12341c37d818b032633c406e8791246d064e02484c308ee00ac6838d090df6563467f81c905a617440c98b6d047644ac654838b24fa52a46e3419388ee179c0158d070986342437d958d19fe01240e4818b0aa64274675858509d2064c654822f09ea0f84663455385a600ac4fe824101ae3a142a98e2a89973a3474c84cb05c60b9c16e8e911c463e74747455d8902135c62645538f963d82290c23120c5130e290839b0985152e8a890988a4311dc53044d380562a3a246c69d2561070601589fe833700ac06b80dd13f102360cd808c8093070402484838ea22fa2024c0492aee0702024c04909a6070424187512aa20e1c9dd448383821d4462741c18092134c241848d00562f8c0e085210e921362290c02b09ae306a0e0c02b0e9230840e485cd0bc255441e3928124fa07042a944838092134c01584830a9631c4654818b0a41152e015854b0aba060c0c5818d18ea3f94637455d805614843a48caa8a9707940158f7318b24c6caa844d38a960e1c2a584d30092313c3a5855983ca53e45fe45558802246a290c1e50a4221543c590f88a97134c2464529864203cca0f44d38e92134a290c3db0b11145e0158c1889a701243a884d3071a116a269c483005630840f2802b1ee62fca024c0490e96134c024407f80fe273404189f680ff01fc03e8bb4898b00ac602404989861d440248be8858b3e54162421d8306063485084808093130c3a88c4d098a130c3a88b430b220e1c6278049039255d46064049870e062c1ef874f0df6563424081c9080e10249288e85043a06849408dc7009217448e6834a8a07463408980ae89f714fc2b144f58056341c0c585cb03d60e2c8918bb889d310fc220805519f1064e2ee81b30dee064a272c02b183513660158c20832748440c9907889af15fc89244d38e921232266c02b183d131626284cd14c20e1424644cd871a1332267c02b17c513363a8845a898b11dc2628bfd189e2fa48878c0c898b130c23b8a61210a2d0a261c477091b00ac60e44778ea211da241c02b184511de015874d183d116e0158a568897005408b89710d791126701812b1cd910b6348946a884b198c02d841b8c8609f4a2786aa87fb0264a1d43f585a60b5416b8ea123ba38aa1f9c0d708ed0fc688b819720090f8e8e98306879f0c84079942c858b0b141e043cb84561cc21e2c04111950ebe02694be872f190c356436d89d249b2055c0eb01550d960a888c886b70a6497c4337806223aa19ac49311f90cce38a94f285bf04fc2f542bb8b8a22d212fc033091908b60349020844b120458442238d661abc35b80150c39042608486ba843b0d841cb420d851a4e82105c05d0efd081601d949683fb0a6437841bd86420f620dac0731c2d06be70c94fd026237520cfd00508dd064ea48878281f3132444040d5833e132a046c51d011a543a055c5251f79023623e902f084e14740cb94da80f711d426b4035837208ac83a83ca805700ac3a681fd071a00d4015807b03fa02342e685e1202e1d040c18383250249f40bb8553078e08140f2903f035e299a046c38d0e820e0c2e685e1202e4a0493e818302ee154c0c98b48806b0354015c0350e8e00d403d802b01f20234055838d168a3f942df873b030649348df9043104e17bc2af93eb0419064e1e384d9145d02ae1c68b4303ca1cec5528d3b07a606f2046c08d18862d0439d838d0156064a07cc07b006a00ac07c81b504162ffc2df89a11fc9082e10584cf1675082e39d8b48836b1cec7f28183066e06d2102c1e50f1906d65b094e5171103e63f48b808157548c52f408d8706023439d8c4501563f940c1855501f2548c53140f981f2154455640f9a49a29ea055cfe5030615545ff8551147902361c18c4316861554105403580f602ac01a808d0706087439f81b501f208141c68334840b1cfc1c6951b17de088c53340f980f600ac0558035011a0e0c0da821d01f20e342df838b090e08141118a37145a0c441fe87f3212e21a44a542238b7e1862102cb2d14620c444169060836b0e0c10e873f13860814111838d0369088ea8d924f071a26da07cc21d07060e3407c421d96861cfc6268bcf189d06d650a95231369023601a807b015600ac04681b507e61d4c10e838d05bd08765c089c3071a0aec2f283e316a228f4508822f16ed06d655a8c4d00f600d40468b43036a0e340f2825f27e21a8c5528c8927f254846fc880d0f1506d605589de835b08b44ee408d870600d6055807b0056023411281ad006a1cfc19981b506da546c601420593d2546c4f341ad806a087439f83c4806b08145a181ad0b7e072439f8223075e23645b188d516ca00d42438b5516b60d6c41288271012410c850909d11260fc40c1836508324b0410181ff0a0a2d742c9917f0256466a1adc869291a2d641ad8b5c875f16fc39f83af171a0f44a7283f7098a060c3f98b79205e)) (q (ReplayFast.packedGroup 6 0x151c0c746bf852a1afa070c12b01c11196156846484fb0a4c13e4563864a158a20ac41524e1240e0159414861b0b4c1864567805a159a2e4c2a10b91240631092f2874f0b941d343c582a60f12082c2a70209154e09f85528cbf0ad432f4569896e15a211cc5e3047123fe2a28afc91fb0a644c344738b7611ca476c8ed23551f7614c87dc8eaf0a5c3ab48fb8b96506247cc57b0b06289246bd0611f0a07ac2df89a30406441446b45038d220f3c29485250a0523ae55b802b16dd239e1c18bf2839b063415d81ff08320732472c865122621b2471cd0d00562ca2449d4c1280521868c78a1a8eab15ec674453d849e47fc7c941898e860622209c53f202910464498cfe83131cfc3e841858306428460b40d38e7e2a3a03cc5470dfe16f42ec9061286e209441388290822410c43390b7225a420438f8189030a18a4209849101a6122c5dd8bff12ea44dc40d80790a7a1d52209c557082614fc2c1896b176e32944b495530366074403c808319ce21843c98029016a4312470cc9523f633122efd061104e410c2ef8d0091bf340c4d383dc91b33e4c014810f048240c246bc5df07b914ee29d8ad68bbf07ac2ef48d5803a42aa29dc1eb20c2209c82194a318351046208853b103510c62e8843091a700ac5f9481b8dfe07ac40d48cb8056275a462cd0b00562c9a44bc8c5112d232667a911519491cb6396872f0df61c1437b8c9e8e8b1d443a287d0917300ac56a48b593e200ac4dd489f81e212fa44bc73d199632b239ec73d16ce2d5a449c18d24fe4342448c74d111f1d443e847198c1a183c38c488d80562b6a444c02b15c509461288126910304d409d8dd290ff04e470d487980562b9243bc3d3156521d60158ab890df00ac56c485b90b6388409c8e8290d71164856833690b704cc0958e548a9b16ec2a6456d8ada216a434c3790af1218e73582db1ccd217e01589cc902704fc409418f923229a40c78a1a90b73d4470684571e9115f6022827489d70b5c7264417837e15f220ac415082e13aa426c66d109a214a427cd911b460b846af484d8e1a07e2003c0071b4520e67118e4b0a92394a37ac6f51c06390c09c8f2a905b0e841a6473185de4cfa210c4211dbe380c14f8f2c8d531aa43988e028fa71f4c6f448218c92529a40ec6030c0a4ccc143481784763b1a40ac04500c6041477980ac901f12ac7a6480d801a550a378c2d3059905d637881748837197420d48019cf60b6473547fd82a649023fbcfe728810d6e310835b0cc2462a3f8c0c105de48023f4c3b129a91cc63988f2a8d7b1af475a47e585ea476a3f1c4510a691f5e0ac8ec68fab275c01589b88fa738ac0958e5c8fa3133457141c1838227023e6c061210d1eee0a98ec681ef0b4c07b47af8b4255b237cc05b0df11e9e6f48e2b02723b0a3ccc59f10b51e5e2cf91988f2b16848dc4791837208a23c7cbbb00562b123c6c23d06451e2e25190068f0f30740158ae08f0b1c5480e47838c72014c13a831f04ed1dfe23c8fb685bb3bc416e8f228efb01a440e456d8ada3d2c22c8e0a8adb114c22a8e0e862715b47a9429185220c4a3bbce7b1c3a0b9c733477385060a1400b934a85230a4414982991be91d9ea118b468ecb399c16e8e6a8ec3189c14f925f066d0a467768e0f05223c2a3afcf531dd60b9c726456d9e3a0b747754449816e04ac2b641758892390a005c17500151cc60998e6c8e57005c00780ae8e0f1e043f387628deb1c1c37a471ba9a62e7a38bc2d3227d0c36a36830d172d1c562f395268e17180c1c991da8e0f04f409b8e4c8e034b8c33986772a951aa63548e0d026a378235ec6bd1cb904160228d4e81cf041455940e581ca000c07346fd85b23d1237cc02d010d001e0038d5e843f031c10f46f59bb204ec70646f18de237640968de08de304c409b8e1c8ddf04dc72846eb8cba03e2370c2971bf908fe10d823e8db71ed473f46bf9f9e510235ec1311bd11aee1718f5688cb018c020815708c910862108df505423bb2210c29d0536383a01fc633007e10848d288e48d7318fc3218f0a8d6b077c76346b3a6f6404ca0981f51fd11ab622884388b93115c2e446a9827a04c473b461b8c86186c982468182b63b1a33ecfdd0b29197e020815503ad043602c81330219194622c81fc8c8b017c40e8509118518c617591f08c5f05540208f9c8c3304b496745eb85de40b22f0c6610eca5382070c02d016e52ec9ef80e08bbb077c12045db80621ddc19b45d780d223da13ec6270c82239441e883f1fb21e8c13e80011bed17260198625110e171692492f288cb075c05684650af1170e3208653104653822cbd441289e0e5a2cac131062d162ea5d92490ca5161605b85848b1300e409d848f23ae039a2c2c12f08a6123c31287fc8adb1884249935a8ad318d48cf4567816e04ac06f4563814a4994919456189be3e6a2afcfd91f95157631292f28aa701049d844f589ea4e2458283d115e513d657d8b0f07ae2bd21e4cad715aa0f2456944e995ae2b541e68ae6899726c45448081148d04164dc810515b9130e81485b488ef171c737440b8cee3fa21fcc6212a7d0fce33a8718865b0b4c7bd872529663b6a191c5ff1d8d0b5601580490e921d2c60e422f85c23a820c9cec707f23a8207ec2d30659012623b8be90326130c23b855d07e6064c3a780fd0092) (ReplayFast.packedGroup 6 0x1c601580d30026275a01ad117032e028c6f881b90456026483a80708027009408880d3002600d41ca807480e30f2c1f880710f360ddc03c4075837208ac04c907500561b941f88949126a1cfc887897c806b009406981110026028c88b852b1be208ac1d0838d072a25342388051224e1cfc1f54013804a08ac0888035072a004c00a81b90132179c1c68075224e1cfc1d080d307d506168878cee80eb006c309844f1f3d00d60d6818b03620094115811100260054069802b0eaa0e840c2803500ea329c887873f1a0901d6069802b0f3a01d48b98ca319da443c39d8cee80eb00ac6528cf3221e1cec67a4035845600ac0c1819100ea25bc01a4185804a08ac009801501a6121429283dd0322073439f894d045606141f585a10b6207c489391b529b1073600a822b0372179c03a81e11aee00d430994f48363062c06984ce835b0e34012419983d6034c0158199035a06445f141998b7e080c82a81ac83170e54012411f81a6047a038c029200a01c20c2c22b2ac9044626680d38736009203cc5e7263a293c9e040758372179c0f8915b04420d2408b860f11fd015600e92ba804b00ac012805500f2418403a8583039901d62f48075004a0904831805500f200ac0cc4079804a116a02ac2bb004b1d0c3a5802500aa2fb403c9061105242dc2c19211070e3002012c11101a60f7c03c9061105242dc2c1807500aa06140c5921109ae55ac2408025070e2fda0c2c74f00aa2faa088c74f00ea2782069c0d300f2418441490b70b0648441b5838717e1034e069807900aa04442c18c69192622f4449821d1901044602a8079070e0612069c07920c220a485b858300ea01544e8836b24220e1c4f540798e9e298a012c5d100f2009494040798a7e07d42e88895113a4a040df8239022101d60d8807900aa01d4069858320c220a485b873f03fd06c610690e1022e005483181470226053c08185e900f207d402a807504f246541f381c5289608042f3873f0e7621ec1a088d909a60b340d88f9e859b1a8c166847307ba135c46242cd805633ec26b8cf6841b01d4100807900561cfc069836b1991034e03a80790056034a100c055099e01e63a1807580f2080401582cd00ea160c83081cd905242dc0e64079838a080403c80550bce01d419890e120c6040c08b8147029a133c3a39061104e410c41288090056308460c84d71bf2306c2c9838b25922e5c209820d18290cc6100807500560664166c2010577015426740758056080452b40138a3201d42bb81bf002501d608b907500e908063a7807883ff00ac639921117fd07369088bf280f301e43e8419986d630120c2cbdf20d62f8206ad061104e410c1b58df919c101e602a8a630b06418441490b700f214845ff921117d501e6531838720c220a485b858300aa01e49088c9120d6319203cd061104e410c02a85bf17be437c5f8405580f201541f2838f1f8600ac0cc80d480ab015439f818481ab234c8fd8c1a80ab01e42f4838f00aa09041f280d520c220a485b802b0faa554c98540d5a0c6234a02ac055030a01e41c183e5071e07340159061105242dc47381b30726112c2c1890f184630845cb80d524ae154460b83c7030607442a6909f00e6305486b92790a561e4c19e82c3033d073646981b30056482c60d4185871e133206ac53f03ea179c37390a101aa0614871844d0e2903760a3824080f301541c7807907060f9406e84c483971e041f140dd805603747f2873b03060734015906b17e5037606e873b0056072c8fd8cac81bb00ac60d870520c2209c32c904303d616fc2ec802b0a72080415d875b01a210642448695182d01e61c7802b07ca01e41c18c0500aa0e3c06e41cb8056329c8358d0481bb00ac06e81cb195641ac39f8d0c839741844138867104a160c2df802b0dfe50dc449871f030642842ab8c170cf603442f485d90922122c2e58d811b6e09040b2852b27c50376015853a80f301e41c784c480f30e3c1f2838309b207ac830882710ce20943f0805505a60e3c2df86ff286e1c7c068867b00f20cc41d682b906ba0c1203cc02b0bbe160c449818321420d448ad839300f1015606e873f00a90636225888a830b14fc2e888950666125206ec0550e8e00ac1c78bcd07ca03740158c2120c220a485b88270056269c0c28383194a428484e83930306328c0e58083175903761f29061104e00ac1c78bcd11be00ac1c783e50706063406e81cd8aa232b206ec18d00560e3c5e69061104e410c02a81ff01ba305c1c99061104e219c32c90430b7e17a401581cd1cde30820e6c18d03fe00ac5e6867b05ca0734120956680ab0e4c1f29061105242dc166805503320e3c015848d0366434460d448d80560e3c16680551f862fca1f2c38f08b50b361c7845b00aa00ac5e6802b11ae301202ac02b071e30841c7832b121601542f4875307ca0f9c8308829216e00ac5e68827134e160c5ff88e1036615440e8818300e642842ab8bb71f72108202ac02b071e30841c7832b121600ac5e685e90ea60e0c16690a51182009c740902d14460d7402a848c859b00ac5e685832806209c4d38bff11c206160c2855080ab42944608e810ce6461c81682cd0aee003c02a8f9b0c0650d413992b091c300ac2ef88e0921700ac1c78a8e920b0074871426b8c0a09ac40dc68b26c1172e2e5881a831f))) (q (q (ReplayFast.packedGroup 6 0x16e61698dfe8b2f0b4ca2b459385a638da2c8c2d322a115fe16991da8aeb0b4c918456b85a652ca2acc2d32941155e16991e08aab207c107455185a6487a2a6d479041d1526a02820e8a8f0b4c9d3453d85a6214a07dc2d301f514ee169929a8a730b4c8c0452185a64712138c2d304e1145e169937a89f70b4c42c44f185a640b2272c2d31f71135e1698fb489ab0b4c41742cb85a60b2a269c2d31f310bee17d820e85ef0bdc107426384c6083a13bc2d304ed0bbe177820e85eb0bd410742f985f2083a07ac0f5041d0bc6178820e85d30ba410742eb85d6083a163c2c7041d03b6076820e84c30984107427385a609ca137c2d304dd0ca6169832886570b4c19542c985a60b22267c687041d0c86190820e863f0c7c10744cd8d22083a262c2d30d39130e169869e81ff0b4c07f42cf85a60b3a183c307041d0c06180820e892b1a4c107426584ca083a246c68b041d0bf617e820e89170b4c34c431d863a083a074c0e9041d03be077820e85870b0c10744899242083a243cb1f00563402079c0f3041d11ce39b8e7288b7116c4478b450026312a22dc88907362c2a225d4f704690cb619680c105fd108e4b3938310720b5c74785491e35104e7ec86da88174e0c41c82e51d323d342a48f5c88133d4c77582e31e5506461ea92ae803b00740c84401803a526a08cc01d023101d600e807487fb007429e43fb803a1e121fac01d0e290fc600e84fa87d7007424a43e7803a1352078c01d01e10f9600e907a87c700749cc43df803a45ba1eec01d218d071e00e81c687b700747fa43cb803a1c221dfc01d1f290eb600e8f92875300747cb43a5803a18721ccceed0d763cb21c2c2d91df10df600e889e86df4bf436c436b9f6208e2014c01d0aea15c40338ff51f5200a21b3c13b1b1d095e12b84c286af0bd47dc43498d1e083a1a0c58325650cce199802b11610cce00a890e86631b5411c4305849e092c9de922d041d0bfe17f8edb041d0c0e2cf925c85e7007412791fe85ab133c56842cd8afe16e42f788310fea209483487d90a7206cc37b83d120ce0dbc89a83fb0e5e20643818596858b1824181820e85770bcc8a942838bfe3b1c75883f51d6908e618292ab041d087623d8fd10975083e2c88ac900262cdc564802b179a0e1c5e48ac903ca00ac5e6874b17a61d0c7b98bd4841b1bec80c420388c615e2100c06f10d107fe0098ad083d721d45cb41cf80261e1a0dac1b51c19073606391e11f3216d20d8d2b1204a3b6a0d6caf100263232024c0491605066620582d0832f025c9d541919f2a3fd401483bf068a0b120c6c47909e1062e3028265103500563a58014830b004c16a40158ea20052024cb2915ee2bbc3ef8a28802b1d3c6258049002a2b8a0bec5b10b4212f417d84ba80931d2c024411f82fa0d2a088c361213d036625486b080931d4402440d5809609d2069c2850506183c00c834a811b42c43cf404981a602343a1838f0091034e570808d811a004c572839900262ae484283df00260e3c1c38a1b287a2b4c2c19403105242dc00981b32aa607440e7801d1372020c0c1818f0462449c56c8793090102363a1808d15c201241be80d8811b0e6c203840908021d0c1cc8111071e0e1c069808d145e418441490b71672555459d408d823e02341ed8a53249e2f7a046c08d01a904461cd8407081210043a18399070e2acc0888ae7023e0f6c569411f9d6e36246c58ecd052e4f047554111958e285c5589483157903665a18559189d0356649924f155d034e33285548047008c00b800f003e01d204cc6cb25ba3edc97e408d83ca299c0388bee80eb50f49d240258976486c25e40158e8600946088025002a1d3c0098b3d1706338a00ac38d0e9e009400a81e5071e01d2012c0252226023462a4025804a02363a7808d070e444c04c8aad072a0ea46484099811a444c1c7836b192102363a78013071e02640468bff221e2e2a046c38f01320dac1c2808c8133004c5a8408d802628f203cc2e51e5501d654180d518c901c63ed9060807b00641b34035ab021ce2012c013168d005659e8013802a034c01581110e7e25f43a38012802b00943a38014804b1c9c069802b121e004a00ac72701a600ac4bb801301a61d1c3e8401381a600ac61180130316047c0388015004a00d406981f5005600749608487182d00d606984e4804b034c01a401580e2004c0c5811f01a600940158035071a308401585bf01a6306c00a8129004a17a437d807509fe17c45f1890d12222fcc41288270dee2024834904310ce46b4394871f0e3a0f1c35386a50cf618a437181070c02040c3fc8079182a023460b80d92ad600f42114079a5920e942c988fa80eb034c28b40358a8e01d2009c0d30056308c01580d3031a062c08f8025002601e40c280350456275a01ac079004a034c01584e513ae0e740fa94d7037241d49b89033006a02641fe88c3005207740a4915b07621dea0c2c02b031a22d4662838d0ad501e6069802b184215ec069802b23fa2f8a03ac02b18362f8c1078c2080e300ac0698c05002706b40c5807500e2004c08881eb01a6557403c873f00564274652910f19e901e6015909d18d9004e06981110026062c03a81ad11961cfc2df807906ae209441390692086423c0c1802b03d6557485088c880f300ac651818518d501d60c580130331) (ReplayFast.packedGroup 6 0x8763a38714841f3f4431a84c2841b00ac51542038a56505a0e8c43f22c1070e4968e1f025639120dfccc700562bfa0d6c6370e1103c62268f9e819f16441c984e4809f1c54008c24b0bce149400880cf064213340f780f3041a05ac078804f012202941ef87070ec6083c3888f9e81e3004429280cf064203cc0b58529045607bc106824b0bce03c43958763015e0f7c0d5c0651f3d03c606784cd01e60c840f78fd7058a1d1c008852502d601cc294822b046600542138463037a03c416180ab0b3616dc39f86a30bce1c041c1913b035606fc0158013035a331c2088a8c837f13d457088f90bde20944149069216e1cb40e88a2a81e3004429280cf064203cc0b58093041a092c39740eb95ea2c3c50f8aeb0fbe2bea067c7470a4a033c19284e501d603c4917889b0f5d03c6067832509ca1b4ca1040eb819e0c9427285250496070c0df86d306f9033e0088525049603ac118841702da05bc07880ce81d708740e78202809f14941258017003e03ac055837d02d61744027421d846617e2067c5250022083412580cf0442139422787ae84072b94292824b0022080c39f85e7044a192413381f521c2545c10e823322b223d43bf806f0d8a18541f3846f0599099e292801104060894125873f041a14ec27482bf082a3c647938fa50df90896292824b0022080c106873f044a13a429d8ad715ce0d141ef82730466099c570434581d607cca3d427382da033c110889b09ca1eba133c5bd122a2394737867f070a0b6473587571e3d0896125852500220874119951721c21cfc56b8ae114362b9c23f8ad2843b105c0b6816f26e203c603080f084070044292820d04061b641c98546819f14940b680eb019d0836025804502d5080e22786d8819f105c4d6404f814a1d8a008c10f009e13340e98011040608c42d0859f04360f040a684b90b9e1cfc0674203809e004425c852504060c9415981708407004402784b9099a18dc29286a50da605c2027c0110ba2013c1018141029a508416287630a7251aa101c04f002217442928203096a13943b18325282d080e292804f097e050c36c8539064506b601580131a0d013e00885d10baa173c08781130496005419081ef01e6014c31c8763046a013c130946b0a9208ac0d2915b04060e2c0c2821d15ca06140d68b1d144a2c8c42b8370835b06140d68a2b143a083451341ad830a089459281ad287e494a112c6fb07da4174574421d97c62c3c5868a1f07da0892101c24b04461abc1a294b70589013e0878113049607bc02982350e523f5a008c5e7009e108c0088545037e113c10e832104d207bc07985af08f63f5c16294b712f6065410d850304060f3a10ec04f0846004422781f10a8a045c292824b0bce139413984bf043a180c0a081430db2099c28a444f8c6e09cc2664423821e044c292824b046a03c402984bf0da61494125811301e2043c11a8053008a07bc25f81d30e2e16c40b8823304621cfc21142678e6e1b12027c04f064a045c08785250db21cfc133844f0d8a180c32384a10b5212942c8857f097d1296125826307e9128629282690b2212ea227c10f022619c4337874a84cf045c08781130496179c13082670a7208d4162854503e23e3434986c4859b2b5c5698ae714361e1c56f82cd15b1108e0a0821b097a16bc1e080cf839e13a47938e4905ae3c62027c2b30226092c067810f089e133434286f1022e1494192868d0bce108c3a585a90b6212942508171213208cc02744238496033c087844f099a1a1437881170a4a0c9434685e70b3616842e784b90ba212cc0b8804f84560864118821b07821d4411a804f04ce473c7fc895508461cfc0c2804909d22894112837116391d46266863700221ca413b474b8bce557c38bc24b046a03c43a8444f8a4a179c919879b2ade12cc250856f2489033e2928325099a18dc125875504ee033c0529233096e05ac087872e819f133431b85250eaa09dc1c885af064a092c2f380cf0aee0f7c075810f02d63e24450844f0d8e1932227c4cd0c6e16cc2d7859f0d0a092c1ee8716819f133431b85af0d1a033c22786c71279033e29287550b6616bc2d5859f0bce183c3a580eb021e033c11482110e6a0fca3aac5af0b3e012c3a8c05309791d2e12582770e5f08d4394c36106ba456a227c44f2b011c9e312845711f91c76a1c84c28e2b00543e842d385a625ca1b5c2d306d51c2e16989788e130b4c7fb43d985a64a720e6c2d30399083e1ec820e8a970b4c2a541b185a606c2381d493041d007600e820e8317062c107417d82fa083a373d235041d1006200820e84d309a410740d981b2083a011c023041d01d603a820e8397072c10746e585a64672135c26b041d140e281820e8dc70b4ca1a46db85a6208235dc2d310391ace169895e8d630b4c40646a785a62132352c2d3265d1a7e169933c8d3b0b4c3b9469985a61aca24fc2d3093d158e16985628d2b0b4c7b0469385a61c2a294c529041d0f3e1e7820e885b10b410741d385a6074a348c2d320911a3e16989308d170b4c4b646878f9e083a332c2d31319196616988a88c3b0b4c90041f985a607e216fc2d305bd184e16989368c130b4c438458785a6161a2ffc2d310f91636169858c8b830b4c2e041bd837a083a1f1c3e3041d177e169957e8bb30b4c9c341ef83de083a2e5c2d32045)) (q (ReplayFast.packedGroup 6 0x508401984550d3e12947ab86030c3e23f478683810509174e008874d064a3cbc252839104bd152e008874d0a960284252454b808a14943dd852883df09847ab80110a960c8479780f3058a07bc292874d02521b642e98e7b259e4bfc78645d380be031c09384a5073e1c1a2a5c32101e639442928f53025238449038f570db2116496c883b1e1914ee1508f5684bf07242928f53090a04a412f80f30d0e394414680a11c223d5c22c808b0ed61dbc3ba87c701ca00ac18d425f8392149424281290b221a3c1388f4d2842384414688bf04bd129600a881689070e8429d43b791a23d5a1cdcac100562ed21a7d2a90de10b3e11e822e8507174c4ab93150a964d2213bc8011cd909be367832e84bf012c13782af0b223d2c9128f57009609bc1468f2d05063d4416782770282054c73c856d1c1e00cc12f92cd110d0b3e9128f571e5a0b643f88f1e850748947ab8f2d05b23c7c3f8815b1d8909de02582770c0a120c141425784ae0b3c1a7838f85fe0cb627886d8859f0cb43a6874f04821d3c194838b059e0d3c0ff8dc72a823b2c750863106b218549dc8e84869f1d34183832d002a1292196c39b073a0ca212bc4f304ae18a418342578dae095a167c38f07260ca212bc2ff01820db49a286951d66184c24f8363095e0cb439f83f30b6a0edc167838304ad0b3e1a78615059d0cae203832a8e7b076c120410b9fc6516205dc0bb02151cbe415893e8e5b0f7c9b841a7808202f40d3457d82aa0ca2245c2b30af9013e11d804f0481108e018886a81f712ac02680fa8203007c2ab810109a607dc2da43d78cda122a0dfc89709ea00ac00984231a120f5c0df47098e123bd2395c33d04691c9e15986a48e37393c4c18f2c8323069484e81908ad71c8c35344d79d8e3ad41728e2a85a71c4c2b5425789ae095c169471786b23bba20ac4150db11c4616886c324711c26788828f1e691c0e31086508dfb19842a440afa13a10cc057418f831e2b7a347c0a10d1d1bee15a83288dd330740098ad68d3318ac24986831f76039233fc7cb0de1098e07782628603031c05e8300847f053c11f40cb81963eaa338cec11d9237a47628eb50b923972335c1c706f50d566fa8e0706aa38521dac031076a4b4a0cdc24b049e0bfa06dc19b01b5199e386856a8c531b5c369875e81b726f406d8b068ae31fc43c6450785323a7216ec2dd1eb512961208192891312945dc4487880e15d2224cf570ff63d32216c0c101fd100e7018e431e5e3cb473684491e510d862d881c18ce6199c17f41a780be08d20c6c2a3065d001e00382af0859001e33581a7031a070427282b311d2001a0e0c18d0cd6014c00a853f2356121412585a90a8a166c13081c1089e1c0c6d182ef1b3a36fc3308dc50c521a0c42387b5115a35a428384030912354a0e0c66b031a098400a853f23560704079871b1b4507060c681a7000d06363358015031a14fc8d585a90b3616447eb82b30cfe23a43818da3090e2fac3748d631ab604dc0e041a78cd6014c29f854506c2069a244cd99052a07aa216c66b09ca005429f91ab0b5215bc2cd88ed06ae19c21f2c6210c8215420c6c66b002a14fc8d5856f031a16442728391056619fc2378d830a3609020c6c66b0c72005429f91ab049616b42d585a90ade15c42cd84890df6119c1598fd706ba1bf434c874d0e0609a421685070fe217741f2818d04420f0c47183ef0ece21e41c1873d1ad51a66335853f235616ac24486988dfb14fc8d585a90ade166c47682f509811bee335853f235616a42cd88e90e061a6600a88c48d27101c07e467f8ade147c91e4671aab21c0c197410b915a04c402c810b0f7919ae3358671014602544778d828ce300542b7866b08d2360c0b091968cd715bc23645f99b3a357c16b8da289031204545802b144913ae78e84eb1e550d8e1b1835303fd10367b5840d07bd17be3b28e7a8ab3218c70e44c38aae0844080433186620bf2164c66d0c6e130a080c5570ab2040416445e1825203da2edc4b11d65120e06086f0870f226433582fe85ab04a475941ff85aa120c1c381ff16710e1e3a18bef073629441c3948317bd037687080dd20c5039e09480e68b870afc56b418b863e062a2dbd4c305f916c676782fe8b5f00cc3934203864a080a250c0a3285d0fce36e83f288070934250430188060c0217ed22d05f90bee02582fb096e03fa1f8c24d07e1162606386988aa30b642f04549852e170a140c28110290c1e95883068a8f167c4c8452989ca113c25f44cb8096011437a447ba45a1b4c11c43d983de1d8c2aa42719fae0f6413884be80ff01fc26543f387720fca1b6cd911b7e0b8c6d142cd91e63ae473181311bd900f67be803d06d9070e0e18e0d08f60b346ef42bf805621dc573426384c60c1a0e1c1c3057d140e7088e0305c637d2117ceb5045e38aa25ec6370db112e606385510a2d12960098abe894302f40348234893b016c3d5944088ff0f6c1e1447b88f624b4706447b925a2202211cca900262bd220ac53902d910462ec816a87db308c5f98b3f225630821f3c2971da50f3e22880ae877b114c01c8625091e0ef21c2c8d50e710df62098fc886e300ac2ed434588a618942c442cd826a04bc6eb41c38266070a15fce1f027a21fa069c37301a509ce3bf828a84cf12b424e423183b608ea112c02b15f1) (ReplayFast.packedGroup 6 0x18fc77786271ca200dc70884570b1500de183802f006e0aac46d40b1805e3e8a01bceef1eae394401b8307005e3c3497687ad0f46121c8ae406f9eae0c1c017806f1c22119c15a808781623b1a037ceef060e00bc14f806f0ed21dac7ec87a325da0cdc78682a900ff101c194406f805e394409588851dde0a7c02c8627006e02dc1838087117611440e4806f1d323b1c20281731e1a0aa4194807e82e700dc05b824325da09743d681870eb101be777829f1ca222ec0e4812b00b200dc01788850c4e02dc121805102e63c34976825d0f5a0d44037875882e73bbc14f8e5102560c1c01782a9139501fe1b8807e8297093c73d8e510d463d4c09784c9029638447ab83bd02e63d3201ec03d139d05ce023802f1b7e370415a81d7007a273c149892b1e19052e73d8f531ca23d5c313863f053e11642c5414388aa123ca6294ba80bb0174308413f80ba185a070c35d01a501be0b981a0805f00543e880e1027e38440a58f4d04be3d4c22a82631e5e0c9c238802f028639442478ce700562c42017c02f03de01bc97e8f5b050e052c09f825f08e238447a68f5308aa39ec1a381fa84c7097c037802f03de0c241b7425f82963d3409f8e111eae1b5c3658f2f1eb6172473d814f1d8d01be0a58f4d027e384401780691cf601bc7ab86d70d960c6c797406f827e01bc797814b03de00547088f4d1ea611547ab847105420e6a037c13f1c22052c7a68f5308aa00bc0348e7b00de1b342388f5b10e607ee2648c24829704fc708802f03de0384094814b1eae07ec1908357028605747778e7b1ea600c414f862700b2116404387711046194c31e8665050d07ee01781ef04be07ec1b7425f827e38447ab8f2f0542052c01780e10252015c034806f00da39ec131852b0f023bbc17f803104be467c30280170de1098e7088f571e5e0a846e08f5304c63bbc17f832d0845098e7cf91aa83f71a040a5c1fb02963d5a0fdc0e10a561e0436b8306829700bc0f7814b1cf64b6436c832109ca17fc11c414b827e38447a984591ca200b401781ef0252040c02c816b064213947778239053e189c36d80870b8a3d6a09fc02f03de03840948063027e057c0aa832102924c040b182872622409c7288e7b1eb63d5c7a98603099216e411c84d50596418c1de8f4d08721ffc051838e827f04fc0b08ec6827f1b64017806303de4bf2017cf0d005e38443dd8f0d005e384409f8f4d02963d5c79782970c8207bc094830709ca2114131414b9e1a00bc708813f1e9a3d5c0f78155064205240b184e51cf63d4c77782390526155c3668f5b09da2e6209fcf0d005e38441388f57005e38440f780e11e5e0a5c0fd8e7b027e051c0a58e51058a10547a98345091e00540158bb683f718943ab4033a5a20c5c002940b0f8900be0f780e1005e07ec22880331e9a1e047ab84591ea61b5c3408306806704a42d78f56805f00cc018802f1e9a3bbc74c8639279d07ee0948f57094a23f20f7cf57064a07bc18387bb03f50c661568f0c83f707ec73d832503de0c1c17f80c11e5e03847088319065a13c42958f5b0b923d348cf86050de10c660fd8e7b03de3bbc01883251e5e0a3412fc67d22b907ee19281ef04be0c1a0f7c0e1025207bc70882a509f63c320f7c1fb064a07bc1628e511e5e038409480a5054e1e047868f571e9a0c644c78e7b0a72052c36c431980563b1c0a381611cf616147a941fb864a07bc7288f2f03f638441538f0d1eae1864131ce7b028e3b1a0fdc1ef1ca20994192826301c204a41528f571e1a122441d41ef864a3cbc09481ef0f76384414682a51eae3c34320805b1f9907be0f787bb1c2107be0fd81ef1e9907ee2a5832501c204a43c084511eae3cbc14683192a921f120f7c0331eae115c2a583251e5e0a3409481fb03de39ea2a5cf5701c204a401584fb1e1a3b1c0ad8f5308b2152c9198ad88a971e042c8879b07063e3a27dcf57051a19042d782451e9a1ecc3c0882308a2194c252c6231eb91226228845708723d321dbc7fd1d8d0e3e35084a4863717247ad41fb86321db444341ef864a3cbc14680e1025207bc18d87c50f4a07ec777830725223844101c3371ead07ee0f783251e5e04a4146831b0f8a21040fd801501c237ec1018147029e38441db8f5284070c947978129051a0c6c3e2884104c6038410181cb1e9a0e3c365814b1eae3d6c70884570ab90e3e7288f53091e339c2298f5683f70c9412f82c483df0c9407081ef058a0bfc025869083df0c94797828d01c204a429c8f5b03de3c343fb8e110d66051c0a5841483df07bc29c84fb0a2e07ec831874d094907ee192814f0db107be29c8f5b018e0c94797828d0252028470887f71e1a13ec28b80690b3a049c28c86d881c314940f7855501c207ec1c7425f82823b1a0fdc7d701c3038412f8e1103de3bbc2928f530e9a04a418386cd1eb63d5c31f8459053e189c2528653039207ea070c1ef1dde097c70880310aaa14947a9874d090a04a400a854b1ca20c1c11c83251eae116414f862711fa1224786802b0bfe038473d454b83de1554292838f04be38440f78eef0a4a3d4c3a686cd064a050c7ad91ed1cf63d5c264829f177e004c561425f84be09c60af8ec684bf07bc3dd830683df1d340088271064207bc797825f094909c600885251ea61d34094854b1c22174c13884e51e9a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c2d78f4d00a6172a016c0051c22000401b8f53006204e40998e511cf6012c2e54005800200c401780b8800300dc7a98031005e011c728803d000204e40708e10800300f4018802f1b7e37040168e1100023c34153803a800300c40168e11001600bc00082b1139500060168e11008e394400a800b006200bc79783170f8a1f0c3ae877525d2000400282b310be037a016c0471ca200dc7a9800b006200b402e8f0d00ee3cbc24e803308a2115424287811e9901de01882e900ee3c8202ec00b006200bc02e8f2f0546272a02ec0370d4600bc18480578db2278201ec0471ca200dc7a9800b00621a8c0178e7b016e1324097805d1e1a00f4708805929c63c841748f2f0b2a25fc086403d84960114153803c808f00c417a8f2f05de3c8433180371ea6002c35180471c223d5c36c863f00ae0a9c786841329c21f0441e87eb062e3dc427e865680af00543c7404780620bd47978057006f00c406d8037054a3c3201bc0471c2202c47978037026e39440988e7b0062012c0178521008e38440588f2f006e04c473d8ec701ca005444880e281cb02c479780471c2251043d687b7006200dc09b8e5105de3c8415e800b1e8a03941e6842481cb02c479780470d7e384206dc015001607aa023c0150162002c01780471e420b1406d80bd020a3c343218f57075e3d3431280e506f90416018824b0162011c16280db034e00bc6df8dc1054e052c08240db8162011c1628dbf1b82097c73d8f2f1e42198c0058031005e190c42882b301b5011e0588f2f001600c407282ef1ca2061c78686430566075c73d92eb025a02dc3d68775008d075e01780e180be03820c3c03105de394402280b11e5e002c0178dbf1b820a9c0318105272e11442338f571e9a189497988230f920e8c73d82f3029706dc49540e580620acc0588f2f001600bc06dc30d139502e6158807e816300c415780b0808f002c018802f139a00ac0234077801600c417a83b301723942023c0df01ca00e424292d51e99002e0188047051a01dc0d88e51001639ec06d812f1ea60a3405840db808e00bc20387d480ef00c4023828d001639ec03b80151c22061c7284077805e07ba023cf2f008e14ec7084047851a00bc01880770096075c7978dbf1b82011a03bc031001639ec7978e51025a01dc70880db005e3d5c9678f0d00c603864778ec681b73944797828d005e1a942c684e50616102c4ee8431002a036a005c14b1c22002c03bc53b1e5d002e0a58e110062080c728802d051a00bc7ab82991e1a3efc7f0822d01c23c843018f3b07764e4c123866301724f3c4ea82c112123a6403b800b0f71080e146802f0a763cbc0f7c07f05e906c6203857d05e9052e018828d005e011435a93b0808f24ac78682971ead00ee7f08281263900c6777804700620a3401d8e1102960c1c058c4070161052e6df8dc11eae0a4c12f403b853e3d5a018c1b11e1a00ec1838031005e07bc45193cd1c221ac40a541ef9d8e00c410a803b03623c34763803106020c1c17f80471b7e37040f7814b09a62c042ef41ef802a38440f78812836300c401d830705fe011c01785d7002a06c470881efa52214343e841b1807600c401782ff008e175c26d830709c61a8c4528f4d002a22443c3801315c655347ab845715b1052e01d8f2f1dde510480782028077011c0d8814b007506c631f8f5680773d5c01d8e110ec23bba0a5c407029504762558087809a1b9201dceef006253c474c803b005e101c37d808708a23d5c313863f0239021e15a802f010d011e0188eef005e3d4c0f78e1100be08dc0d8840729e20ad437d8e991eae00ec313863f22ba1ea4411865308a2114c05680471e9906c601881ef1c220c1c1218319006207bc70883071dde3d5c020802f0d6a464c22881b104f9090e35a8552846f0a347778dbf1b823d5c1498f0d1fc24c74325886883df3bbc0f78f531eae189c11b41fb802a1f520f7c0571e5e3bbc7a9802f1eae189c20383290ca20aa47864085809a148202bcf53027a00de00a817280633bbc73d803703de3cbc02b8e11053600c47a984c9010a16543e287c10f4a20cc2fd92d2810b3cbc7a98e7b099204c4351802f010a51cc75940858db22822018ce7b03de3cbc02b8e1102623bbc14d803100b207ec0e480850ed61e8c10181ef1e5e39ec02b8e11006e00bc17f80fb1e9a17247ab41fb805e005476388910481015e0f78f2f006e3bbc121825d00ae018c786828f25d21eb43d181fb04b63d3476384ab08ce0f147ab8f5d1d321c5c12c41fb808207ea12ec243006e01040f782ff018239ec797819b1dde00bc11a8f57053a18fc1d78f4d0c26096c6df8dc10f423f64975825e848739ec0f78f2f1ea61a8c01b82ff048651cc01789da848703041db41fb805e06c20f7c0371cf63bbc6df8dc103de38440fd82eb1e42407c3dc875d04863d4c12e825f88ca3c3212ed2ed05263d5a121c1fb1cf600dc1758f21203e1efc3f593191ead07ee0f78e11005e005437d41ef806e39ec777802f080e07bc1948eb3051a12140fd85971eae3d34313863f08ae195476a41fb9cf61a8c0178f5328e604cc26489fb005626fa0f7c2eb1e42407c3dc87a50405052e0178574806f39ec7778307047200dc0a54187825605ce01787d480df101c1974037860e00bc01b828d11b500de0378f4d1eae) (ReplayFast.packedGroup 6 0x22341314357874216c201bc6d90a720b1200ac015006d08fe00a823e869f00549a041bf802a06fa027c015009d0a0e00a8282868f00542b84337802a136206ec01501b908c600a8230865f00542e1432d802a23aa194c015106d0c9e00a83c8863700542744319802a231a071c01501c50c3600a88b2861700549964301802a356216ec01525dd08f600a823c859f0054486423b802a08ea165c01519590b0600a89468537005467a4293802a33f2147c01519f10a0600a8a9084fb00545854271802a1d4a137c01507dd098e00a8c1684bf005460e425b802a307a12cc01514ad095600a8b3e849b005461141d9849a092c0e6c849056e061a080c5d905f903866f7829f0a0d02ae05585a10b5a169c2d980af01c212dc34280cf03f20bf2070c0af0e9a03841838591002a0c1c1ca804f09ad03de27882fe81c302bc07082ff09560cb2070c01509ca164425580af0e9a1b642f583230722013a057c0ab01c2013405f80f7015e139207bc0ab01c202fc02680f70156038405f804d02aa0c940c385a70b5a09c414840e1802a1b4c05587950a4a15d2057c32501ed02ae057825f015e073434680ab0da611ec1c981ff0e7e0e7442793310966040407083f324f60d4a0e6c1cd0b220e4c05741cd815e02ac12c8306815f005405584e5015e14942548329060d02be00a80ab09ca02bc07083290da611ec2ab84c1030e17440ec81cd0d76041c14841d9830e463426a8290839b00540c386d309ca09fc314847b0d9a0ca40948485087611440e681ff04aa000477886210c7e193c421881122d21ddc0a485ff0521073600a818708f61b4c1948383020e1a74148410782be064a070d331060e213c7f140af81561e6436980ab0f3216942d5859f09ca1d3417e80af039a14f41dc8363002a0b3c39e9501020d02be27280ab05fa1e642d285ab0b3e074c0e6853d002e05ac0b683b906c6076405792a8815712d425b80e104b602ac13784e504c60564269954084e309349e081c7202909be12d8325096a12dc05580e104be098e26982fe84b7033c12d425f8726164212ec0151831096e25b825681c312dc070800704ae038412d80078a7e001c3b1425b896e0db40ac8d8281c3005425b84a3096a16d498a8591268a038400a93150b224d140268d931f3a4d3212cc32504ad090e00a916a8147028c0e742418ada08de23881ce845b00541f640a7814e073a107c4792382073a103c6d10ad907ae1d08135005607ac57242038102061a0f7c015117230120f5c01500562b5456988610f0d079e39b8f2683af41948b241cf90de005460a41a7864a061a0c6c0150481061e00a81ea82e73cac70184551e51052e249813f88ae393a09dce0b0926376209ac0150dd104be0208045060d04360178efb053a3b42083c59f05fa0c1c33687470e7e0fcc1b1810721320d3a083c0150e8e0bf439f83f3060e0d8c2d9859f0cda213c998820f00a219fc1c9853d0202134c26184b9020e068c00b80af240d041636e836281d7005499d4049802a03ac02484f507ee1fb43f787f320d2219c84b8105162a11dc5924105a81a55e451540fd9d423a141ac8eca81f300545f9407785ca3cb4183852b0f023ca403b80fd005603e458840fd802a01dc1728f2d060e14ac3c08f2919ce03e622b8e0302c2135a03bc307090a124403b927500b9039600a8c2081c305646c240df8bde0c4c26482dc81b700543c340b9802a08f475d40b7802a2b5a058c0b1052a0a8478940b19e6e0a6477f4079802a0fa203bc49305ca3ca202ec00100f23932023ce4f05ca3cb201dc2fd09620bfa01bc1cf079100c6018803705421b8201bc6ed1c1d00c677d83ff1c0500be9538f2d051e3bb2002ce131c1a376432e862c800300540b980051e5e000473d81311c223b1c4488036800300047ad804711221b2c002802f09be490c299848508a2017477782ff060e00c4483853909560a4401d405d808e001479780011eb6017448385391c220bbc377405d808e00bc0008f5b11221b2c9218005058a12ac4668f0d09be121422488131c21015e02580f50a720bfa023c891000a3cbc7a9813d1c223b1c01bc015005e1772002c4070009002e3679480800b001401b8e10800b00047ad800b1cf60014728802f1b7e370409c8f530d9e137c1979507005a031c0f388f7001a0fea01dc58f1e9900b6157823880170014728812f02563d4c70880011eb61b3c0164005806e3844017803b1dde002c7868f57000a00f619b92db0f4100ee157832905e900de0008f5b0d9a00b601782b5065d002e0008f5b005e4c047088407001600b4367818d006239ec0958e511d8e00047ad93011c221b3c017818d006239ec02c8eef1eae189c137828d112209040e483b508a2115c40785f2806319244668561047100b6005840700023d6c9808e110c9200bc6df8dc11ea604e40998e511cf63b1c3be84e31fc2081c10481c5063e00b428893fe805b00bc22d82408017101c002c0011eb600bc36680fc800300bc0188001000a00b400582a300fd00b602e80059e1a001400580370d4600bc02b400b9e5e000401b8f53006200bc09d8135099639442908e7a800b00b40028e11006e3d4c0058f5708b200ec73d80f9027e17f400188fc807700dc7a980051c223d5c22c802d007620ec728403b800200c401680051c22)) (q (ReplayFast.packedGroup 6 0x2e610a80b8824f07ec09b8e2b042a17dc05c41238da21bd2086c1cf0f02021c22b81371c95035e0fd86f50da23ab2067c6f51c063764062830f01ae0004368827c80b70c3c02d825a8113000428182d927ea380202dc12904823acc2ed851d0002073c17182d900b60fa201cc51d039d00360e6800982ba121a001c00d0022000c36b852b0a4a00c415b878102b600e2001c00d0dae07343a68011001a000c00484ab0a3a00e60e780339bd23b1422b8ec08013003436b800300221b4400086cb27ea00cc22880391d52033c76240038022003436b8003095614740e78009010f380c0868f2c801300340088003095614740e7800900b7016c3f88e0080b71fc478f84571e350026008800d095614740e783b70d960ee435c84850da2000436b82b90aa2069c067862b1e95000e008800d0da2000436586d727ea00cc228803900063bec7878f0b1df2197435c89010c42091c16c883d10461ed441987c9264a0af4355831500121c141e686010de6417a001c0031e5a07f4798400383f604c402d86610005016e0678f1e8007016c16c80871eb239e4a20841b0766104c35f87ad00061da43db8089057a07241e6823f1e85021e16c82188073380c6fe8e0f1c02188416c86fc8067073c3c0852f076e0ee4263865d0d72186c7018e01072e1fac16c94e08023003436880010d961b5c1838011006607ec0338039010e3cb4067c62100b654fa043c05b026e0fe4727403983f605d47018e0f1c261884320865d1bd2021c02980390396114428992f3206a20f44118e091fb220cc3e4827b0d560f4418a40398cba188424280390d05021e7098621010e00e642588411fd500ce09485250a561e040e783b70772033c7018dd91c1604ec01c8032819f016c0678f2d0b5e3ca2067c55f25d1022e72585af1c9d004600686d10dae0c1c00086cb008e022c0e780c508ae004429280770f02392a062ce0305ca3762008c1fb0dae1b44000804708ae031409b84d71c9617dc00840c59e521d34008408b8002011c31084510a56149c0fd801100ce1904329883d107e3f6441a8245010f380c7058dd9074e384a033cdfd1df604dc71d4011860e13942c88391031a135a006c241001a1d3409181410022012406782fc809305ac2ec803680230904006874d02460504008816b02e20c140c382b70c72014c3c09213201a065c02486d9058a031c97188f100390126120800d0e9a048c0a08011030e0adc3c08197201a484c228826100a618e40b58171060a04a433d86c706924efc1f1808700ce0124087823b0392022c3b780c4809340340cf81270436007488b821b22b61b741a18739030a0122033c1db00aa06840bd87cb04620ca41d490a7030a19ac0244011830e02ac0de84cd058a05ac0638555002205c403383d9047612841cf943280cf02ac2aa801100a618e426692890ba21f9c7ea8269024e168c033836e828309040a080ab01e5050601882b702820e4c9124141848200c415b87810726158c0748031056e37ec0a0816f0db209043c0846f0aee065c80692130c724a3c0268129033e03fc130817f0d8a1cdc1d6801d04760e2418c81e71e0a3d0c967847282ff0adc120878108de15dc0cb928f0cde1abc06d82630b7605fc23f81a90712076c0df85651e0a3d0c7048f410fba3a520d4c0db047607c412b822882ff036c337861502fe0e740d4823b0782095e09a8185078e0d0450d41418db2000401882b704821e040cb900d24261144947804d028202f46fd80ff024e145439b86c50cb63ad47628ea91d62086631085488247003412081fb0d521bd402680bd0246092c10c8781242653440cf421984821bd435480bd05f6000424280ab05de069c10c8f2d1df63cac1ad8f14843304f47848f5107ca3c720d3ce031bfa383c1f28e00824700340e640c58f8e031418b8f30818b1ec43e39305062e3bea043ce031c1a384c70083671bb100360d3818704820c7c057800d039e1e04043800f009a1b4c000875f06d609fc22c83ee810f1e048e98256801b090418f80af03f60fcc04387a7018a0034909842f024653440cb821907fa1b4c016400d87f6003400781210e9a4fdc0c643fba356516412b43f388a20ffc36980010d9a0fca1fbc4c30c110fce0fd83f307f60fdc42d43ff84820c7c0578eb287f738347848f551ea207f631081fc87ef07ec0998e690e0639e21f9cdfd1c2638343758de087df00146fa42898da209c20d7c73904e1059e0b381af03f50556131850101b500c61fb8155030e0fbc0a983f302b609040038fd70e2a4c5c36c80310c920e0c14443f787de05540c3815308410fce44d842087df061c0aa8eb507de226c14e43ef82aa3ad40c383ef1bd2055c38a86d91d8a0a5c97f8ea887df055475a818707db0a84762415582b205540ae8de9030e0fb438a832106460904060804d015603fa1f6c89b1d420a7c76243e98a060e6422b8ee8879310b417f410d88ae3ca2017c02f021a3c2a14ecea1053a3b121e2cec31d82114c76243bd9e563cb42298f288773384c7a784571eb10ede6fe8f0708ae3c2a1dac52b039d0ebe20b844a87470bf4998884f0d4d0e6e23781ce871f0c1c34b82fc812f025c0e7437d85ee12fa1b8c443039d0b1e28b8711058e52da1b7cf9f08750d6602288f51256180c98b827485272c6c015829284c7) (ReplayFast.packedGroup 6 0x3261bd83810699031680082868187149c0e740a1814207ea05fc51b039d02f636c8714816b070c059c16b03f502be07e81fe811716a400384ba8113014c1ed810a810b11c40b981ce80ef392c77482e11e51019e1098215042e0eb202dd323067209ba02cc33715c9011e1ae83c280631c241f38ee0803b50f400e401186421b4c36b8011008e00c4120815f2a7500c636986d70d9a0c84192812900623efc002800102be052435286050de202d47648ec31d52082c72e4031864200443698030808f0c843698011064a1394018c107000900461928030801b02ac4cf40099d6a0fb46f44005801a00440028009048100de0e78f7d005b2b74015825c802300141208089005a011c01b801100ee399c09581fb010a0032023c037002201dc01680891cce04ac0fd8d911b26011c02d805900ce022c2b584c48113016c0068693008e0224336805b000a0164033808b098a1c8c38580af039e11b42b7857303f102be0028122811719b400284ad0a3e073c08681010d4e0fdc144408980b600340448037002201dc0168559025607ec16d80051e3618cc453800d02864ab4042c1652a7901de023800d05da00dc02d802d0d260534a9e403780b6003401b805782521a4a01bc00d03f600dc02c4047800a0904016805b001a015c349403782ca38aa016c005001a0214016804700ee004401b8e3b000a04a40454077802200dc03b8005001a0904349812902a239d473c89811cd101de0088037000a003409581fb0482059403b8ea9025620ec7624077801a07ec0028077048102160088037000a0034000824100b6021403b8692810b02147258f071e961a4c094883a810b1a4c0948151010a0cd44018771015e39e473482990df102be19a88030ee252ec044c28d065502167278e931c7501de0b2803280b7001412086d7001900de00682a31f7e01fc01b805902ca0c8a02cc005048100de00682a3000a0cac016c6d504810046002800d04821b5c349800d000a09040b28de8800b0164006801100fe00dc0168059001a004403f828d03f600dc00080770aae021436b86cd0c520224173805b0009022671a81391be9021614682a30005016e0fd86d70d9a000c7278e4d08b2016c0e7954d0bad01de00680110d25016e09981391c390166008800d00b202bc34940599d6600460068715064a00c40068715064a139405780370472016c02c82910021016e38a800d064a061c29f800d0e2a0c942728037265608e41488f3d0d39016626a86bb0ffd015e0b28192808f1a4c00640378e2a1b4c006c037001a011c02684b70ad218d421e853f1d661a2c33280ff057602fc061805b00ae01642b98445024e164c2e6854f00620504152836306e60a2a02dc4c50cb20f2c1414059806e003402384b71d6615a43cd803080af1b44006404988da073a023c049008d0156147802b1631011e120800d0bb600da006c055006e003402580470a41015602b8059006e003404381cf00aa011c0fd86bd00b6147428d8347031a082422d405b808e3acc01b405980aa011c01b84ab1d65015e01b8055008e07ec02d811d095603ec13b81310111003602a804703f600dc17f80fb00b60bfc01b800d09e23cc402a804701f63ca476f80c10a064d141b680011d66127c34a84af0b123a447368059010e0e6421082051201003601b800d00ab011c0fd80370d520154759852100ae14242c34055806e011c0fd86a9017a073c02a861d08110156023805503f600dc35480bd027a1874281405583f61aa401b808502e5011e38a804701560122023c0550db200dc07b804700aa09042728591051a000c36c81970706456202ac7150a4a14ac023c037008e01343c083c880931c54023c037048205140ad86cb0ce100de02380490002031402a80b3039e00dc38a942100ee04fc72540b380aa04dc2384055808e015406780378092011c0b580370e290156024830701721e02024c04905fa01540bf935102fe073c024871b010e02cc22b80c882ff015409bc047019f14ac38a40c99bb20b5c70040b39c960b5c78d4055808e05ac02482fd0c6e17e44b283050482014c2c880cf0f0246ac80680b3024e04dc7f28055120a0324141413780920bf4067824109ca0a3426282a50005049e2cf866907961c72067c241017302ac38a4049808e10440248047017212b4254851f039e033c455812382021a9c086cdbd1b6a115c6aa41019aa636cc22b8dba819f011c02480670172213c06782710cda12b499883f6819f12b41d140b98092131475687230745019e29187490989012602386d10091011e0fd86f5008e019c067812702ea22442ec89651d76040439080b904cd04060fd80670dea1b4444881750bb20bf431b8ebb060a06b413886e311aa038c39c40d7826e38aa033c1fb008e05d437a82c5018e135c2fb806701ae09c4071810080cf0b1402381fb02ea1bd428685d700cd04060fd8175058a14e406382d30e71035e2ea86670e49011e0fd80cf024e05d437a80d7058a087402384d70a72031c2fb85310a6a09c41698739043e44ba023c0d7060e0b1400081fb019e05d437a8067008e175c289810c80cf019c00080cf00220a6402340d783f605d408081fb019e049c06b81230989049e6d181371abd035e0fd86f50c6e033c0ba80d712ca048c34d87231fa2049c72195391122))) (q (q (ReplayFast.packedGroup 6 0x14c31c80070496050c093809307b6022408380e50a1655cc138410781e6092c0af814905d20c2ca3d872c801b041c0068714820f18e412583bf03e2041c130931700a6001c101825707360e54054420383e21c343898039017e09c20f8c63900a6050c13081c7a79e4282006c0f3038600320d2c311016d064639a856507161cd40c88747279106462d2859f0b6616ac0cc8735030e003c00b87470e320644143802e83230e0c13a40138002387473a865d0025008601081208027004c34c418f8026063a0bdc013080505de009834481cf004c073415980260cba09cc0130acd04ce0098326823f004c18d40f980262b4a078c013143503560098a2681a7004c573408b80262c92036c0131565018e09c81f080970c7c132830680331c5403681f901aa166c2cc804b0e9a022c30180630fca0d8c3068631002224ec12a831301ea0c7c0698019030d0356025874d0116180c03187e500da0d8c008893b097605642d485a301ea0c7c0c380d303f2095400cc019015a06d200cc60f003211341ba834a811701b40258011048207e415a80f880db018c0258603009a01b404581a50286041c0ee839a8117018c055804b00da0c7c0c380110e9a24ec0998255010238340ee819080db02ac18f8187009a004449d874d00da04cc12a808104be383432f80f1015901b63c1860302860d8c08386cd01a61932031c04b002224ec3a681ff0c0612fc0558783063e022c0318353030e4284069864d020e050c12a918d0369018e045804b097e1e0c11c80ab063e1e54008860d01aa0b4402881ff0666018c11a854502f605dc6d782250af20d54101810680c7180c307844d0c9a018c069806d05ba0fc40a1839a81ab12fc00f847d11064042045c6cd0097183c3018333017a088c323804b097e0c1c12680ab00a6022c14b81430ba213042a685a308fa15e41fa81c72646047c4d5404b8e9a180c05e864903fe035402582ff056e0e7427880f3031a03f4021c0431b8d012e301874d127602f432480d50666191c2bf808b009603cc076829704aa0a3a14bc2b30735035606a802f030d093612684be851f0fd4140c1cf1d85097e00985e725ee039c6b7425589fa0a3a126cfd7060d06c60c68ec2826b063492c40f983ba076a05bc013016d027e083958080ab027c02a40e58d8202f2050c0110e2901c60d8871480ab025411a40139122004a015c0a10489004e015825f00aa00ac09a825f1ec62094009825904aa01c41268855071a03e2038c57b00561cec0729125072a07fa009c0db20c2209c821801300560954a31805580e224e2020c6370d4900de2798715006e13cc0208055015a0194277427f89fe05ce38a874d01b50156282874d00a9056600282b500fd037e0ac80df0e7e015a06fc15905aa09fc03f821d0502063413886d70da61b34002817305be029c189947301be0a3e282805485030a040ac4283820e0e6a140c74d00ad09fe317800484fb0e84373417f8c6e05fc178427b89521ab206bceb501ae37a209fc577027d09de07e817b1b8d09a6052817084bb141406d425b85fe12dc17e425782161f341cd4247872607fa122c1a1030d08fe06092f0847b0dcc1bb822c82df0b340b7404382f607741af804283433ad414e8009801208f4146931106f2360c0d0423d9d6a3aa414b8ec4846706cc38a42318da21c52116c70f077607ba115c0f30022070c11d8170801b1e6400684cc8453027404983ac844b1f342bc80ad0245087e36b806e8433072c11b421783961c52109c6f30211083626687148417043c1d74209821e08d2102c0a302dd07f609c8371027d07ee18f871483f3041c09f41f186e20e6a094c1291d5d02b609480ac83cf04a43f1416b825205aa054c129015107960948530824304a409041db825223720e7c129047901be094806e831b04a40c6407f825201fa0b8c17103f505a60b481fa82db05b40fd416f82de07ea093c12703f5027604e81fa83970ed40fd40a5814a07ea049c09303f5028e05181fa81e703cc0fd41c38a4a07ea0dfc52303f506f628781fa836714640fd414f829e07ea0adc15b03f505960b281fa82b305640fd415182a207ea0aec15d03f505360a681fa82bf057c0fd41b18a5a07ea0b0c16103f5058e0b181fa82af055c0fd409b813607ea0d6c23303f506a618e81fa812302440fd4113822607ea08ac11503f5045e08b81fa821f043c0fd40e981d207ea077c0ef03f5054e0a981fa811f023c0fd41a7845607ea0a3c14703f505260a481fa802300440fd41a1854e0d620cfcde3046d065e2f283f681c301cc0704015802a0c620c9c24f081901c600980708117166c045418585920bc20bfc21d07ad05ce15881b0815b1144056416b88a214ca0a2c4510869050e228843a8283114421b413f88d2073a09ec46b039d04e628981ce826f119c0e74133884e073a095c42b039d049e28f81ce813b02740e7412388c6073a08ec461039d029605281ce821b10a40e740938126073a04ac095039d027e04f81ce8217111c0e74107888a073a080c29b00562c5a07fc20d050103ee11282ca81ef0b0401588b6819f0b3c01588ae81330264815408da81a160c0d9878880e300ac0388189043a08b2038c0cf011a07940158059070607fc038838d04b1023606785bf00560e347f2825903060232067c02b04a9) (ReplayFast.packedGroup 6 0x1b440f2405180d20732023c04d001604dc003828d00a2001c0058137023a1c5414686d71a96011c1298da71b1a0a7c6a64051843e2122026c00b042d011e43493c08017001c033800b02b60594183806100a20364023800700ce002c0ad81650169009e1ce818c8017001c00580d91122019c0c686d7073a01ba005c00b1122079c0a2848d0111002e44880070016013421981e70dae02d2005c8910016022c0f3400b80c2016c0338891000e12ac253849b0472093c29f818d039e06e400580c50152009c36b806f0722087413c82708153073c00b86c3015103162f38211230d002e127818d0a7e073c2f380c7042a06642da91890e260604005823501531b5c05440c383be063205ac6d1060d019e03380b1800e01f438a81870dae0682057c3b106c5011e1838635008e3f940a240a983ce05ac08d939c80fb0e4c057407981c237a2033c07900ce014438a8061000e022c0748011060d01e602884a70a9e0502033c05100c2224403e806700b61b5c0f3406780a201f4356860700c2019c0038715002206cc1838157039a01e416e8373277101e60038011039a0144356860b05fe0e1c30181410a7e462403c820127820e741c9838b06d101f6028806100ce224400384ab0936036403e808f83861c5203ec6d702d6178c11c806f00fa46241c994bc80fb01bc6e3824680cf001c02880611122019c03e84ab0472093c16886c30c0a19d40a1853f011e05ac86d8179299e08d408c939c811f0144033808b80c2022636b805a80fb079c35692f126060cc202dc00701b2016a033c05100c2001c03384ab02ba1ab498182fe80f324146e381fe80cf01440308007060e08e40d4816305a2061c302860d0286087429f8301018a0a42030c63504f5016e18382ff009a08fa029c0c7009f017c09040478d5a01341c7402981861c52003c00700523f5c14682a50007000c38a4029800e18e42454027839e179c03385b4800f0e5405b802704c2061c003818d00ca0bd498b80290f4e0c343e94007804e001c10e82610c72014c35682630e2a01640c3801103960e0c39f8047011603fc07d808d00e6018c1cd82931ff613dc058404781e203e402c83d10dee53ac06d4027800e46ac2e68110801b08ec0d0400791220e54027800d00b60ba4003835d045a0e0c03c400780b60ba401380f300a6092c00383df03e6043ca3d400784c2009c1258053008e4c5c0298639000e092c9e78729214208d42bc81430215016e1308244808f005c105402784c2009c12283950319009e1ca818d05d209841ca93170052009c1ae822c804f0c2431c83c7030e071c6f4807d0902096446780d4801b0224174800d06ba151a006c08905d201840ca8027001a098498b800721f6016c047874d039e07d4023408f84c20224037802681131c54030819504c2014c227808900b603b416182c480b718e4029824b046a06ec047805b00a9023e9e781e081131d341308053089e01840ca8027001a4c5c003824b039e07d43c582c5058608d404484a7280d022698b87cd0112086c05a408983ea4c7a030c02704c20184041c1870e2a1d340324075a0360482032c18d034101860308027001a098417a82f705d201bc3a680530c7201940a185d128de1b5c12a81b080cb1b3433c824b00721e541e1833f05060e92030c02704c24c5c014c053000e076c054813704ad009e1308029004e004403081470489018603080f304c2014c0148027089e004416282c303861d34006824b02e2019411a832912f501960308029004e1d34089822a80c309840798029004e0044029844f058a4c5c00381950111016e0e3814280530034130931700a618e400381870052049c253849b037e041c0a185b503ea43b411d8de9010603c2014c0f304c2014c014816d01660184227874d0f2a01d4027402981e60034130931700a618e4125801105ee0ba40308795078601940b483390052173c2e881430216013c003938c80531e541e18339067e092c0298065262e18e400383eb089a4e343ca81690052013c0d6830a80533a043a0823a804f4c5c02980070496009c014901b07b500a600680610052016c0a6819500a603cc98b80071fc60b14044d01b05e5016e079817105ee0ba43ca80468053065431c80530496049c253814f028600a40ce81e0804f09840c3802702a2053c0d04027801a4c5c02980070496009c2d081f707b600a4044402780c2003498b8053000e092c7f18027011e03341e0847f067a082402d40cd81e60ba416182f302e225ec027821b04a1023e089811506160ba40724027a62e001c80d8026811301ac2bc4027800e003403080530496009c1ae847e804f03cc17482c305e605c419e897b004e0944194406184c2061c0308149028e068203ac0f3001a4c5c0298639000e092c0518195011e050c03a823500ca1744066821080c34c5c003800d01120984079810702be3f8c029863904960184032957d058602f411a873712f5019623f947b0e55018698b80530c72024c03080651f3e050a0afc0f300a618e412581f507b61e54049806100ca023c17b814302da3e8411d410782c2058c122408984c2061c044816102c60682044c089262e014c125810707b601840d54107a62e092c0038053001a02242e8815f1fc6041c072415f837a436c23c90c107b50226079800d262e)) (q (ReplayFast.packedGroup 6 0x4c40cf821b1d85006e07581cd00360e74990402180120064011820d006e00cc00881b10042070403381dd06c500860118007006600240088281041a00640d880ed01ea066c1ef80370e6e008400d80350486204c02f82b3015a041a01ac0090022077c0d84021871a0082019c0090022008c140820d036200e401180ed01ea00640cd83df006e00fc0618033009200d4177839d25b2009201ac023001200d417f8007060500fe00480d51e8100e601180ed01ea0064106819b07be00dc02b87330072006401180ed0022030c0248035009e04841778050807300dc02580570046083400c800906ae001c0be824110261e4201bc009003202f4011820c804b077c0e640199122008c17a8009002207ec0c38019031a00942a980790efa043c7f040258046004400c818d006e0bac11e8024806f008c0088019031a01d40048ec303f6061c17a803728e60954012913105060a12012c023002200640c6807500123b0c0fd818705ea009403c40378aa64c7403c4019804607ec0c382f905ea002403a838d072a006414280370c8a0a4201bc02303f60e3400482f9072a0064142818900ea061c17a801128e600dc0dc824303be0a4201bc159069e4c8c0738e5e804b09fc01b40238022008c03f80090172009412082b1055622440048011090a06347548ec11d420f1401f8ec4804b008c00880b900fe002412080a7004a023c25f4025801202e401180df0789008e00480b9004a08dc01181df004a002405c82370046029c122402380462244008818d1d69009605c8009077a008e02d80108013004400481870072020401281a51c060024012802303be091201dc38300410096004802480470024008821f0012020c008400991220e74004803b072607fc01c80f500220634011812907aa0acc07e402380220634011803882230e840c8871480c7018c38a410f92761c5201cc0390e29041e0fe871481ff086438a40fb87424ed2079c2070e2903ae1d0836081bb03740f740e5897a1c5200ec01d03dd038e38a83a10315038638a83a104d503661d0873081af0e8438040d58742047a066c3a1296d03261d092e2818b0f8c38a40c3a30e07ba060c3dd03dd02fe1d08676816b0e8429e40b1a6e207ba057d0e103dd02ae1d0885c81530e84361409f899e1c52047c6d30e2901d6366871480df1b2c38a40618d8e1c5202bc6b70e29012e3578714809307d40f74047891a1c5201ac3c103dd00ce7b581ee804f0e8413740218742159200dc3e103dd002e07581a08013004438a80390076006c24a804b030e02042868009034a0c3416280531c05002600d803b0016002424a863a8013002400880210e9a063436b8032804300ec00d8265002201bc0088021004e02fc0c6803383be05d2013c5f702d5002600d803b04ca061c00480258dae01bc00840238076002c019401b8036008628687148037006c01d80110e2a133436b82c501ae014c72e8eb5025a38aa00dc8910036009444880110076133436b82c50016092428681cf0bce0084063807480432244008818d073a00ec4488011031a133436b8307072a09d409781748037224400d873f002206340ef80110042009c008402180de05d200dc891002206340e781b901c6006c26e84df0069006e44880e30076002c00d84cd0d96023a00dc89101c6004401d800b02d6006c3898023008d006e4488011031a05ac00d80e3039e06e401d800b00ae0b1c023801f0092018413686c90191006e00d802080af2244008818d02d6073c10a80e30372179c02b8060811f1e5c39c4061843a06bc04f838480af04cc39992e3009236c4133404980220b1411c82af00dd011e0088121009e042c024403b802200ec36b80568077001401d804500222244061804680b70c3c05b403b843a00ec2e08307109e12b4336819711220a22023c04700761704117404780b6011c36884d680b700442f080c109620c8a023c4d702fe3aea008c08f01421c540308011008e02ac25f8689000a1c9c02d409d877a39247a18f4102ee3cfa023c4cd008d00460308011014202261068046801b003411d8269030d0136003837c804b08741384011804a004404e832a804b018438a874d015612fc04482fd009a086409f81d30a7a155c2ec80250126028c00f85d1034602a411d816c815302bc1fe40898e2a0184055804d0432029429440618e2a03cc055800502a60224002801100c10276052800481130f140524077814604f2023c047097d01860a9824480b74a8403b84531d49013604e812b046d011e0038306807b073c0b74029814a02ca005c00b005200560238187073a02dc0268007001604dc023806100b6022401e80db031a061c08e84f301e2459441490b701520e2c00a80f923ca0f4445280d3214a08e41b2812b032502a606d80f10b060afc03685e5120643f41bf8183031e07fc09a853f06e9022e83181ee807b061c154818d1d5637ac766803d1d45022606d83c7009a018402d830909e602dc0eb80f080cf0bfc1d885b080c3002c0268061008e061c04580890bc6047400380a9072614fc2f181ff01fa153c03340a98a7e06340dc85788117011c0c3804d004e12a491480b08113002c03085e30952011c0268007030e073c044922900f902260e7811d00fa073c29f854f0726019e0ff827703aa1de2030c4a9009a) (q (ReplayFast.packedGroup 6 0x284000800502da085c0b380730b0224fc414880508ba107c20784f708be18942208475104a20242689069024a003400880b6800b002c00684f708ea16ec05b800101a2001410b893f088220944138125101241a440384d1185a103c20e841f001e004615f80d301e201b406790b92272084a007c5bb000202dc00680f1001e022c003400f816e03541a0400b89ee0004005800e801b13dc2dd800101420034081800b042e028c0b880d1002217b42ad9161101603fc40384968023002c27b85bb104a209c404880722c230b421f841900ed003627b84750b76000405080110b0224fc0058825104e1f848348807001a005424c801302ae006400b81b92a02089c05881e3078e006c37f930d0756354405d8da08033004405b84f7127e209441388070b760054616847508822024268841f083a103c00585810036034c1e9885524de433c0f686f3071a03dc0844017865a02dc10e838d1722016200ac00101420344009c02b02cd00360b680d10019004600080a1042e0812007c2171d85003649f8827100e209440485010b7611d48a784990d4619ec05e400b8e5e01ea002c4f71d85000605b800101e200240058173043a01640d3818902b24c8c006800f02020a4c11980050a023d02007c00b01f2087485a8058801b00242de80d304c613dc2f8806d23de03e2005c001071a03c2002c0a300c50006004826302e606240028007000205cc2f481c9047602bc08b802c800f087402c940d104a41a4003400582e617a410e8059281a209483488090002072411d8189000a01ec08180af000f03e49be80d2800b05cc2f4821d00b2503441288090002072411d80a1042e002c006800501fe0e6c141800702160a2c0e6400d80e6023407c400b8bd202bc06e810303a20e6a001c0a500c500060508001000a054c0018307016a0bf2001c0a1000200140a981610016051c00182c5008200a4448800902a9000e05a8483017900060508001001a054c183806100120284000800d02a60c1c17e80fb001e011c001860f00221ab40528187262600ba008c0a1001a000c000815305fa0c1c07d8011004a004c3e5835f06a2429c12380d50dbe061c08880308027000400680a102a60c1c023816105fa000c00880250a86183c07d821d020a0d8c00993170676032c2fa81eb0475004e18382fd01f6007c18287e9005e0e140c380d5013a0292001c0a1000200340a9830705fa03ec00f8305000620b449983628023183c1569312801b003400080110c2a150c307860701420064077800901420d5c0e6824109f21ab42bb85730216138480a400d800202840ad8231060d000600080070482001c009801d0312029402280a102c2092c0a981470146024c09f8015017a4edc44880a3001a00ec11440158142018400a80170589007600980a5008a092c301860f000609d200bc6730d8a0dc406b401581421d1439b83ad0019004e0b080130312054c0b080070142035404e8027034e122c02280e301ca16dc1e780170151004e0a9800704960284001835d214e035401d809c8003001c0b0821702b6053c118806f001202841dc8263010e0004009813b02963d2c72582a10a6e04e2008c01100e200540ad8217014203cc1834011814207641208007003a027c0628011019a486c059401d81d602f200cc27d016500461208007039a0bf432584f88007002400180a102c2054c16282fd0cf60874062800700b2062406a81f9013a009c13180d3035a171c73788e501b5000e05080e10006004433980190749006e10e8058803302a4007801702c20064130800703be0f3c0fc40198142018407540118012000c0a38161017e028405e84ed0cf6087402c86ff04c600b405b85c708ea1c7c432886d26ea425c03681ad034e036ca0680f0800702840088003030e098400c80bd02b60c1a00cc0a10a82486c11880b28007000c14683830155000e05081cd01b2001c17880ff017a053c0014011814202a406480e900de02ca001c17b07720edc0018013259e0a54707400b8012087427592a1030a0172004c00b0046002404480750032008c1068009001602240fd88910022061c14081b100360204010918d015a267400e40218012383200ec1b90046083400580090112013411c87950022014c0ef822080370024008889100320a04011820d036206e42f3800b011207ec0c3804d04721e54107801d0736014c00d8220803b008c004800b011207ec026820d097e15bc09190150369006e00481df07350066004889100220064a3980db09fe00b200cc0091122004400c825d041d0066011820d00160024044804d0472031c448801104aa014c090806b0735002e4488023003600440108255003a03b40278019041a066c07a800b00ca06340c380970802105c0738e5c8017013c053809500aa061c0db800b03be0eba010c019006e015c00e80110042061c1598247073a0634021807c8043178c0d280650016368c0dc838d03be15e42738242803b006401180370042001c251825b039a007402b80330131007600c80230042001c106803704b60734075864925ca070425184b50036066c00480ed01ea004436282550e6e043400e80c100d2012401e40338c9200241c582728043006c004801104ba08da00dc0090032008c106803700220a040d880330042006c0038e0d010a) (ReplayFast.packedGroup 2 0x16e05cc0048003043a0164000818904c607a4069400381f200240008263293a20c43fa80030716061a001d40f000306240b9800904c6001411980010142068476181870a02000a002c02d016e0004050800d0016040c002830502ce003c07881a1030e026c04883af038a001a007c00b0206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30043 : (runProg 6 (evenMask 217) (s30043,get4 s30043 0) p30043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h87 h92 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s30043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),Z4875,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R Z5530 u23 23) u87 87),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u49 Z2505 49),(R (R Z6809 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z160,(R Z3980 u78 78),Z160,Z160⟩,⟨Z971,Z5006,Z971,Z971⟩,⟨(R u109 Z1931 109),Z5631,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,(R Z7158 u116 116),Z2754,Z2754⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4373 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1144,(R (R Z5144 u56 56) u78 78),Z1144,Z1144⟩,⟨Z2060,(R Z5775 u56 56),Z2060,Z2060⟩,⟨(R u45 Z3117 45),(R Z7507 u116 116),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z455,Z4592,Z455,Z455⟩,⟨(R u92 Z1442 92),(R Z5299 u56 56),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2247 43),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z772,(R Z4912 u78 78),Z772,Z772⟩,⟨Z1754,(R (R Z5549 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6898,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,⟨Z1008,Z5045,Z1008,Z1008⟩,⟨Z1975,Z5662,Z1975,Z1975⟩,⟨Z2786,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4404 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1243,(R Z5181 u78 78),Z1243,Z1243⟩,⟨Z2089,Z5831,Z2089,Z2089⟩,⟨(R u128 Z3186 128),(R (R Z7601 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4696 u56 56),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1466,(R (R Z5338 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R (R Z6457 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z829 u78 78),Z4936,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z5571 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6967,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1068 u23 23),(R Z5079 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1993,Z5701,Z1993,Z1993⟩,⟨(R Z2837 u87 87),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z381,Z4469,Z381,Z381⟩,⟨Z1292,(R (R Z5229 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5890 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7770 u30 30) u94 94),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4764 u56 56) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z5403,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z6588 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R (R Z4974 u23 23) u87 87),Z920,Z920⟩,⟨Z1864,Z5597,Z1864,Z1864⟩,⟨(R u49 Z2688 49),(R Z7061 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z269,Z4229,Z269,Z269⟩,⟨Z1107,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1107,Z1107⟩,⟨Z2034,(R Z5748 u56 56),Z2034,Z2034⟩,⟨Z2952,Z7426,Z2952,Z2952⟩⟩,⟨⟨Z397,Z4530,Z397,Z397⟩,⟨(R u92 Z1347 92),Z5253,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2216 43),(R (R Z6068 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3325⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4822 u23 23) u56 56) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1610,(R (R Z5510 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6739 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z724,(R Z4885 u56 56),Z724,Z724⟩,⟨(R u128 (R u92 Z1670 92) 128),(R (R Z5534 u23 23) u87 87),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u113 Z2509 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z165,Z4000,Z165,Z165⟩,⟨Z986,Z5012,Z986,Z986⟩,⟨Z1950,(R Z5643 u56 56),Z1950,Z1950⟩,⟨Z2772,(R Z7182 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z318,(R (R Z4379 u23 23) u87 87),Z318,Z318⟩,⟨Z1201,(R Z5151 u78 78),Z1201,Z1201⟩,⟨Z2076,Z5782,Z2076,Z2076⟩,⟨(R u109 Z3137 109),(R (R Z7533 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z470,Z4618,Z470,Z470⟩,⟨(R u92 Z1447 92),Z5306,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2299 45),(R Z6262 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,(R Z4919 u78 78),Z776,Z776⟩,⟨Z1769,(R (R (R Z5555 u23 23) u56 56) u87 87),Z1769,Z1769⟩,⟨(R u49 Z2527 49),(R Z6920 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z188,Z4116,Z188,Z188⟩,⟨(R u92 Z1020 92),Z5050,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1981,Z5667,Z1981,Z1981⟩,⟨(R Z2808 u56 56),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z353,(R (R Z4413 u23 23) u87 87),Z353,Z353⟩,⟨(R Z1248 u87 87),(R Z5192 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2093,Z5842,Z2093,Z2093⟩,⟨(R Z3232 u64 64),(R (R Z7653 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4718 u56 56),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1489 u30 30),Z5347,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2322 109),(R Z6476 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4950,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5576 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4176 u56 56) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2006,(R Z5713 u56 56),Z2006,Z2006⟩,⟨Z2869,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z385,Z4474,Z385,Z385⟩,⟨Z1302,(R (R Z5234 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2175,Z5970,Z2175,Z2175⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7776 u30 30) u94 94),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z565,Z4783,Z565,Z565⟩,⟨Z1573,(R (R Z5419 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2338 45),(R Z6610 u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,Z4981,Z926,Z926⟩,⟨(R (R Z1884 u108 108) u116 116),Z5607,(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u113 Z2712 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,(R Z4240 u56 56),Z276,Z276⟩,⟨Z1122,(R Z5115 u78 78),Z1122,Z1122⟩,⟨Z2043,Z5755,Z2043,Z2043⟩,⟨Z2965,(R (R Z7454 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z401,Z4557,Z401,Z401⟩,⟨Z1372,(R Z5264 u56 56),Z1372,Z1372⟩,⟨(R u43 Z2223 43),(R (R Z6134 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3351⟩,⟨⟨(R u45 Z627 45),Z4837,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1619 u87 87),(R (R Z5516 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2435,Z2435⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R Z4899 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5540 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z173,Z4048,Z173,Z173⟩,⟨Z992,Z5020,Z992,Z992⟩,⟨Z1959,(R Z5649 u56 56),Z1959,Z1959⟩,⟨Z2776,(R (R Z7229 u30 30) u94 94),Z2776,Z2776⟩⟩,⟨⟨Z330,(R (R Z4383 u23 23) u87 87),Z330,Z330⟩,⟨Z1218,(R Z5157 u78 78),Z1218,Z1218⟩,⟨Z2080,Z5795,Z2080,Z2080⟩,⟨(R u109 Z3145 109),(R Z7541 u116 116),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z478,(R Z4636 u56 56),Z478,Z478⟩,⟨(R u92 Z1453 92),(R (R Z5327 u23 23) u87 87),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2308 45),(R (R Z6314 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4924,Z811,Z811⟩,⟨Z1774,(R (R Z5561 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6933,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z192,(R (R (R Z4134 u23 23) u78 78) u87 87),Z192,Z192⟩,⟨Z1027,(R Z5057 u78 78),Z1027,Z1027⟩,⟨Z1985,Z5682,Z1985,Z1985⟩,⟨Z2816,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z359,(R (R Z4420 u23 23) u87 87),Z359,Z359⟩,⟨Z1254,Z5201,Z1254,Z1254⟩,⟨Z2099,Z5855,Z2099,Z2099⟩,⟨Z3237,(R (R Z7657 u30 30) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z521 43),Z4741,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1503,Z5362,Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R (R Z6570 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4966 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R (R Z5582 u23 23) u56 56) u87 87),Z1837,Z1837⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7005 u30 30) u94 94),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z247,Z4204,Z247,Z247⟩,⟨(R Z1094 u87 87),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2017,Z5731,Z2017,Z2017⟩,⟨(R u128 Z2880 128),(R (R Z7402 u30 30) u94 94),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z389,Z4492,Z389,Z389⟩,⟨Z1307,(R Z5243 u56 56),Z1307,Z1307⟩,⟨(R (R Z2202 u108 108) u122 122),(R (R Z5993 u30 30) u94 94),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R Z7782 u30 30) u94 94) u116 116),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4813 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1579,(R (R (R Z5427 u23 23) u56 56) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R (R Z6682 u116 116) u122 122),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3559⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z931,Z4990,Z931,Z931⟩,⟨(R (R Z1889 u108 108) u116 116),Z5612,(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R u113 Z2719 113),(R (R Z7119 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,(R (R Z4259 u23 23) u87 87),Z286,Z286⟩,⟨Z1128,(R Z5126 u78 78),Z1128,Z1128⟩,⟨Z2048,Z5763,Z2048,Z2048⟩,⟨(R Z2970 u60 60),(R (R Z7458 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z405,Z4568,Z405,Z405⟩,⟨(R u92 Z1387 92),Z5278,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2234 107),Z6174,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3359⟩,⟨⟨(R u109 Z657 109),Z4849,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1623 u87 87),(R (R Z5521 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6779,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z755,(R Z4906 u78 78),Z755,Z755⟩,⟨Z1731,(R (R Z5544 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z6885 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,(R (R Z4068 u23 23) u87 87),Z178,Z178⟩,⟨Z999,Z5035,Z999,Z999⟩,⟨Z1967,Z5655,Z1967,Z1967⟩,⟨Z2782,(R (R Z7261 u30 30) u94 94),Z2782,Z2782⟩⟩,⟨⟨Z341,(R (R Z4396 u23 23) u87 87),Z341,Z341⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5173 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2085,(R Z5813 u56 56),Z2085,Z2085⟩,⟨Z3153,(R (R Z7597 u30 30) u94 94),Z3153,Z3153⟩⟩,⟨⟨Z495,Z4676,Z495,Z495⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z5333 u23 23) u87 87),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u109 Z2313 109),(R (R Z6366 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z4931,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1780,(R (R Z5566 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z6942,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4142 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨Z1989,Z5693,Z1989,Z1989⟩,⟨Z2827,(R Z7337 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z366,Z4440,Z366,Z366⟩,⟨Z1281,(R (R Z5222 u23 23) u87 87),Z1281,Z1281⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5862,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3263 u123 123),(R (R Z7697 u30 30) u94 94),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,Z5377,Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z905,(R (R Z4970 u23 23) u87 87),Z905,Z905⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7044 u30 30) u94 94),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z262,Z4208,Z262,Z262⟩,⟨Z1099,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨Z2022,Z5742,Z2022,Z2022⟩,⟨(R Z2889 u116 116),Z7411,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z393,Z4510,Z393,Z393⟩,⟨Z1327,Z5249,Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R Z6012 u116 116),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3319,(R (R (R Z7788 u30 30) u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z602,(R (R Z4818 u23 23) u87 87),Z602,Z602⟩,⟨Z1588,Z5463,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6722 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3572⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,⟨(R Z957 u23 23),Z5000,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1918 109),Z5620,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R (R (R Z7140 u30 30) u94 94) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4314 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1137,(R Z5137 u78 78),Z1137,Z1137⟩,⟨Z2053,Z5769,Z2053,Z2053⟩,⟨Z3105,(R (R Z7492 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z437 65),(R Z4576 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1394 92),Z5290,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z6210,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,Z3378⟩,⟨⟨(R u109 Z664 109),Z4860,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5525 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2483 u108 108),(R Z6788 u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4878,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1659,(R (R Z5531 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R (R Z6820 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z161,Z3984,Z161,Z161⟩,⟨(R Z983 u87 87),(R Z5008 u56 56),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,⟨(R Z2757 u56 56),Z7160,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R (R Z4374 u23 23) u87 87),Z300,Z300⟩,⟨(R Z1145 u94 94),(R Z5146 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2064,Z5777,Z2064,Z2064⟩,⟨(R u45 Z3119 45),(R (R Z7513 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5301,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2249 43),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z773,(R Z4913 u78 78),Z773,Z773⟩,⟨Z1755,(R (R Z5550 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z4100,Z185,Z185⟩,⟨Z1016,Z5046,Z1016,Z1016⟩,⟨Z1976,Z5663,Z1976,Z1976⟩,⟨Z2787,(R Z7299 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4405 u23 23) u56 56) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1244,(R Z5182 u78 78),Z1244,Z1244⟩,⟨Z2090,(R Z5833 u56 56),Z2090,Z2090⟩,⟨(R u128 Z3198 128),(R (R Z7602 u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4704,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1477,(R (R Z5339 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R (R Z6458 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4938 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z5572 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R (R Z6973 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4166 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R Z5081 u78 78),Z1076,Z1076⟩,⟨Z1994,Z5707,Z1994,Z1994⟩,⟨(R Z2838 u87 87),(R (R (R Z7364 u16 16) u30 30) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z382,Z4470,Z382,Z382⟩,⟨Z1296,(R (R Z5230 u23 23) u87 87),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5923,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z7771 u30 30) u94 94) u116 116),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4770 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),(R Z5404 u56 56),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2335 45),(R (R Z6590 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,(R (R (R Z4975 u23 23) u56 56) u87 87),Z921,Z921⟩,⟨Z1867,Z5603,Z1867,Z1867⟩,⟨(R u49 Z2694 49),(R Z7062 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z270,Z4231,Z270,Z270⟩,⟨Z1108,(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87),Z1108,Z1108⟩,⟨Z2035,(R Z5749 u56 56),Z2035,Z2035⟩,⟨Z2953,(R Z7429 u116 116),Z2953,Z2953⟩⟩,⟨⟨Z398,Z4532,Z398,Z398⟩,⟨(R (R Z1358 u94 94) u122 122),Z5256,(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨(R u43 Z2217 43),(R Z6094 u122 122),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3326⟩,⟨⟨Z618,(R (R Z4824 u23 23) u87 87),Z618,Z618⟩,⟨Z1611,(R (R Z5511 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6742,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4888,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1671 128),(R (R Z5536 u23 23) u87 87),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2510 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z166,Z4012,Z166,Z166⟩,⟨(R Z988 u87 87),Z5015,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1953,Z5645,Z1953,Z1953⟩,⟨Z2773,(R (R Z7183 u16 16) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4380 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1212,(R (R Z5153 u56 56) u78 78),Z1212,Z1212⟩,⟨Z2077,(R Z5784 u56 56),Z2077,Z2077⟩,⟨(R u109 Z3139 109),(R (R (R Z7534 u30 30) u94 94) u116 116),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z471,Z4620,Z471,Z471⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z5309 u56 56),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u45 Z2300 45),(R Z6264 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z808,(R Z4920 u78 78),Z808,Z808⟩,⟨Z1770,(R (R Z5557 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z4120,Z189,Z189⟩,⟨Z1021,(R Z5052 u56 56),Z1021,Z1021⟩,⟨Z1982,Z5670,Z1982,Z1982⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7312 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z354,(R (R Z4414 u23 23) u87 87),Z354,Z354⟩,⟨(R Z1249 u87 87),(R (R Z5194 u23 23) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2094,(R Z5848 u56 56),Z2094,Z2094⟩,⟨(R Z3234 u64 64),(R (R Z7654 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z512,(R Z4720 u56 56),Z512,Z512⟩,⟨(R Z1490 u30 30),Z5351,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2323 109),(R (R Z6498 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4952 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R (R (R Z5577 u23 23) u56 56) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4184 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1090 u87 87),(R Z5093 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2008,Z5716,Z2008,Z2008⟩,⟨(R u128 Z2874 128),(R (R (R (R Z7368 u16 16) u30 30) u94 94) u122 122),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z386,Z4476,Z386,Z386⟩,⟨Z1304,Z5235,Z1304,Z1304⟩,⟨Z2177,Z5972,Z2177,Z2177⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R (R Z7777 u30 30) u94 94) u116 116),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4785 u23 23) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1575,(R (R Z5420 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2339 45),Z6618,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z4986,Z927,Z927⟩,⟨(R Z1885 u108 108),Z5608,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z4246,Z277,Z277⟩,⟨Z1124,(R Z5117 u78 78),Z1124,Z1124⟩,⟨Z2044,Z5756,Z2044,Z2044⟩,⟨Z2966,(R (R Z7455 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z402,Z4558,Z402,Z402⟩,⟨Z1378,Z5267,Z1378,Z1378⟩,⟨(R u43 Z2224 43),Z6138,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3352⟩,⟨⟨(R u45 Z628 45),Z4838,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1620 u87 87),(R (R (R Z5517 u23 23) u56 56) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2456 u64 64),(R Z6771 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z751,(R Z4900 u56 56),Z751,Z751⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5541 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z174,(R Z4052 u78 78),Z174,Z174⟩,⟨Z993,Z5027,Z993,Z993⟩,⟨Z1962,Z5652,Z1962,Z1962⟩,⟨Z2779,(R (R Z7239 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z331,(R (R Z4384 u23 23) u87 87),Z331,Z331⟩,⟨(R Z1222 u23 23),(R Z5166 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2081,Z5800,Z2081,Z2081⟩,⟨(R u109 Z3147 109),(R Z7552 u116 116),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z483,Z4648,Z483,Z483⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z5328 u23 23) u87 87),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2310 45),(R (R Z6316 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,Z4925,Z812,Z812⟩,⟨Z1775,(R (R (R Z5562 u23 23) u56 56) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z6934,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z193,(R (R (R Z4136 u23 23) u78 78) u87 87),Z193,Z193⟩,⟨(R u92 Z1029 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1986,Z5685,Z1986,Z1986⟩,⟨Z2818,(R Z7328 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z360,Z4424,Z360,Z360⟩,⟨Z1255,Z5202,Z1255,Z1255⟩,⟨Z2100,Z5856,Z2100,Z2100⟩,⟨(R u128 Z3239 128),(R (R (R Z7658 u30 30) u94 94) u122 122),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4743,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1506,Z5371,Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R (R Z6574 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4967 u23 23) u87 87),Z883,Z883⟩,⟨Z1849,(R (R (R Z5583 u23 23) u56 56) u87 87),Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R (R (R Z7007 u30 30) u94 94) u122 122),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z256,Z4205,Z256,Z256⟩,⟨Z1095,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2018,(R Z5734 u56 56),Z2018,Z2018⟩,⟨(R u128 Z2881 128),Z7403,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z390,Z4494,Z390,Z390⟩,⟨Z1315,Z5246,Z1315,Z1315⟩,⟨(R Z2203 u108 108),(R (R Z5994 u30 30) u94 94),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u128 Z3314 128),(R (R Z7783 u30 30) u94 94),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4814 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1582,(R (R Z5429 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2361 109),Z6713,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3560⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z932,Z4991,Z932,Z932⟩,⟨Z1890,(R Z5613 u56 56),Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R (R Z7137 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z4280,Z289,Z289⟩,⟨Z1131,(R Z5127 u78 78),Z1131,Z1131⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨(R u43 Z3011 43),(R (R (R Z7459 u30 30) u94 94) u122 122),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z406,Z4572,Z406,Z406⟩,⟨(R u92 Z1388 92),Z5283,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2235 107),Z6178,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3372⟩,⟨⟨(R u109 Z659 109),Z4857,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,(R (R Z5522 u23 23) u87 87),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z6781,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R (R (R Z4907 u23 23) u78 78) u87 87),Z758,Z758⟩,⟨Z1742,(R (R Z5545 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2518 113),Z6889,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z4072,Z179,Z179⟩,⟨Z1001,Z5041,Z1001,Z1001⟩,⟨Z1970,Z5656,Z1970,Z1970⟩,⟨Z2783,(R (R (R Z7263 u30 30) u94 94) u122 122),Z2783,Z2783⟩⟩,⟨⟨Z344,(R (R Z4397 u23 23) u87 87),Z344,Z344⟩,⟨(R Z1227 u56 56),(R Z5177 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2086,(R Z5819 u56 56),Z2086,Z2086⟩,⟨Z3158,(R (R Z7598 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z500,(R Z4680 u56 56),Z500,Z500⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5334 u23 23) u87 87),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2314 109),(R Z6382 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z826 u78 78),Z4932,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1781,(R (R Z5567 u23 23) u87 87),Z1781,Z1781⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R Z6950 u30 30) u94 94),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4144 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1063 u23 23),(R Z5075 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1990,Z5696,Z1990,Z1990⟩,⟨Z2830,(R Z7339 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z369,Z4448,Z369,Z369⟩,⟨Z1284,(R (R Z5223 u23 23) u87 87),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5865 u56 56),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7701 u30 30) u94 94),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4757 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),(R Z5378 u56 56),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2331 45),(R (R (R Z6582 u30 30) u94 94) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,(R (R Z4971 u23 23) u87 87),Z906,Z906⟩,⟨Z1858,Z5592,Z1858,Z1858⟩,⟨Z2681,(R Z7056 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z263,Z4216,Z263,Z263⟩,⟨Z1101,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1101,Z1101⟩,⟨Z2026,(R Z5743 u56 56),Z2026,Z2026⟩,⟨(R u49 Z2902 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z394,Z4512,Z394,Z394⟩,⟨(R (R Z1328 u28 28) u30 30),Z5250,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),(R Z6022 u122 122),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3321,(R (R Z7791 u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4819 u23 23) u87 87),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1591,Z5476,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6724,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3574⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,⟨(R Z958 u23 23),Z5001,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1924 109),Z5624,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R (R Z7141 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z1140,(R Z5138 u78 78),Z1140,Z1140⟩,⟨Z2054,Z5772,Z2054,Z2054⟩,⟨(R u45 Z3108 45),(R (R Z7503 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4584,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1412 u123 123),Z5291,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u43 Z2243 43),(R Z6214 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3382⟩,⟨⟨(R Z665 u78 78),Z4861,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5526 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z6794,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4879 u56 56),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1668 92),(R (R Z5532 u23 23) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2507 113),(R Z6824 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z162,(R (R Z3995 u23 23) u87 87),Z162,Z162⟩,⟨(R Z984 u87 87),Z5010,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,(R Z5639 u56 56),Z1943,Z1943⟩,⟨Z2763,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z309,(R (R Z4375 u23 23) u87 87),Z309,Z309⟩,⟨(R Z1146 u94 94),(R Z5147 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2067,Z5778,Z2067,Z2067⟩,⟨(R u45 Z3121 45),(R (R Z7531 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z460,Z4600,Z460,Z460⟩,⟨(R u92 Z1445 92),Z5302,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2251 43),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z774,(R Z4915 u78 78),Z774,Z774⟩,⟨Z1756,(R (R Z5552 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z6917 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z4104,Z186,Z186⟩,⟨(R u92 Z1017 92),(R Z5047 u56 56),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1979,Z5664,Z1979,Z1979⟩,⟨Z2801,(R (R Z7302 u16 16) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4407 u23 23) u56 56) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1246,(R Z5186 u78 78),Z1246,Z1246⟩,⟨Z2091,(R Z5834 u56 56),Z2091,Z2091⟩,⟨(R (R Z3209 u94 94) u122 122),(R (R (R Z7603 u30 30) u94 94) u122 122),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R Z508 u78 78),Z4708,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1483,Z5341,Z1483,Z1483⟩,⟨(R u109 Z2320 109),(R (R Z6460 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4939,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R (R (R Z5573 u23 23) u56 56) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z6976,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4168 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,(R (R Z5084 u56 56) u78 78),Z1077,Z1077⟩,⟨Z1995,Z5711,Z1995,Z1995⟩,⟨(R Z2839 u87 87),(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z383,Z4472,Z383,Z383⟩,⟨Z1299,(R (R (R Z5231 u23 23) u56 56) u87 87),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5958,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3298 128),(R (R Z7772 u30 30) u94 94),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4772,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨(R u45 Z2336 45),(R (R (R Z6594 u30 30) u94 94) u122 122),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R (R Z4977 u23 23) u87 87),Z922,Z922⟩,⟨Z1870,(R Z5604 u56 56),Z1870,Z1870⟩,⟨(R u49 Z2700 49),(R (R Z7066 u16 16) u122 122),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z271,Z4232,Z271,Z271⟩,⟨Z1111,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1111,Z1111⟩,⟨Z2038,Z5752,Z2038,Z2038⟩,⟨Z2956,Z7430,Z2956,Z2956⟩⟩,⟨⟨Z399,Z4548,Z399,Z399⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R u43 Z2218 43),(R Z6108 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3328⟩,⟨⟨(R u45 Z622 45),(R (R Z4825 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1614,(R (R Z5513 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R Z4894 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1678,(R (R Z5537 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2511 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,Z4032,Z167,Z167⟩,⟨Z989,Z5016,Z989,Z989⟩,⟨Z1955,Z5646,Z1955,Z1955⟩,⟨Z2774,(R (R Z7193 u30 30) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4381 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1213,(R Z5155 u78 78),Z1213,Z1213⟩,⟨Z2078,Z5788,Z2078,Z2078⟩,⟨(R u109 Z3141 109),(R (R Z7535 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5312,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2301 45),Z6302,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z4921,Z809,Z809⟩,⟨Z1771,(R (R Z5558 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R Z6926 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,(R Z4124 u78 78),Z190,Z190⟩,⟨(R u92 Z1023 92),(R Z5053 u56 56),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1983,Z5671,Z1983,Z1983⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7315 u16 16) u116 116),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z356,(R (R Z4416 u23 23) u87 87),Z356,Z356⟩,⟨(R Z1251 u87 87),Z5195,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2095,(R Z5849 u56 56),Z2095,Z2095⟩,⟨(R Z3235 u64 64),(R (R (R Z7655 u30 30) u94 94) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4732,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1491 u30 30),Z5353,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2324 109),(R (R Z6499 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4961,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z5579 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R Z7003 u30 30) u94 94),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4188 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),(R Z5094 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2012,Z5723,Z2012,Z2012⟩,⟨(R u128 Z2875 128),(R (R Z7372 u16 16) u116 116),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z387,Z4480,Z387,Z387⟩,⟨Z1305,Z5241,Z1305,Z1305⟩,⟨Z2178,Z5982,Z2178,Z2178⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7778 u30 30) u94 94),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4789,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1576,(R (R Z5421 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 Z2356 109),(R Z6622 u122 122),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z928,(R Z4987 u56 56),Z928,Z928⟩,⟨(R (R Z1887 u108 108) u116 116),Z5609,(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u113 Z2714 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z4248,Z283,Z283⟩,⟨Z1125,(R Z5122 u78 78),Z1125,Z1125⟩,⟨Z2046,Z5759,Z2046,Z2046⟩,⟨(R Z2967 u60 60),(R (R (R Z7456 u30 30) u94 94) u116 116),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z403,Z4560,Z403,Z403⟩,⟨(R Z1383 u28 28),Z5272,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),Z6142,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3353⟩,⟨⟨(R u45 Z631 45),Z4847,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1621,(R (R Z5519 u23 23) u87 87),Z1621,Z1621⟩,⟨(R Z2457 u16 16),(R Z6773 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z752,Z4903,Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5542 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z6854 u30 30) u94 94) u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z4056,Z176,Z176⟩,⟨Z995,Z5028,Z995,Z995⟩,⟨Z1964,Z5653,Z1964,Z1964⟩,⟨Z2780,(R (R Z7257 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z333,(R (R Z4388 u23 23) u87 87),Z333,Z333⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5167 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2082,Z5801,Z2082,Z2082⟩,⟨(R u109 Z3150 109),(R (R Z7569 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z488,Z4673,Z488,Z488⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5329 u23 23) u87 87),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2311 45),(R Z6330 u116 116),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z821,Z4928,Z821,Z821⟩,⟨Z1778,(R (R Z5564 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,(R Z4140 u78 78),Z194,Z194⟩,⟨(R u92 Z1032 92),(R Z5067 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1987,Z5686,Z1987,Z1987⟩,⟨Z2819,(R (R (R Z7334 u16 16) u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z363,Z4430,Z363,Z363⟩,⟨Z1278,Z5206,Z1278,Z1278⟩,⟨Z2101,(R Z5858 u56 56),Z2101,Z2101⟩,⟨(R u128 Z3241 128),(R Z7662 u116 116),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4749,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,Z5373,Z1507,Z1507⟩,⟨(R u109 Z2328 109),(R (R Z6576 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3517⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨Z894,(R (R Z4968 u23 23) u87 87),Z894,Z894⟩,⟨Z1850,(R (R Z5586 u23 23) u87 87),Z1850,Z1850⟩,⟨(R Z2652 u60 60),Z7024,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z258,Z4206,Z258,Z258⟩,⟨Z1096,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1096,Z1096⟩,⟨Z2020,Z5738,Z2020,Z2020⟩,⟨Z2882,Z7405,Z2882,Z2882⟩⟩,⟨⟨Z391,Z4496,Z391,Z391⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R (R Z2204 u108 108) u122 122),(R (R Z5996 u30 30) u94 94),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3317,(R (R Z7784 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4815 u23 23) u87 87),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1584,(R (R Z5430 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2363 109),(R Z6715 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3561⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨Z933,Z4996,Z933,Z933⟩,⟨(R u45 Z1892 45),Z5615,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z292,Z4284,Z292,Z292⟩,⟨Z1133,(R Z5128 u78 78),Z1133,Z1133⟩,⟨Z2050,Z5767,Z2050,Z2050⟩,⟨(R u43 Z3016 43),(R Z7463 u116 116),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4573 u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1389 92),Z5284,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2237 107),Z6186,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3373⟩,⟨⟨(R u109 Z660 109),Z4858,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5523 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u128 Z2477 128),(R (R Z6784 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z764,(R Z4908 u78 78),Z764,Z764⟩,⟨Z1743,(R (R Z5546 u23 23) u87 87),Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z4076,Z180,Z180⟩,⟨Z1002,Z5042,Z1002,Z1002⟩,⟨Z1972,Z5658,Z1972,Z1972⟩,⟨Z2784,(R Z7293 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4399 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1239,(R Z5178 u78 78),Z1239,Z1239⟩,⟨Z2087,(R Z5828 u56 56),Z2087,Z2087⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7599 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z501,Z4688,Z501,Z501⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5335 u23 23) u87 87),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u109 Z2315 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z827 u78 78),(R Z4933 u56 56),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,(R (R (R Z5568 u23 23) u56 56) u87 87),Z1782,Z1782⟩,⟨Z2575,Z6959,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R Z4148 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1064 u23 23),(R Z5076 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1991,Z5697,Z1991,Z1991⟩,⟨(R Z2835 u87 87),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z372,Z4452,Z372,Z372⟩,⟨Z1286,(R (R Z5224 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5868,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z3292 128),(R (R (R Z7703 u30 30) u94 94) u122 122),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4758 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),Z5396,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2332 45),(R (R (R Z6584 u30 30) u94 94) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,(R (R Z4972 u23 23) u87 87),Z907,Z907⟩,⟨Z1859,Z5593,Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z4220,Z267,Z267⟩,⟨Z1102,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1102,Z1102⟩,⟨Z2029,Z5745,Z2029,Z2029⟩,⟨(R u113 Z2937 113),Z7419,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z395,Z4516,Z395,Z395⟩,⟨(R u92 Z1335 92),Z5251,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2213 43),Z6034,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3322,(R (R (R Z7792 u30 30) u94 94) u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4820 u23 23) u87 87),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1598 u23 23),Z5494,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3575⟩⟩,⟨⟨⟨Z158,(R (R Z3918 u23 23) u87 87),Z158,Z158⟩,⟨(R Z959 u23 23),Z5003,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1925 109),Z5626,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,(R (R (R Z7143 u30 30) u94 94) u122 122),Z2742,Z2742⟩⟩,⟨⟨(R Z297 u78 78),Z4320,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1142 u94 94),(R Z5142 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2056,Z5773,Z2056,Z2056⟩,⟨(R u45 Z3113 45),Z7504,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u65 Z446 65),Z4586,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1440 92),(R Z5294 u56 56),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2244 43),Z6218,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3388⟩,⟨⟨Z689,Z4863,Z689,Z689⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5527 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z6797 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4882,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z5533 u23 23) u87 87),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u113 Z2508 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,(R (R Z3996 u23 23) u87 87),Z164,Z164⟩,⟨(R Z985 u87 87),Z5011,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1949,Z5642,Z1949,Z1949⟩,⟨Z2764,(R Z7180 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z315,(R (R Z4376 u23 23) u87 87),Z315,Z315⟩,⟨(R Z1147 u94 94),(R Z5149 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2072 u56 56),Z5781,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u109 Z3134 109),(R (R Z7532 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z462,Z4616,Z462,Z462⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5305,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2298 45),(R Z6261 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,(R Z4916 u78 78),Z775,Z775⟩,⟨Z1768,(R (R Z5554 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R Z6919 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,(R Z4108 u56 56),Z187,Z187⟩,⟨Z1018,Z5049,Z1018,Z1018⟩,⟨Z1980,Z5666,Z1980,Z1980⟩,⟨Z2804,(R Z7303 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4408 u23 23) u56 56) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1247,(R (R Z5188 u56 56) u78 78),Z1247,Z1247⟩,⟨Z2092,Z5837,Z2092,Z2092⟩,⟨Z3211,(R (R Z7652 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z510 u78 78),(R Z4716 u56 56),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1484,Z5342,Z1484,Z1484⟩,⟨(R u109 Z2321 109),(R Z6474 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5575 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z6978,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4172 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1078,(R Z5087 u78 78),Z1078,Z1078⟩,⟨Z1996,Z5712,Z1996,Z1996⟩,⟨(R u128 Z2868 128),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z384,Z4473,Z384,Z384⟩,⟨Z1301,(R (R Z5233 u23 23) u87 87),Z1301,Z1301⟩,⟨Z2155,Z5962,Z2155,Z2155⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R (R Z7774 u30 30) u94 94) u122 122),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4782,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,(R (R Z5418 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R (R (R Z6596 u30 30) u94 94) u122 122),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,(R (R Z4978 u23 23) u87 87),Z923,Z923⟩,⟨Z1876,Z5606,Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z273,Z4236,Z273,Z273⟩,⟨Z1114,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1114,Z1114⟩,⟨Z2041,Z5753,Z2041,Z2041⟩,⟨Z2963,(R (R Z7435 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z400,Z4556,Z400,Z400⟩,⟨Z1371,Z5258,Z1371,Z1371⟩,⟨(R u43 Z2221 43),Z6110,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3339⟩,⟨⟨(R u45 Z625 45),Z4836,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1617,(R (R Z5515 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4897,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5538 u23 23) u56 56) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R (R (R Z6851 u30 30) u94 94) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z4046,Z172,Z172⟩,⟨Z990,(R Z5017 u56 56),Z990,Z990⟩,⟨Z1956,(R Z5648 u56 56),Z1956,Z1956⟩,⟨Z2775,(R (R Z7218 u30 30) u94 94),Z2775,Z2775⟩⟩,⟨⟨Z328,(R (R Z4382 u23 23) u87 87),Z328,Z328⟩,⟨Z1215,(R Z5156 u78 78),Z1215,Z1215⟩,⟨Z2079,(R Z5792 u56 56),Z2079,Z2079⟩,⟨(R u109 Z3143 109),(R (R Z7536 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z475,Z4632,Z475,Z475⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5313 u23 23) u87 87),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2307 45),Z6304,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R (R Z4923 u23 23) u87 87),Z810,Z810⟩,⟨Z1772,(R (R Z5560 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R Z6928 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,(R (R (R Z4133 u23 23) u78 78) u87 87),Z191,Z191⟩,⟨(R u92 Z1026 92),Z5056,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1984,Z5679,Z1984,Z1984⟩,⟨Z2815,(R Z7320 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z357,(R (R Z4418 u23 23) u87 87),Z357,Z357⟩,⟨(R Z1252 u87 87),Z5196,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2097,(R Z5853 u56 56),Z2097,Z2097⟩,⟨(R Z3236 u64 64),(R (R Z7656 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4734,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1492,Z5361,Z1492,Z1492⟩,⟨(R u109 Z2325 109),(R (R Z6500 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4965,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z5580 u23 23) u87 87),Z1833,Z1833⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7004 u30 30) u94 94) u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z244,(R (R Z4200 u23 23) u87 87),Z244,Z244⟩,⟨Z1093,(R Z5097 u78 78),Z1093,Z1093⟩,⟨Z2015,Z5730,Z2015,Z2015⟩,⟨Z2876,Z7399,Z2876,Z2876⟩⟩,⟨⟨Z388,Z4484,Z388,Z388⟩,⟨Z1306,Z5242,Z1306,Z1306⟩,⟨Z2199,Z5984,Z2199,Z2199⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7779 u30 30) u94 94),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4792,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1578,(R (R Z5426 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2357 109),(R Z6678 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,Z4989,Z930,Z930⟩,⟨(R (R Z1888 u108 108) u116 116),Z5611,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u113 Z2718 113),Z7112,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z4252,Z285,Z285⟩,⟨Z1127,(R Z5125 u78 78),Z1127,Z1127⟩,⟨Z2047,Z5760,Z2047,Z2047⟩,⟨(R Z2968 u60 60),(R (R Z7457 u30 30) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z404,Z4566,Z404,Z404⟩,⟨(R Z1385 u28 28),Z5276,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2232 107),Z6148,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3357⟩,⟨⟨(R u45 Z634 45),Z4848,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1622 u87 87),(R (R Z5520 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6774 u16 16) u116 116),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z753,(R Z4905 u78 78),Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5543 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6869 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z177,(R (R Z4067 u23 23) u87 87),Z177,Z177⟩,⟨Z996,Z5034,Z996,Z996⟩,⟨Z1965,Z5654,Z1965,Z1965⟩,⟨Z2781,(R (R Z7259 u30 30) u94 94),Z2781,Z2781⟩⟩,⟨⟨Z335,(R (R Z4392 u23 23) u87 87),Z335,Z335⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5171 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2084,Z5809,Z2084,Z2084⟩,⟨(R u109 Z3151 109),Z7574,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z489,Z4675,Z489,Z489⟩,⟨(R u92 Z1456 92),(R (R Z5330 u23 23) u87 87),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2312 45),(R Z6332 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z824 u78 78),Z4929,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1779,(R (R Z5565 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z6939,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4141 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u116 116),(R Z5072 u78 78),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1988,Z5692,Z1988,Z1988⟩,⟨Z2821,(R Z7335 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z365,Z4432,Z365,Z365⟩,⟨Z1279,(R (R Z5208 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2102,(R Z5859 u56 56),Z2102,Z2102⟩,⟨(R u128 Z3246 128),(R Z7673 u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4750,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,Z5374,Z1509,Z1509⟩,⟨Z2329,(R (R Z6577 u30 30) u94 94),Z2329,Z2329⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨Z904,(R (R Z4969 u23 23) u87 87),Z904,Z904⟩,⟨Z1853,Z5587,Z1853,Z1853⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7037 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z261,Z4207,Z261,Z261⟩,⟨Z1098,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1098,Z1098⟩,⟨Z2021,(R Z5739 u56 56),Z2021,Z2021⟩,⟨(R u128 Z2886 128),(R Z7406 u116 116),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z392,Z4508,Z392,Z392⟩,⟨Z1317,Z5248,Z1317,Z1317⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z6010 u116 116),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3318,(R (R (R Z7787 u30 30) u94 94) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4816 u23 23) u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1585,Z5432,Z1585,Z1585⟩,⟨(R Z2381 u78 78),Z6719,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3564⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨Z934,Z4997,Z934,Z934⟩,⟨(R u45 Z1904 45),Z5619,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4312,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,(R Z5136 u78 78),Z1134,Z1134⟩,⟨Z2051,Z5768,Z2051,Z2051⟩,⟨(R u43 Z3018 43),(R Z7474 u116 116),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4574 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1391 92),(R Z5288 u56 56),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2239 107),(R (R Z6198 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3375⟩,⟨⟨(R u109 Z663 109),Z4859,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5524 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2481 128),Z6786,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,(R Z4911 u78 78),Z767,Z767⟩,⟨Z1744,(R (R (R Z5547 u23 23) u56 56) u87 87),Z1744,Z1744⟩,⟨Z2522,Z6895,Z2522,Z2522⟩⟩,⟨⟨Z182,Z4084,Z182,Z182⟩,⟨Z1005,(R Z5043 u56 56),Z1005,Z1005⟩,⟨Z1973,Z5661,Z1973,Z1973⟩,⟨Z2785,(R Z7295 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z348,(R (R Z4400 u23 23) u87 87),Z348,Z348⟩,⟨Z1240,(R (R Z5179 u56 56) u78 78),Z1240,Z1240⟩,⟨Z2088,Z5830,Z2088,Z2088⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7600 u30 30) u94 94) u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z505,Z4692,Z505,Z505⟩,⟨(R u92 Z1460 92),(R (R (R Z5336 u23 23) u56 56) u87 87),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u109 Z2316 109),(R (R Z6416 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z828,Z4935,Z828,Z828⟩,⟨Z1784,(R (R Z5570 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4152 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1065 u23 23),(R Z5078 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1992,Z5700,Z1992,Z1992⟩,⟨(R Z2836 u87 87),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z380,Z4464,Z380,Z380⟩,⟨Z1287,(R (R Z5225 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5871 u56 56),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7769 u30 30) u94 94),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4761 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),Z5398,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z6586 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,(R (R Z4973 u23 23) u87 87),Z908,Z908⟩,⟨Z1862,Z5596,Z1862,Z1862⟩,⟨(R u49 Z2687 49),(R Z7060 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z268,Z4224,Z268,Z268⟩,⟨Z1105,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨Z2032,Z5746,Z2032,Z2032⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z7425 u30 30) u94 94),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z396,Z4524,Z396,Z396⟩,⟨(R u92 Z1336 92),Z5252,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2214 43),(R (R Z6066 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3324⟩,⟨⟨(R u92 Z608 92),(R (R Z4821 u23 23) u87 87),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1601,(R (R Z5509 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6736,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3579⟩⟩,⟨⟨⟨Z159,Z3976,Z159,Z159⟩,⟨Z970,Z5004,Z970,Z970⟩,⟨(R u109 Z1930 109),Z5627,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2752,Z7152,Z2752,Z2752⟩⟩,⟨⟨(R Z298 u78 78),Z4366,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1143 u94 94),(R Z5143 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2058,Z5774,Z2058,Z2058⟩,⟨(R u45 Z3115 45),Z7506,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z449 65),Z4588,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1441 92),Z5298,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2246 43),(R Z6226 u122 122),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3390⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4864 u56 56),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u92 Z1657 92),(R (R (R Z5528 u23 23) u56 56) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2496 49),(R Z6801 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30043 ok30043)
