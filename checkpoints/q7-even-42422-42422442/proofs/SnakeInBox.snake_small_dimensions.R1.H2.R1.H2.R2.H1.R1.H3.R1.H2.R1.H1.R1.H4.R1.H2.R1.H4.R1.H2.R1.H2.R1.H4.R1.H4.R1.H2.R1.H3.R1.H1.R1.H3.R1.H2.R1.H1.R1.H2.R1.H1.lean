import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 128655344099466) (lf 2097363) (lf 128655344099466) (lf 128655344099466)) (lf 8707800064226900869260) (lf 132507192058063)) (node (node (lf 13624254603) (lf 138552156323916) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 8707655913298387664908) (lf 29140480991253) (lf 29140480991253)) (lf 778263) (lf 134705544077493)) (node (node (lf 10330428896601853558792) (lf 8855301938875533361192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 1044931881311469616) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353237) (lf 141304359002305)) (node (node (lf 125356406538405) (lf 123158724870216) (lf 125356406538405) (lf 125356406538405)) (node (lf 1026937276964839556) (lf 114360618450986) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16577847527) (lf 3359035))) (node (node (node (lf 2483200005) (lf 113259898847256) (lf 2483200005) (lf 2483200005)) (node (lf 11879637135) (lf 8560027915313891016712) (lf 11879637135) (lf 11879637135)) (lf 8781650092016033906830) (lf 62129722695761)) (node (node (lf 1215988393071165446) (lf 7084261376612771282968) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 101716973625493) (lf 1153035863212032012) (lf 101716973625493) (lf 101716973625493)) (lf 2023575) (lf 8389615675)) (node (node (lf 7969822190145161576596) (lf 123156577386536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575583) (lf 140750643003460) (lf 12953575583) (lf 12953575583)) (lf 141302345474257) (lf 3252619)) (node (node (lf 15503515783) (lf 138554572243056) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485861384) (lf 8560226095687728234544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789388489) (lf 3342661))) (node (node (node (lf 2617319431) (lf 139649252048936) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731369638) (lf 17180983304) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 123709085573321) (lf 132507057856689)) (node (node (lf 3556941843) (lf 116558433779736) (lf 3556941843) (lf 3556941843)) (node (lf 1107989973884518550) (lf 7231862348601457147924) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1007709) (lf 1711436586065690716)) (node (node (lf 156136825372692) (lf 131953475846196) (lf 156136825372692) (lf 156136825372692)) (node (lf 175926223028272) (lf 8560081973902582349860) (lf 175926223028272) (lf 175926223028272)) (lf 1925351) (lf 3408153)) (node (node (lf 57728185999397) (lf 1728672) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 134152767569976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 3391835))) (node (node (node (lf 110512261111943) (lf 113262583201856) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 6272631652368769122316) (lf 1466419) (lf 1466419)) (lf 1744981) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 9298023791147809767454) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973658265) (lf 792723705108496420) (lf 101716973658265) (lf 101716973658265)) (lf 2056395) (lf 14093884496544902529118)) (node (node (lf 123705863954585) (lf 8855337980866691924032) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027619828400288) (lf 96768163708966) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16443580645) (lf 3227943)) (node (node (lf 101716168319113) (lf 140751649767472) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 130857453863016) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823949) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 2885984269) (lf 76974940848136) (lf 2885984269) (lf 2885984269)) (lf 1695823) (lf 17114718443)) (node (node (lf 13624500363) (lf 1687630) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 101164465455116) (lf 64325255864357) (lf 64325255864357)) (lf 1827033) (lf 1103514964915290292)) (node (node (lf 88520954929301) (lf 8265042157312772997160) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 1044936279357980728) (lf 1564735) (lf 1564735)) (lf 1040479) (lf 141304224686305)) (node (node (lf 161630893957126) (lf 123158993305676) (lf 161630893957126) (lf 161630893957126)) (node (lf 15503794375) (lf 17181261866) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 3277119))) (node (node (node (lf 10000343173) (lf 123155906297886) (lf 10000343173) (lf 10000343173)) (node (lf 16040468623) (lf 91268592222216) (lf 16040468623) (lf 16040468623)) (lf 62127843434573) (lf 13577312605488510992464)) (node (node (lf 10671480967) (lf 7379454317788934766616) (lf 10671480967) (lf 10671480967)) (node (lf 828761849185206420) (lf 1153052355886694412) (lf 828761849185206420) (lf 828761849185206420)) (lf 5973385289) (lf 16980599019)) (node (node (lf 1269787) (lf 139649252048936) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1071986464424575084) (lf 1564859) (lf 1564859)) (lf 141302345375905) (lf 3178761)) (node (node (lf 22542605918217) (lf 950356287794053132) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 8707908134668730171440) (lf 128106595147913) (lf 128106595147913)) (lf 1080992019110461640) (lf 3457357))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176328683662) (lf 78074720927756) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 3556941829) (lf 139648178307096) (lf 3556941829) (lf 3556941829)) (node (lf 31339638497305) (lf 96766955749396) (lf 31339638497305) (lf 31339638497305)) (lf 1007643) (lf 141304224768237)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 97867541135396) (lf 106115691323553) (lf 106115691323553)) (lf 1876069) (lf 3440925)) (node (node (lf 57727649128457) (lf 17181696160) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 134153170223166) (lf 15772262603) (lf 15772262603)) (lf 16040943787) (lf 3408225))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (node (lf 12148170899) (lf 8707601870102859120652) (lf 12148170899) (lf 12148170899)) (lf 134704738771093) (lf 68727329169461)) (node (node (lf 2080579607) (lf 8265096195010743402526) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 1044925284241702948) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6510321749) (lf 141304358985975)) (node (node (lf 123156108132504) (lf 9298086860234290741312) (lf 123156108132504) (lf 123156108132504)) (node (lf 11953940565910847266820) (lf 8560118003799113007142) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906676933) (lf 3162411)) (node (node (lf 128105521225897) (lf 14161576004) (lf 128105521225897) (lf 128105521225897)) (node (lf 130305886871693) (lf 17181802604) (lf 130305886871693) (lf 130305886871693)) (lf 1080994218402152652) (lf 3244399)))) (node (node (node (node (lf 80273610948740) (lf 3383707) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315267621) (lf 792721504474628104) (lf 7315267621) (lf 7315267621)) (lf 100949364644900102929465358) (lf 9372026984762366017742)) (node (node (lf 5167489035) (lf 131956428636256) (lf 5167489035) (lf 5167489035)) (node (lf 11363716797751741530132) (lf 127552744914956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1728711) (lf 8523800679)) (node (node (lf 101715631349909) (lf 112161460944936) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705567) (lf 13154648132) (lf 69823216705567) (lf 69823216705567)) (lf 2089183) (lf 1157564759124345056)) (node (node (lf 161635054706694) (lf 8855392031758801862734) (lf 161635054706694) (lf 161635054706694)) (node (lf 1035941177416278150) (lf 104465416306736) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13282160193960349040712) (lf 3440961))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (node (lf 12819193999) (lf 8560081958509419560968) (lf 12819193999) (lf 12819193999)) (lf 53331750395977) (lf 132507192107217)) (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296204436) (lf 8707655914397899292686) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 5973286937) (lf 17114816699)) (node (node (lf 10671579283) (lf 7600959377255090946100) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 91270471270436) (lf 140200551866527) (lf 140200551866527)) (lf 9445746397716005126304) (lf 3326217)) (node (node (lf 57727649128487) (lf 14161133582) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 1153022671622438962) (lf 128106595131529) (lf 128106595131529)) (lf 1080992019110232232) (lf 3490127))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (node (lf 7583834161) (lf 81373255860236) (lf 7583834161) (lf 7583834161)) (lf 1080978823360118984) (lf 9445818464107210014928)) (node (node (lf 117108257235091) (lf 9297915704756752678942) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 101165002326036) (lf 12953526453) (lf 12953526453)) (lf 1810635) (lf 139104664527069)) (node (node (lf 10551960982613777367054) (lf 112162668904506) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197695665) (lf 1153022670682914852) (lf 141300197695665) (lf 141300197695665)) (lf 7047258149) (lf 3359007)) (node (node (lf 92919941079177) (lf 14966636582) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576194228362) (lf 129755526299716) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 123158724870216) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550824083) (lf 1153012773467504652) (lf 12550824083) (lf 12550824083)) (lf 8117540287063797563540) (lf 112434676543674628493180980)) (node (node (lf 1253527) (lf 138549069316126) (lf 1253527) (lf 1253527)) (node (lf 105015911276699) (lf 828753601639153702) (lf 105015911276699) (lf 105015911276699)) (lf 761941) (lf 140204578889967)) (node (node (lf 123158188531864) (lf 138551351017536) (lf 123158188531864) (lf 123158188531864)) (node (lf 125908377215173) (lf 17181229094) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3309873)) (node (node (lf 8560118009301034123428) (lf 15570985064) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301325) (lf 8707800059272789360708) (lf 121510062301325) (lf 121510062301325)) (lf 1957999) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 12819243179) (lf 140748226887688) (lf 12819243179) (lf 12819243179)) (lf 8781650092566125297862) (lf 62129856946225)) (node (node (lf 13691363466) (lf 1966192) (lf 13691363466) (lf 13691363466)) (node (lf 134702591025331) (lf 17181016076) (lf 134702591025331) (lf 134702591025331)) (lf 2023647) (lf 2089207)) (node (node (lf 119307817394313) (lf 8265096200508301541416) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575611) (lf 15973220462) (lf 12953575611) (lf 12953575611)) (lf 12986944728738600517712) (lf 1157563658807279808)) (node (node (lf 11342766215) (lf 138552693194836) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 129754184122416) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960214593576) (lf 3178821))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (node (lf 16040583335) (lf 114358336749576) (lf 16040583335) (lf 16040583335)) (lf 12396716465226540220488) (lf 141303419363505)) (node (node (lf 12013756563) (lf 8265042148516679974936) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270054) (lf 10738630676) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15101272265) (lf 2072701)) (node (node (lf 12550627467) (lf 116560312827956) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 8707628904894762926116) (lf 17114325151) (lf 17114325151)) (lf 1594336947366314084) (lf 3326223)) (node (node (lf 31339370061861) (lf 14161182740) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 104465953177656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449960491) (lf 3424597))) (node (node (node (lf 9740205152082650513412) (lf 1523770) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174686377) (lf 882793497290637324) (lf 16174686377) (lf 16174686377)) (lf 696403) (lf 9445818464106941382832)) (node (node (lf 117110136316053) (lf 7527136360068471586846) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 134150351650836) (lf 12953526425) (lf 12953526425)) (lf 1826971) (lf 1153060609606910172)) (node (node (lf 8191210140627843104910) (lf 123157785346106) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620231119024) (lf 129753378816036) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7852564549) (lf 3178789)) (node (node (lf 128105521160359) (lf 1071979318270083114) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 130855843250256) (lf 59928820162573) (lf 59928820162573)) (lf 139104396091627) (lf 3309923))) (node (node (node (lf 2885804043) (lf 113263388508236) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 8707628891700623392780) (lf 1482805) (lf 1482805)) (lf 729159) (lf 134706483601589)) (node (node (lf 1302679) (lf 9297969753449839362088) (lf 1302679) (lf 1302679)) (node (lf 102816351084699) (lf 140748629737510) (lf 102816351084699) (lf 102816351084699)) (lf 15101305045) (lf 9445881518900173848766)) (node (node (lf 99517145063557) (lf 112163608428616) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1153018273038991402) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463) (lf 3391797)) (node (node (lf 1400875) (lf 15973638254) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 8781713156148537688168) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735787) (lf 3309941))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375485) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288686629) (lf 2097375) (lf 3288686629) (lf 3288686629)) (lf 8707854109071898132620) (lf 16175194343)) (node (node (lf 10403045515) (lf 139651667968076) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 8781442889593360089100) (lf 64324987412517) (lf 64324987412517)) (lf 974919) (lf 1135041812513980628)) (node (node (lf 10330573011789929414664) (lf 105564391079976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 140749300826160) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980353229) (lf 141304358904033)) (node (node (lf 125355601207428) (lf 131954818023496) (lf 125355601207428) (lf 125355601207428)) (node (lf 1630279) (lf 127554758180906) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3391803))) (node (node (node (lf 4630683653) (lf 131951596797976) (lf 4630683653) (lf 4630683653)) (node (lf 16040468647) (lf 8707601867903835865096) (lf 16040468647) (lf 16040468647)) (lf 1712209) (lf 62129722695729)) (node (node (lf 1216014781350232070) (lf 7822131139562495524888) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 134702591025317) (lf 1153049057351761932) (lf 134702591025317) (lf 134702591025317)) (lf 9076798002143725928598) (lf 8523833403)) (node (node (lf 7969822186296669536392) (lf 131952670539816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 1062977066146562152) (lf 17114341567) (lf 17114341567)) (lf 141302345474209) (lf 3293443)) (node (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 8707800048277673082928) (lf 128106595147973) (lf 128106595147973)) (lf 132506789388457) (lf 3424585))) (node (node (node (lf 2617368583) (lf 105565196386356) (lf 2617368583) (lf 2617368583)) (node (lf 1071953479747289230) (lf 1153029265873731592) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 132505178595529) (lf 141303419347153)) (node (node (lf 3556974613) (lf 123155503644696) (lf 3556974613) (lf 3556974613)) (node (lf 1515577) (lf 1153011674492731412) (lf 1515577) (lf 1515577)) (lf 761883) (lf 14020088513050675347548)) (node (node (lf 156136825372684) (lf 138550545711156) (lf 156136825372684) (lf 156136825372684)) (node (lf 175926222979120) (lf 8707655926492527198244) (lf 175926222979120) (lf 175926222979120)) (lf 1990887) (lf 3424537)) (node (node (lf 57727112224777) (lf 1826976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 17181376568) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3490139))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (node (lf 1378164162030895155) (lf 6493992581253686394892) (lf 1378164162030895155) (lf 1378164162030895155)) (lf 64327135043605) (lf 16846315699)) (node (node (lf 954862087049461892) (lf 109961766567966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864792845361676440) (lf 828752502127525924) (lf 864792845361676440) (lf 864792845361676440)) (lf 1663131) (lf 14093884496544902398014)) (node (node (lf 123708011454623) (lf 7600977398250670227520) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8560081975002093977638) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3260711)) (node (node (lf 128105521160357) (lf 14161428530) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 17181769832) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091597) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 7315218469) (lf 81372987424776) (lf 7315218469) (lf 7315218469)) (lf 61028331806735) (lf 17114718439)) (node (node (lf 7453250302387237781643) (lf 138552290541646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 104463000387596) (lf 64325255864341) (lf 64325255864341)) (lf 1777863) (lf 9298262528114529304756)) (node (node (lf 88520954929289) (lf 8855337967672552390696) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244511) (lf 1062950677867495480) (lf 35738356244511) (lf 35738356244511)) (lf 778271) (lf 141304224686273)) (node (node (lf 161635054714919) (lf 131955086458956) (lf 161635054714919) (lf 161635054714919)) (node (lf 13490512007) (lf 97868346441776) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902) (lf 3350935))) (node (node (node (lf 11074084997) (lf 1294366) (lf 11074084997) (lf 11074084997)) (node (lf 12819194023) (lf 8560036922513145774088) (lf 12819194023) (lf 12819194023)) (lf 53331750412361) (lf 13577312605488510795824)) (node (node (lf 13892706439) (lf 8264898033328603856920) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319140) (lf 1153055654421626892) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 5973385241) (lf 16980598971)) (node (node (lf 253979) (lf 102266661453876) (lf 253979) (lf 253979)) (node (lf 12819325087) (lf 140753327358060) (lf 12819325087) (lf 12819325087)) (lf 9445746397716005191888) (lf 3211529)) (node (node (lf 57727112241189) (lf 14161117196) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 8781695110963702595632) (lf 128107132035269) (lf 128107132035269)) (lf 1080992019110461608) (lf 3359055))) (node (node (node (lf 10134610055) (lf 131953475846196) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 1152999579327774732) (lf 1450033) (lf 1450033)) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 5704687637) (lf 6862945487022662680606) (lf 5704687637) (lf 5704687637)) (node (lf 35737953443865) (lf 8707655917696434176020) (lf 35737953443865) (lf 35737953443865)) (lf 104576584825608356753915930) (lf 139105067245805)) (node (node (lf 10551960965571011592206) (lf 9298023806540972556346) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 1153019372147982372) (lf 141300197744817) (lf 141300197744817)) (lf 7315726437) (lf 3473693)) (node (node (lf 57728185999369) (lf 14161313828) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 17181425726) (lf 13758980235) (lf 13758980235)) (lf 16846250155) (lf 3440993))) (node (node (node (lf 756688309476966532) (lf 139650862661696) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16308936883) (lf 1153011673955860492) (lf 16308936883) (lf 16308936883)) (lf 134705007206549) (lf 13724936101522781798452)) (node (node (lf 2080563207) (lf 116558836432926) (lf 2080563207) (lf 2080563207)) (node (lf 11585104751532957843482) (lf 1062939682751217700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 6510321741) (lf 141304358985967)) (node (node (lf 1008911880453079192) (lf 8855446067257749012544) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940565911115702276) (lf 1153022670817132582) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15906676901) (lf 3195179)) (node (node (lf 128104984289417) (lf 14966882372) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 134156391448686) (lf 130306155323589) (lf 130306155323589)) (lf 1135039063399416012) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 7315267597) (lf 10738532360) (lf 7315267597) (lf 7315267597)) (lf 100949364644900102929432590) (lf 1974385)) (node (node (lf 630797) (lf 1835104) (lf 630797) (lf 630797)) (node (lf 11363716797751741415444) (lf 129751768203276) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 2023635) (lf 17114783987)) (node (node (lf 119307817394325) (lf 9298077839840896450600) (lf 119307817394325) (lf 119307817394325)) (node (lf 1432213955031851066) (lf 13959954512) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 1826975) (lf 1157564759124345024)) (node (node (lf 1384615) (lf 123159127523406) (lf 1384615) (lf 1384615)) (node (lf 1646665) (lf 107763951239216) (lf 1646665) (lf 1646665)) (lf 13282160193960349040680) (lf 3506497))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (node (lf 16040583339) (lf 101164197019656) (lf 16040583339) (lf 16040583339)) (lf 62127843418185) (lf 132507192107185)) (node (node (lf 10134659219) (lf 7822257240352062128152) (lf 10134659219) (lf 10134659219)) (node (lf 12819308723) (lf 129751902421006) (lf 12819308723) (lf 12819308723)) (lf 15101272277) (lf 16846315707)) (node (node (lf 10671579275) (lf 8265042163909842763828) (lf 10671579275) (lf 10671579275)) (node (lf 1564831) (lf 8560036937906308562980) (lf 1564831) (lf 1564831)) (lf 843877) (lf 3162383)) (node (node (lf 31338833174537) (lf 14966439950) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 129754318340146) (lf 128107668971721) (lf 128107668971721)) (lf 1080992018976014504) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446953) (lf 7231790286609372577804) (lf 62126769446953) (lf 62126769446953)) (lf 1080987069898670284) (lf 9445818464107210014896)) (node (node (lf 117110136283283) (lf 9371702681051725103134) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 1153022669609173012) (lf 12416622761) (lf 12416622761)) (lf 2056413) (lf 9445872513900345131228)) (node (node (lf 88521357615247) (lf 9371864826031473524794) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197695649) (lf 107763145932836) (lf 141300197695649) (lf 141300197695649)) (lf 7852630117) (lf 3408159)) (node (node (lf 128104447402149) (lf 14161362986) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 17181474884) (lf 1679437) (lf 1679437)) (lf 8389533805) (lf 3539297))) (node (node (node (lf 900812294652502148) (lf 131954818023496) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16308986035) (lf 6494019602851450667020) (lf 16308986035) (lf 16308986035)) (lf 9003002018649834406036) (lf 13724936101521842143284)) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610995) (lf 11141382182) (lf 138001528610995) (lf 138001528610995)) (lf 8389369933) (lf 9445881521099734106334)) (node (node (lf 1351717) (lf 9372081002112122585152) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1153029267886997542) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3162419)) (node (node (lf 8560081976655523119240) (lf 15571083368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323533) (lf 8707908152260916215888) (lf 130306155323533) (lf 130306155323533)) (lf 69826572574799) (lf 3506545)))) (node (node (node (node (lf 1409392645) (lf 105563317338136) (lf 1409392645) (lf 1409392645)) (node (lf 11879669903) (lf 6125057697579801018376) (lf 11879669903) (lf 11879669903)) (lf 8191291231262545068174) (lf 62129856913489)) (node (node (lf 112159649513604) (lf 138554572243056) (lf 112159649513604) (lf 112159649513604)) (node (lf 99517816152213) (lf 1153025967607234572) (lf 99517816152213) (lf 99517816152213)) (lf 1826967) (lf 2023655)) (node (node (lf 119309428072601) (lf 8855392010868080934952) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405471) (lf 16375873652) (lf 106115691405471) (lf 106115691405471)) (lf 1585320401457348696) (lf 3162371)) (node (node (lf 15503532199) (lf 131956428636256) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874249) (lf 130853695766576) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040386703) (lf 127552476479496) (lf 16040386703) (lf 16040386703)) (lf 114912858317001) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270038) (lf 1044923084413141012) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 15101272217) (lf 14020088513050675347548)) (node (node (lf 837756402512576650) (lf 123157382692916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 6789194542823244169252) (lf 1581121) (lf 1581121)) (lf 1892581) (lf 3277077)) (node (node (lf 26940786647049) (lf 14966489108) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 114361557975096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7181262891) (lf 3490133))) (node (node (node (lf 9740205152083657170950) (lf 139650460008506) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174817457) (lf 1044923083876270092) (lf 16174817457) (lf 16174817457)) (lf 1745107) (lf 7852679219)) (node (node (lf 117110136283269) (lf 7600923336363444011038) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416524441) (lf 17181081620) (lf 12416524441) (lf 12416524441)) (lf 1728715) (lf 1139548161054703836)) (node (node (lf 8191210140627843072142) (lf 9298239979323086733370) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231119008) (lf 134151425392676) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7852564517) (lf 3260709)) (node (node (lf 101716705222821) (lf 140752455024682) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928551661581) (lf 134154378182736) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101) (lf 3178857))) (node (node (node (lf 9597722763) (lf 123158993305676) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 1153014972490792972) (lf 31339638579237) (lf 31339638579237)) (lf 974937) (lf 139104664461525)) (node (node (lf 1237127) (lf 7084387486198430908456) (lf 1237127) (lf 1237127)) (node (lf 138001260109995) (lf 11409817642) (lf 138001260109995) (lf 138001260109995)) (lf 15101305037) (lf 9408965512754617893054)) (node (node (lf 125906229469349) (lf 7822347338732888768584) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182341) (lf 101166478721066) (lf 125908377182341) (lf 125908377182341)) (lf 16577798375) (lf 3424565)) (node (node (lf 1342130966965346314) (lf 15973736558) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 130306960629901) (lf 132507192090831) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 3288686605) (lf 140750239719486) (lf 3288686605) (lf 3288686605)) (lf 8707854107422429315212) (lf 17114734831)) (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 1153018271025725452) (lf 64324987412501) (lf 64324987412501)) (lf 974871) (lf 1135041812513980596)) (node (node (lf 10330573028832560988180) (lf 9371810772940340330536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 11946688562) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 794719) (lf 141304358904001)) (node (node (lf 1026919682362613892) (lf 8855365009061525962828) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302198343) (lf 129753781469226) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3506491))) (node (node (node (lf 4630814725) (lf 1245208) (lf 4630814725) (lf 4630814725)) (node (lf 12819243151) (lf 6494001586253917896712) (lf 12819243151) (lf 12819243151)) (lf 44535523156041) (lf 62129722499121)) (node (node (lf 1216014782356905990) (lf 86871619387416) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702591025301) (lf 9003074034455920082956) (lf 134702591025301) (lf 134702591025301)) (lf 1777753) (lf 17114833147)) (node (node (lf 7969822190145161576584) (lf 9298239969427482083368) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 1071984265401319528) (lf 12953575583) (lf 12953575583)) (lf 141302345441489) (lf 3318163)) (node (node (lf 26940786663461) (lf 14161084424) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 8781587024572645507120) (lf 110514274869385) (lf 110514274869385)) (lf 128108474212521) (lf 3375437))) (node (node (node (lf 9597689991) (lf 112162266251316) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731369614) (lf 1153052355618258952) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 132506252353743) (lf 141303419347121)) (node (node (lf 5704458261) (lf 131951596797976) (lf 5704458261) (lf 5704458261)) (node (lf 35737953542185) (lf 1153012774004375572) (lf 35737953542185) (lf 35737953542185)) (lf 1007691) (lf 1711436585663037532)) (node (node (lf 1279072873453092876) (lf 139650057355316) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691389089) (lf 8781442902787499622436) (lf 106115691389089) (lf 106115691389089)) (lf 1990891) (lf 3375389)) (node (node (lf 31339370061833) (lf 116011631378500) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 114361960628286) (lf 5302231115) (lf 5302231115)) (lf 16846282987) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 131954281152576) (lf 110511187370117) (lf 110511187370117)) (node (lf 1378164161628233746) (lf 90169349013516) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 102762089264516544363790356) (lf 9224480056519836713138)) (node (node (lf 954862087250813060) (lf 112160789856286) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 11007164452) (lf 1531963) (lf 1531963)) (lf 2056347) (lf 14093884496544365527102)) (node (node (lf 123708011454617) (lf 9371864829330008408128) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 8707655927592038826022) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3309863)) (node (node (lf 128104447385737) (lf 14161477688) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 130857722298476) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 7315218445) (lf 1153002877594271752) (lf 7315218445) (lf 7315218445)) (lf 100949364644900102929465414) (lf 16040911055)) (node (node (lf 1155085) (lf 139651802185806) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 107761535320076) (lf 64324987297813) (lf 64324987297813)) (lf 2023641) (lf 1135041811574325428)) (node (node (lf 101715631349911) (lf 109962437656616) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956091) (lf 140749837697080) (lf 69823350956091) (lf 69823350956091)) (lf 1843423) (lf 141304224555201)) (node (node (lf 1324114368224616454) (lf 138552156323916) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15503843527) (lf 101166881374256) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3375425))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (node (lf 11476983951) (lf 6789194527430081380360) (lf 11476983951) (lf 11476983951)) (lf 62127843434569) (lf 132507192107241)) (node (node (lf 13892837519) (lf 92369177608216) (lf 13892837519) (lf 13892837519)) (node (lf 1098979476296319124) (lf 10738581518) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6510288969) (lf 17114816755)) (node (node (lf 483355) (lf 8265006135112823734324) (lf 483355) (lf 483355)) (node (lf 17114325179) (lf 6494001601647080685604) (lf 17114325179) (lf 17114325179)) (lf 8302034753247350751392) (lf 3227913)) (node (node (lf 31339370061863) (lf 14966423564) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455598217) (lf 8781713125362212110384) (lf 114912455598217) (lf 114912455598217)) (lf 8855486620552901755048) (lf 3408207))) (node (node (node (lf 13355835527) (lf 1474612) (lf 13355835527) (lf 13355835527)) (node (lf 4362477609) (lf 720657313635139596) (lf 4362477609) (lf 4362477609)) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 83418980840614172431630340) (lf 7084306415907579953182) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710483300376) (lf 97866467393556) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1827037) (lf 141304224719085)) (node (node (lf 10551960982613777399830) (lf 9371810782835944980538) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744801) (lf 101166076067876) (lf 141300197744801) (lf 141300197744801)) (lf 7852597349) (lf 3490077)) (node (node (lf 97318121824421) (lf 14966620196) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 114362363281476) (lf 15772278987) (lf 15772278987)) (lf 15772246187) (lf 3473761))) (node (node (node (lf 900803497552822404) (lf 112163608428616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816485367955) (lf 6789149493632830849036) (lf 102816485367955) (lf 102816485367955)) (lf 134704470204565) (lf 13724936101522781667380)) (node (node (lf 10268893331) (lf 123155906297886) (lf 10268893331) (lf 10268893331)) (node (lf 11585104749883086422042) (lf 1071946882005975076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8389402717) (lf 141304358985919)) (node (node (lf 123158188531870) (lf 9371954901322555981888) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111747322053) (lf 114360350015526) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845) (lf 3178801)) (node (node (lf 128105521160329) (lf 14161674320) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 17181818990) (lf 114912724033677) (lf 114912724033677)) (lf 1135037413930598604) (lf 3342703)))) (node (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 7315169293) (lf 1044923083607834632) (lf 7315169293) (lf 7315169293)) (lf 131405666967695) (lf 62129856946281)) (node (node (lf 9463480452) (lf 138553498501216) (lf 9463480452) (lf 9463480452)) (node (lf 101716973740197) (lf 130851279847436) (lf 101716973740197) (lf 101716973740197)) (lf 1728663) (lf 2023667)) (node (node (lf 101715094446217) (lf 8855364989270316662824) (lf 101715094446217) (lf 101715094446217)) (node (lf 1432213955031851038) (lf 15570567272) (lf 1432213955031851038) (lf 1432213955031851038)) (lf 1843297) (lf 1157564759124213952)) (node (node (lf 11342766215) (lf 123159530176596) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 114361021104176) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 3522881))) (node (node (node (lf 11074183301) (lf 112161460944936) (lf 11074183301) (lf 11074183301)) (node (lf 16040419471) (lf 8560117987306438590472) (lf 16040419471) (lf 16040419471)) (lf 62128917192781) (lf 141303419363561)) (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (node (lf 12416606375) (lf 17181032462) (lf 12416606375) (lf 12416606375)) (lf 14564368585) (lf 16846250171)) (node (node (lf 12550660251) (lf 109963242962996) (lf 12550660251) (lf 12550660251)) (node (lf 2089151) (lf 6494019616045590200356) (lf 2089151) (lf 2089151)) (lf 876645) (lf 3244303)) (node (node (lf 57728185999399) (lf 116009215361044) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 134152364916786) (lf 128107132035209) (lf 128107132035209)) (lf 7449976939) (lf 3342673))) (node (node (node (lf 9740061028098481635332) (lf 112162668904506) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155863667154984) (lf 747685508469276684) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1080987069898670280) (lf 8892402629997261095088)) (node (node (lf 99516071190661) (lf 98966650126366) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 104463537258516) (lf 12416622745) (lf 12416622745)) (lf 1810587) (lf 1153060609606975724)) (node (node (lf 88521357582479) (lf 113262180548666) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197630113) (lf 114360215797796) (lf 141300197630113) (lf 141300197630113)) (lf 7315693637) (lf 3490079)) (node (node (lf 97318121824393) (lf 14966669354) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 127557308317776) (lf 59928820162629) (lf 59928820162629)) (lf 7584194637) (lf 3162467))) (node (node (node (lf 1006739467) (lf 1638472) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 6789167508031340363788) (lf 16308920467) (lf 16308920467)) (lf 9002984002601856041108) (lf 139104664576213)) (node (node (lf 1237139) (lf 8264952085320225423400) (lf 1237139) (lf 1237139)) (node (lf 105015911211163) (lf 1044926383753330726) (lf 105015911211163) (lf 105015911211163)) (lf 761933) (lf 9445881521099733975230)) (node (node (lf 3557105701) (lf 7600977402648716738632) (lf 3557105701) (lf 3557105701)) (node (lf 125907571875973) (lf 96768432144426) (lf 125907571875973) (lf 125907571875973)) (lf 7047274535) (lf 3195187)) (node (node (lf 8560118009301034123400) (lf 15839420524) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629957) (lf 8781695128555888640080) (lf 130306960629957) (lf 130306960629957)) (lf 13503584177088541573222) (lf 3178869)))) (node (node (node (node (lf 2483134469) (lf 109961363914776) (lf 2483134469) (lf 2483134469)) (node (lf 16040468651) (lf 6493992579054663139336) (lf 16040468651) (lf 16040468651)) (lf 8781650092566125297806) (lf 62129856913457)) (node (node (lf 13691363460) (lf 2064508) (lf 13691363460) (lf 13691363460)) (node (lf 134702322573477) (lf 8560172032700990390284) (lf 134702322573477) (lf 134702322573477)) (lf 2023623) (lf 2056315)) (node (node (lf 6789122479188201341064) (lf 116559507521576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117051) (lf 2097312) (lf 140200686117051) (lf 140200686117051)) (lf 1585320401457348688) (lf 3195139)) (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (node (lf 99135754527527676485877828) (lf 134152230699056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789404841) (lf 3260741))) (node (node (node (lf 1105927) (lf 1376296) (lf 1105927) (lf 1105927)) (node (lf 16040583311) (lf 129751499767816) (lf 16040583311) (lf 16040583311)) (lf 123709085573325) (lf 141303419347177)) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 1107986675349635222) (lf 1062937482922655764) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 14564270233) (lf 1711436586065756268)) (node (node (lf 156132396138508) (lf 9298167918430513791028) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356228145) (lf 96768029491236) (lf 35738356228145) (lf 35738356228145)) (lf 1925349) (lf 3293461)) (node (node (lf 57727649128485) (lf 140751649538068) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 127555697705016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3539285))) (node (node (node (lf 9740205152083657170948) (lf 109964048269376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 132504104607913) (lf 1098966279404814348) (lf 132504104607913) (lf 132504104607913)) (lf 1990867) (lf 16577896691)) (node (node (lf 810731505810817156) (lf 7822284265248361283614) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703145) (lf 8781587009179482718228) (lf 106115288703145) (lf 106115288703145)) (lf 2056403) (lf 1153060609204256988)) (node (node (lf 8191210140077751713934) (lf 138550948364346) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231053472) (lf 17181212708) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6778560549) (lf 3162407)) (node (node (lf 97318121808009) (lf 14161412144) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 17181573200) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639757) (lf 3211625))) (node (node (node (lf 10403029131) (lf 131955086458956) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 96766418878476) (lf 31339638579221) (lf 31339638579221)) (lf 729111) (lf 139104664461493)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 828759099197292592) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980386013) (lf 141304359002353)) (node (node (lf 125906229436549) (lf 8855365006862502707272) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878649892996) (lf 104465013653546) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257863) (lf 3522869)) (node (node (lf 12550758539) (lf 16376291444) (lf 12550758539) (lf 12550758539)) (lf 8707854109071898132676) (lf 16175194347) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 7315267627) (lf 720652915320127496) (lf 7315267627) (lf 7315267627)) (lf 8707854109071898083468) (lf 16175194319)) (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 97865930522636) (lf 31339638464533) (lf 31339638464533)) (lf 1777875) (lf 1135041812513849524)) (node (node (lf 10330573028832560971784) (lf 7527172394363048755240) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227823600260169882) (lf 12349341752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 778319) (lf 141304358772929)) (node (node (lf 125356406513796) (lf 116561923440716) (lf 125356406513796) (lf 125356406513796)) (node (lf 13893181639) (lf 134151828045866) (lf 13893181639) (lf 13893181639)) (lf 16577781927) (lf 3244351))) (node (node (node (lf 9463472261) (lf 138548666662936) (lf 9463472261) (lf 9463472261)) (node (lf 16040583345) (lf 6789149491433807593480) (lf 16040583345) (lf 16040583345)) (lf 53331750412365) (lf 62129454063665)) (node (node (lf 10671480971) (lf 6641584554839210524696) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 1153051256375050252) (lf 134702322458773) (lf 134702322458773)) (lf 6510288981) (lf 16980599027)) (node (node (lf 7969822190145161560200) (lf 138549740404776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114341567) (lf 140753058922600) (lf 17114341567) (lf 17114341567)) (lf 141302345441441) (lf 3514795)) (node (node (lf 31338833174565) (lf 14966390792) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 1153035865627951152) (lf 128107132035271) (lf 128107132035271)) (lf 132506789159081) (lf 3391821))) (node (node (node (lf 11208302727) (lf 113261777895476) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731336846) (lf 1153055654153191432) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 123709085556937) (lf 132507057660081)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 93468420816916) (lf 35737953542169) (lf 35737953542169)) (lf 614427) (lf 141304224768245)) (node (node (lf 156136825323532) (lf 7527136375461634375738) (lf 156136825323532) (lf 156136825323532)) (node (lf 141300197744825) (lf 1153018272636338212) (lf 141300197744825) (lf 141300197744825)) (lf 133056612319460) (lf 3391773)) (node (node (lf 57728186064937) (lf 134154579869812) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893214411) (lf 129755123646526) (lf 13893214411) (lf 13893214411)) (lf 16040943819) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 1572928) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550840499) (lf 7231862344203410636812) (lf 12550840499) (lf 12550840499)) (lf 102762974726248130400632852) (lf 2007157)) (node (node (lf 1237015) (lf 113260301500446) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 882795697656070180) (lf 34638576115755) (lf 34638576115755)) (lf 9224371956932425629850) (lf 14093884494345342271550)) (node (node (lf 105563922088088) (lf 8855365002464456196160) (lf 105563922088088) (lf 105563922088088)) (node (lf 11953940561512800755716) (lf 101166210285606) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16443613413) (lf 3326247)) (node (node (lf 101716705222793) (lf 14966833214) (lf 101716705222793) (lf 101716705222793)) (node (lf 112713566560397) (lf 134156257230956) (lf 112713566560397) (lf 112713566560397)) (lf 1135039063399416036) (lf 3162479)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 3288637453) (lf 738678308946083848) (lf 3288637453) (lf 3288637453)) (lf 100948774286038799349235726) (lf 17114718415)) (node (node (lf 106507) (lf 1736788) (lf 106507) (lf 106507)) (node (lf 11363716797751741530148) (lf 114358605185036) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1777815) (lf 2023543)) (node (node (lf 88520954912905) (lf 8855355982071061905448) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 12751994942) (lf 69823350956063) (lf 69823350956063)) (lf 1827023) (lf 141303419248833)) (node (node (lf 1324114368224616454) (lf 139651667968076) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 13893165191) (lf 8560118009296671146032) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3408193))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (node (lf 16040419495) (lf 96766150443016) (lf 16040419495) (lf 16040419495)) (lf 62128917192783) (lf 141303419363565)) (node (node (lf 927828394254614662) (lf 8264952076524132401176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098977826827436180) (lf 90169483231246) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510288921) (lf 17114816747)) (node (node (lf 3959676955) (lf 105565196386356) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 6789149506826970382372) (lf 12819325087) (lf 12819325087)) (lf 9445746397716005191840) (lf 3293449)) (node (node (lf 26940786663433) (lf 1004396184921784334) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 101167015591986) (lf 128107668906181) (lf 128107668906181)) (lf 1049465172316979368) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703081) (lf 6051198665889813790732) (lf 7583703081) (lf 7583703081)) (lf 8855446076609906966728) (lf 141303419117745)) (node (node (lf 99516071190675) (lf 92369580261406) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405158271937314856) (lf 1153019371074240532) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 1810643) (lf 141304224653533)) (node (node (lf 10551960982613777399822) (lf 109963645616186) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288670369) (lf 8560118002699601379364) (lf 106115288670369) (lf 106115288670369)) (lf 7047258181) (lf 3522845)) (node (node (lf 101716168335525) (lf 14161330214) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 127556503011396) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3490145))) (node (node (node (lf 900812293645844612) (lf 113263120072776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133603213615283) (lf 91268860657676) (lf 133603213615283) (lf 133603213615283)) (lf 9003002018649834406084) (lf 13724904574675183108148)) (node (node (lf 10671562903) (lf 131951999451166) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 140748495519780) (lf 105015911276715) (lf 105015911276715)) (lf 794717) (lf 141304358953199)) (node (node (lf 1008911880453079192) (lf 131954281152576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840344261) (lf 129753513033766) (lf 125907840344261) (lf 125907840344261)) (lf 16443547813) (lf 3244337)) (node (node (lf 6789194545579406164104) (lf 14966980688) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960662733) (lf 17181868148) (lf 130306960662733) (lf 130306960662733)) (lf 1135039063399366860) (lf 3408241)))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 11879669927) (lf 1062937482117349384) (lf 11879669927) (lf 11879669927)) (lf 131405532684431) (lf 62129856946257)) (node (node (lf 112159649513604) (lf 139653010145376) (lf 112159649513604) (lf 112159649513604)) (node (lf 101716973740181) (lf 134149814779916) (lf 101716973740181) (lf 101716973740181)) (lf 1827015) (lf 17114783975)) (node (node (lf 101715631349897) (lf 113260972589096) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575611) (lf 15839002732) (lf 12953575611) (lf 12953575611)) (lf 12986944728738600517712) (lf 1157564758318907584)) (node (node (lf 15503532199) (lf 131955623329876) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 127555160834096) (lf 44535120437257) (lf 44535120437257)) (lf 13282160193960348811304) (lf 3547567))) (node (node (node (lf 13221666949) (lf 113260972589096) (lf 13221666949) (lf 13221666949)) (node (lf 12819161231) (lf 107761266884616) (lf 12819161231) (lf 12819161231)) (lf 62128917192777) (lf 132507192074417)) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 855785096216887446) (lf 8707800029585975410702) (lf 855785096216887446) (lf 855785096216887446)) (lf 14564368537) (lf 9372081034555501134010)) (node (node (lf 12550627475) (lf 8265069185507607035956) (lf 12550627475) (lf 12550627475)) (node (lf 17114325151) (lf 93469494558756) (lf 17114325151) (lf 17114325151)) (lf 942183) (lf 3293455)) (node (node (lf 57727112241161) (lf 122606285127700) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 17181327410) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763) (lf 3391829))) (node (node (node (lf 9740205143286557491204) (lf 123157785346106) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460905) (lf 10738565132) (lf 12953460905) (lf 12953460905)) (lf 1080987069898653896) (lf 9445818464107209818288)) (node (node (lf 117108257235077) (lf 102265185058846) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526441) (lf 129752305074196) (lf 12953526441) (lf 12953526441)) (lf 2056415) (lf 1153060609606975708)) (node (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 127554355527716) (lf 869299194036617376) (lf 869299194036617376)) (lf 7315693605) (lf 3522847)) (node (node (lf 128104984289447) (lf 1004417077522071594) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 129756331606096) (lf 44535388872717) (lf 44535388872717)) (lf 8389501005) (lf 3195235))) (node (node (node (lf 2885787659) (lf 138551887888456) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376486105234) (lf 93467883945996) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 9003002017000365523092) (lf 139104664576181)) (node (node (lf 10671546503) (lf 98967321215016) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 1062940782262845478) (lf 138001528610987) (lf 138001528610987)) (lf 1024093) (lf 9445881521099197104318)) (node (node (lf 10773348927599102173188) (lf 8855355999663247949896) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125908377247941) (lf 8707655929791062081578) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 3309875)) (node (node (lf 8560118009301034107016) (lf 15839518828) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793800333) (lf 8781713142954398154832) (lf 121509793800333) (lf 121509793800333)) (lf 13503521126143666995278) (lf 3277173)))) (node (node (node (node (lf 4630618117) (lf 112160387203096) (lf 4630618117) (lf 4630618117)) (node (lf 12819243175) (lf 90169080578056) (lf 12819243175) (lf 12819243175)) (lf 8781650092566125265038) (lf 62129856716849)) (node (node (lf 1171471) (lf 2080894) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1153029266142167052) (lf 134702322573461) (lf 134702322573461)) (lf 1630359) (lf 8523849851)) (node (node (lf 7969714099905612644488) (lf 9298113868637915480104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581247) (lf 140750240350270) (lf 1581247) (lf 1581247)) (lf 1585320401457315920) (lf 3227907)) (node (node (lf 1892519) (lf 139653010145376) (lf 1892519) (lf 1892519)) (node (lf 99135164195684672269221896) (lf 17181311024) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 128108608430249) (lf 3293509))) (node (node (node (lf 1006706695) (lf 138549740404776) (lf 1006706695) (lf 1006706695)) (node (lf 855780697633505422) (lf 134149546344456) (lf 855780697633505422) (lf 855780697633505422)) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 1677893651) (lf 113259898847256) (lf 1677893651) (lf 1677893651)) (node (lf 1107989974287171734) (lf 90169885884436) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1008925627771322520) (lf 1711436586065756252)) (node (node (lf 1279072873453092876) (lf 9371954894725486215220) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926223028280) (lf 7231916400593078714404) (lf 175926223028280) (lf 175926223028280)) (lf 1990885) (lf 3375385)) (node (node (lf 31338833158153) (lf 122606956314666) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 129754720993336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3359067))) (node (node (node (lf 110511187370119) (lf 112163071557696) (lf 110511187370119) (lf 110511187370119)) (node (lf 131954281685160) (lf 140748226920460) (lf 131954281685160) (lf 131954281685160)) (lf 1728659) (lf 16846332147)) (node (node (lf 954846693886673028) (lf 8855301933377975222302) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703129) (lf 747687708834709540) (lf 106115288703129) (lf 106115288703129)) (lf 1728667) (lf 2089087)) (node (node (lf 106113677910169) (lf 139650460008506) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933327044768) (lf 6789194543922755797030) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15906709733) (lf 3211559)) (node (node (lf 128104984289445) (lf 14966718512) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939107644646129676) (lf 129757942218856) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104396091621) (lf 3228009))) (node (node (node (lf 11476770955) (lf 1671244) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 7674638245168773726220) (lf 64325255864371) (lf 64325255864371)) (lf 680007) (lf 139104664330421)) (node (node (lf 31337759285257) (lf 9371783751342576058408) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 11812470832) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832804045) (lf 141304359002337)) (node (node (lf 98967322140804) (lf 8855392028460266979400) (lf 98967322140804) (lf 98967322140804)) (node (lf 1026937276696404100) (lf 107763548586026) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257831) (lf 3277113)) (node (node (lf 15772115115) (lf 16376389748) (lf 15772115115) (lf 15772115115)) (lf 8117504253868195217548) (lf 140203907735783) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p25146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b46934d61893e127415d4d5f8a021b6a6aec70b04b60d626adc3c709cd356615882b5055d355e30287189aab0bf415cc217056f0adc25082b89aa71d343e8880a9aa31c141ad4c0f981e05326a0c6991a81353e07884b70241350628887011a81353626984d50601327e1968c9e9a9702f40a04ce189aa13346704747900e1d1c0a04783900e1e0a6a4c6091a8f1a4c34b854688e712dc2394d458a1a113425c852a8f2b1e5c3ca4d43902a1ebe3f887ae9a831a9437a4d3f8cfe140436b4d3d893a0ef269dc0c5020934e63868d349a6f144c1988c029a6b13f42974d3381b211ca697c6b51a5d145e25684370a2d34c622e84e69a5f0ca4180830304e63342696c57f0b5934ae18f835a9a5313ec225852a9a4f030c0a04cf58bb21aa43694ce38aca060265ec12b0d3e0c44653c141194e32f218dc5130635332e2898321199601140ad4ccb8a260c846718ca30262004218dc31b18051f3e2778cca8ea31e343c988110fa21d443e78cf50299320e22d8c829a4b332c07487d3029a1d5e3cb87569a472c1c58d828915c9348627286d69a3f13bc2578ccb020a1f2c3a1c7fd0e85201640388050d81347635586d69a371e343c988110fa21d443e7814d0986146a652c32f1949339667287509a331abc35685469a2f00bc06e800f0135345622e86ad0cc9344e2af85ac9a23144435883310df5343e22d84ff08e5343622d84729a170db42374d098abe179a683c45b08dd34163e887ce9a0716f43168c929a0304b40a04cff828233f66598740995704ac0748cab029901ce0748cc480e301c4002807299f713f436b4cf98ea2204467bc78d068131ce2bc855f18e533d623e851a99e71824305854699e30cd437a4cef845e0bf2676c6050de533ae0628cbb88b232ea674c26705f9339e35086be8bff099c18045f98bf217fc2a34cdf8a12337a672c8110f8d32f62848cbc99c7144c1908ce181f2055a66fc51b0f8e204465ec751101e32f265fc4f7197d337619f87cf0fa21e4a66dc31906b53366408880e99af099c15d4cd58a06178c36c4ccf8656144c6674cd38f8e2ffa668c1ff0a8d333e07c8c02997f0c3c65f4ccd833e0b02665c4af0a353326371880f10221e3419f4cc7900e2012662c50b061604bc0a6480990121ee42334cc38f922ffa3dcc7fd0f71330622c84a708ce1ede3db8bfe997f142434f8cad100a201c3a98813197b053424286e29977119c3dc87fd0e92050265cc6bf0a361ec63d88804996f03c409047558fa21d5265acc25028132ce403874699631d44408878c995f03c434c82ba995b1a7c35f4cab828232a63a88ca790221d12652c0ef180517be28685ee994704cc0ab4ca189fe0db4238475d80b216263ae87ff0e51161e2c485870945327e3588c9d8d321bd264dc545017209da64cc02f0135325e2bf8c74992b15842d54c938abe17a2648c1a30b55323e2e18c8d80fe0802645c08709cd02762b386d681330264003809c991319042af857f03ae16aa643c56d0d09321605b829f1899320e27c847299030f6c1b543e789ce2fec1f3809a8f3f1f143cf475998be1d6263fc3e907f6139a63ec0b7005e037263dc38b002131e6231836898ef12d42514c758abe16aa639c62d0b591f7e3fd87de98e316f42f34c6f827204dc0084c6d8a061b5a38dc71b000531ae2bb818a98d3064c0fa4c67826e0c0238ec71d000531962b585e698c718742c94c5b98b60952630c3f907011fe62ac846306d51dce1fa83e509cd1c963ff87728dbb1c943fc46d58daa134c36e47f78f3a1fac3fb4c5f8ffe1d723b0c0390ae20612390c5790b55105e3908760809b013420b8583072131762df85c109cd316e3ae87ff0ed906862a380110342151c008869b01f60afa62cc6610d091dae400876a98af1dcc3ff87f498ab00e42b8837c98a700e42b8837e8e7b0334392c7250e791da63ff876898a3170c2f447758ebe20043ba4407891e0afa200c40709a21002627c4bd077d31363308276989700e42b88182989317340448200988f15bc33082770012061a2f7c4f9096614b22f5c5eb0a7a17ba0c6c043031931164088750988715e42d44c418ac616a261fc5690da530f63308c39853a1a22437c86f187210cc212888690df30e4439842910dd30ee426888f0cd2227261cc87910fa10b44364c3780820f0261ac8e3119e163c47745b38c9216c62d9853b0b6130ce286845b0966128a618c1b1034a2882617c50d087a0f1c20d4c218a1e30821d7c07f01290e8e1d783a3094530b62e286108d6b1ad43598546985730240ae85c7826600421e0c575031d0eee1e0848b077517162e385c509cd30a625e81228f6f1f242ccc8070f6d165e2cc85330b2d309e3dc87fd0e9130963a387b1900e1f22393c7270f61120624284810dc5308e2878387078e10ec20d4c21870e107a60fc3870a1a110420d4c1d8d621bda60dc50d088e13ec2954c198d561b6a60bc3c707f9305628886990d621bec11a830298271ac433182769823289451681b51461303e3718c0d8eaa1f4440b42ff825a0ba2093c5cd09cd0476093848f02390bf617f84e505f9302e2b985b90bed3026079813102b9301e2b085a8980b17742f28546980704d40ab4c018c36185c5ef4bff8a0a129c274851a97fb13ac28e843511312fee03e808109cd288e01280191445) (q (ReplayFast.packedGroup 6 0x392607881249c8f0e1c20c4e45980a36d43694dcf80d20b6c6e74e438f9237ce6598cc71be539064058d050a3917662ef85d89c7f0f143df4e3d89c6100a71dc15d1c73029c0548010982f10fc60b4e37832a013a71ac2730cc938ce056815c9c630f1c21043818ae20e023e6c7af0f9938be2de85e89b4b011c0f846ff8dfe3692716c49d084138ae1888dbc9c5300cc1be4d43881a350c3704e2781f2389a1cfc7a3073d389e19981569c4b13842024e2383361a6c2c54e218d320cdc37d4e1f80da003406e4e1d8d621bd270dcdb509cd025e1f980969b27199c6c94e1985a6379270bc3fd00f6360270ac02f0129384e1e485469c231a5413586649c1f13143704e0d89921b8a705c1fd060538265fd80969b4f1bfc6d34bfd89662ff2703c3cd0bf61062702c13502b9380e00780dc9c03150c3414dff801601b26dcc6671b7137f61e583fe9bf70e1420747c18b261f043ee4df98ace179a6fbc0e90256052a3f9cca902951c9e20686290e4e1fca6fac69f0dc537ce6c486be9be315b41be468d878e1062343c68d0a7e1a1a6f7c3c5081d37b634c86f49bd71bfc64f4de989ee339a6f3c193048d37960c982be9baf1c6464f4da18b920802693c0390ae2061a68fcdd70de5346e1e2840c99d70a6c0e982bc999713bc6f24cc184ce0ada65ecd071a1a036c1be4cbb87ba13143604cab83260ada640c3e109cd30de05e8d0e986300a40168470985703ec02484a2982b02f423a4bfd89f214aa408c03508e911be22d846e900f0b1c6d045058a0a2ff2400c4f119751ffe07c8cca8ffb13dc65e47fb8a0a347a3f8c5051a35142e2858caa8fdb13c467547518a0a1d423f5c51318551f9e2748cc08fcb13dc69347d9865230523ebc55519011f460d78c308f2f06dc61b414f8a16053a28fc5050a3d103e283840e88cf1164233451d8a0a1472371c5090dc5052e285814a82a3142c0a846e58a121b92370c5090dc1104e2838412881b141c20644118a0e10423bec7970ef9132e3e884ca8e9b1f443a640038ff6000a396c7fb0e591f0640087c08e3b200438e479b90021e6a3d4c7f10f511dee3fe877a8e3f201c38f47a7900e1e9a3bcc8070ef11efe40887be8f0320443c0478b8f161fb23e2c78b0fc91ed63c587b48f431e2c3d047378f8a1cda397c7c50e5d1e263f587888eff1fac3bf473b8fd61cea29cc7ff0a711c6e3ff871a8fab1ffc3f347338ffe1cca29cc7d50a711f0e3ec85388f831f5c29c44cb8f86132a3dfc7bf09951c7e3e084ca80071c7c0014d6b8d4604bc6b545178a0a145a0a6c50b0299379625785198a0a1462685c4b509fe342a373c5090dcd35f62808d7c9947144c6514d398a1a34e23fcc0230ff130f62b78c3c988f0a746234c1d8a223072332c45d0cc902ee22f80ba8a631434298452f8a1a14ba296c50d0a5914ae286852a88ef116c23b447188b611c223ac45b08e9106e287841a883b143c20e44198a1e106220fc50f083d108628784208df7144437d46f38a221bca37bc5110ded056e289815a82af144c0ab41598a26056237ac5110de91be628886f89ba312e46e84d65865635926a0c3231a8134563498d14983712e460d4c098a2630226f1c007015d378607c833302bb144c0ae4ddf878e100a6eec19f0b15376e013806a9bb3150c2d54d7d88b619ec6be4dd78cf619d42fc45d98bb2351a6eac28b051a2d326e9c7830ea5202633488089ba3143427d84470a59373e0788c289b9b13dc6804dc38cd2370a404c45909ee20223ddc7bb101534a62868d289b9704ac0a04dc98d3e13dc35f4cb98a0a32e2404c6bf019620223e7c5050f9d371e1dd83b90ac215f42d54dc58e06327a6e1c4f7197533fe0778d368a37141428d410199fe04026e0c3c709f610f41fe4dbf85aa03646a74dbd8a1603a40a64dbb89e203146804db9817a34326dbc0bd024136d635486a70a8d36ce26a84e50db51e8e3fe87a29b63177c6d8474f8f2e1d3a6c5c4fd1b1536c62ec854699db1bf43528cec901f2044284880f0dc534d62868d349b5f1a9437e869919db14446764dad89de36ae3518cdf825a0c44607ccdf08fa11ec6074da98d4a1bf464e4da78d4a33c6288869919e1368e2898da29b4b1a9464e465188921942699c4b71a65327628983371939368e19c815688cb1164232446f88de342c1b885e89b43030c6c183429b3f32cc3c74d9d89e235d26cdc0cb028136661558d91055932ee0658cba8e47000c3e287229aff0cb46bf4d2589de04ac2858d249a6719fc6994d9781d20412239c45b0a0211ca6cac2670555327e2888c9e9b27116405e84669b2300d40c14d8f81e2128a3ddc7d10f751eae40887aa9b1b1aac2ff4107804e0252080c10708fa04026c5c7091a89329628681611949362626484c10281361e22484009b0b0a140a04d83820a1d0c3c84d0b88b6342a650c45b19413606019809499eb139c3698cf50bc60f426bfc2671ae535f61b8846e9af70cac601c0f9180535e609481409807144c0b88c029a7712ac69d4d3388b614046994c1196c6072c6084d778a061b626bac0c5028135ce16a8cae99630c2c074833f196233126b8ccc70f1d35be27b80c31a4e33f40824d6d865a04d460a8d649ad70c44607c509181d33262848cc89ad308bc15b4d6781b6034c0084d658a2603e409a815c9ac7) (ReplayFast.packedGroup 6 0x3e6e18484990936068c12b8f9a9f4f0a6c1804fa5842e162a7d1c23903e93e864ea820b13ed269e4d389cd035227427c6cf8d06013e7e10189cc9f3b27dc4ef82111399008601880209f37379416988ca9f3315947cbc03103053e462b28f909edb3db44e14f95935a3e4e4e6820f13bd3e460f28f8f8056060a7c6c21906093db619d8f6c9f1715042f44f898c82097a7c3c57f136d3e1611f85850c2126de31e8c7491bb0a6c15e48a18a26237445080c5136d3e0e5018355138527261a4834b13913dce24c849b1ee5302e2058c0a8bff136426b85fe920b00a403748d3807e01523acc75911f523360c981ee9197144428988cb0a22144c46988cd06222412469c5110a260c2c18688d299bf13dc3508cde9f0301047ba4f7f85ce098a7bbc041031d3d9628785131ec927ce7bb89f29ecb01ec7b24f7d98be062a7bdc61d11ff15cc2ca48fb80863dd20c4c0430311232e47d88cb061e23fa7bccc5f03113dde2bc850f0a2216f431686109eeb15dc0c743c180860f027b9c2d1057d3dc609584ef027d3dbe4e18f6d8a1a144c0b64f6b831e3da62ca8f678f8a1d9a7b2c045015d3d8e25d852e9ec30a1c5ad4f5f8ad63c8c38585ec9ebb01647adc7a10e611fee06182c90ff53d661c2842b081d3d5e2178410930b12ec0b2812092fb02b46b2497792fa25dc215898492eb10d4217843712e925f6213843112f91806300838d08313d5627f83c7087e17847a9c37707f9386e2818e1a902f0ec42b1802d06fd1466256842b0a311f3605a8083002111e621785f308f21b8423d84830a321f342064479902a205c3d78d05081a11e428c4f5189de337428d4f4f94fa2cf410a8b989e47170c512c56b0bd1026e018809a944328945a78b3303662882512ca25034e06fc5154a25946a06a45b44a1b944a06f40d881c91435289679181c3035628927a6cf4d173d3c8e7918a1c9e9b2d741078a989e9715bc15186889e932e0c5ab8203172d3d1e5ab8a91041e2e5a798cf3116b93cae7a38f2b14ee082c5324f2b841a3caa7a3ca9316b208245c24f45841a2f5a7a1c15d02d13d062b586d49e7f001c00780de9e7b0b747324f3b835606c459e4b7d8c5a31d2545cbc716fa08345454f39821e01aa529c02b004315ac0c1401d8042009400e8a529e6f0b9c5c44f3582be055a3dec4a70f793cce21e852a9e632a64797c209171134e60b28d389e5b15bc0c0485581262152795c215166d3ca6018817e9e4f09f44264f2597f6385261fc5010cf630fc6834801825a2002791c1b716593c8674b8d629e3f07740bf4f1d801e038a78dcbfb1a3e025278cc56b03013c5e01780e2898713d40498144828f13e4259852e827b04f4261814689d713ac28c4f1581322a62789c03508ed3c4601a803908e1176636c85d90dad3c3e3308f0d8ace1a12783cd071e0e3432785c6850ada11c2784cd0d1a0e02dc783c03701b93c1626984d506053c0e0cb858a879f1154650845281ef302407b815d0fd6138c1c7841a81ef127c07b841b079e0042780c41f083a127c77fc4e302b9328625a8ca09dfb15042d44d1f805e00cc23845d98d4a176468f45c78abe07ca0acc0f302b6056407b85c69df7351c37c4ef99a32352637a8d490ded3bde27083fc9deb04d40ac4ef3891e127c1de4ef18a8a1a22777cb0515720a045724eed8e1633526e9cdd305d103ce09880f302ad3bae33487e69dd303a47564ee78e5e1f8a772c7c90f9d3b8e35583009dc3138437b4edf81862ae276ec0c515713b6e18c835c911b1424283888c9db30c940ad4eb389f63aca6dec12b1b793b5e2e886a10d813b562a285e89da70c9c37c4ed18996202a766c5d70d813b1e7638ecf1d9a2dd2767c203041e29da766c20914f93b1e59e8ec7166d3b2e101821117093b261058b989d8f08145324ec5806a3b0e2b781869d83130428d43a787660e9c2514ebf8afa15ec25148b99d7a12a625384ab095222e275ec8c1095e265275dc56f0d113ae65f78bb705062d7275aceb516353ade2b581868f771eec6564eb5960a0a0c5724eb3889614c2758c4b90a5d3abe09684f70285372e2778dca9d5b030c3fd4eab825a050a73dc31704ce3532672c7431a75330e3a687848f7b339473d40e59966330a070c0e5001203823bec4670f7a1df41484ea9818a1fea749c4f11d262ffa753c2d71cc9355618b82d11aa93a963df874498d3095c6344ea380620252750c08500213a7e19082d11aca099c15b822d05f93a7629c87989d37170c6324cb5818a13c465a4e999b9a3a5e61287ce9d2b031427887cf1d271f246598dca996b32d43e74e918d323a0a747c6050ded3a36268852a9d170c7c6ae4e898ade1a0a743c2dd03e93a1616b825d06b13a0e30286f89d031c1418e8605183939fe12d8e7d86320d6273dc4e90a3139e6193860f0df139de250815c9ceb34643794cd7891e123418b8cd69ce704d46c64e718ad639be01881869cdb064c0f84e6b83ea018403380108b4b167c2d285469cd316f42a34e67864e1bd26aac2671aaa0d62732c25706b138ae0978e2a9cc70c7c1ac4e618ad20df272fc12b029939761c884a29cb71a1c72cc66901962b62617c38f015630ba6f1c0051bc50e8623183a09caf15846038e558a861a12729cc250a353946682851a9c9f197c3424e4d80f60252725c6b10df5))) (q (ReplayFast.packedGroup 6 0x415e33a90389abf19fc6af4e4b8d320cb472582c1045e0c1a82ac5690ace341a829c02f01bd41462b485e6a09f13dc2eb9045209b354c3604e9789a6355a4c8ce971d5d25fe2a085e692f725ec21b842b132125ee4bf842f12f5412e1699036a09301140084d9f8682367c0a14885826e2212823c5390fe9411627a80930285410e13082e89ea30c2c7a8504189ca355a3aac12f0ea940fe0ff82fc8e7b02c439e4d578d320cd46ab503d8d020ddc23b50038d62208265bc24d04a220ea3bbc2d5196d1cf639e87768d7709441a143dd87ba400c35d503b86e630c468f8f11007533e667c814ca07333cc803503783261a6419a82be9a9f0b0c05e8d4ea06b12442734f5f89f610f47af868ca06710f42965031897614b2817c37713e50e7e1cf87caa05b1a1c27084d31c9e0ddc2b383fca05713b428d48218c0a401a40ec81d085a2082814c7151639321e2388c871a19409e0de8b149baf0cec6eb4cbb89e632ea812c19305c5408e02684a2a043367c1a147b38e9e1eca80fc30f06522c7a80ec253068537be2138deea03730c409150198d32405e1968e4aa02b03c416d81229d9b13cc76650138cfa19dc2a350118e1211145fe500f8d320cd480245cd8b9a0f42806c6b509cd0e761b1839c87bf400c1ef4c838966320a805c6ab060607fc2f4500985a6064c7cd50078d320cd437d50058e063a0a801c3630cce27ca800c20316b9253634f86a112991d763cb80410eb93186158856718c1355e37a8d570df53ffe33d8d0c9ffb1c8c3b24ffb8652091a7bccf790e511efe1e287ab0f7e11fc68d4e558a7639527fccb4d175e0a045684ff783ba3f3a7fac0f1057d3fce15f82b70d2a09da1c0c03907013fc629e85410b553fbe01a81849fdb0ed42d84feb806a3ada7f4c53d0a7e1ada7f3c0b704ed3b5629f8ed49fcb170c1004fe386c20d5c18e87109fc302dc1804fdf85ae3f7612b83569fb715ac0c24fd9891a123c15d4fd78cbe1ada7eac53d0a8a1a127e9c7071bdb0c8c6f64abd957a2c2a7e8c53d0a8a1a0a7e7c56f1f2d2af655e80ff142d3f360c98fcb856e0afc07a82769f931a6437c44898912139a7e3c193047d3f163308fb29f87159c2b484769f83096c1b04fbf833607d27dec56f03093eee2b38682871f0e3c2104c778a1e0e1c63b4fb9810a091a60ec31d183901b603681f69b4b1ec46734407891a101a036cda500d917e62fc8705064e3a0a6a8c3231aa13a4619187051d21387618e8e1c9edb110c7b64fb7864e0d620a5c14b013e10827dac04700dd3ece2b786849f631074210838708ad3ebe27385c50c1e0f427d6ce4f0d0a09cc1804ef18a7a3bc2218c43110e531a616b8c689cd71b6c237c4b508dd169612b819303fe07f42d28e6a8fdb123424787ec823f30c408f4fab84a620fa5e2cb0f0a522f125ddcbbb160d3ea67cf8b169f43174435e4f9f97d214a45eb4f9b865233025ddcbbb0a522f0a7c1cc750abe3e2a7b9c223043e1bea71bc219042e0afa442c26d01db03b405d438b871638da369cf19030215bc369405d97262e742318ac880b710d421488848003016c000805c9edb181c7234de5866a1a6407882db1bc93bd61978ef49ecb12e4220852c9ec303e4199815a9ebf122c2964ed789e63b5a46fc31f11bd25de4ba89769e7315843904f3580523ce2799c5c31ebd3c7e1458f609d93080c7644cbf825632fa1bfc56d06fd2df62bc8b7c9d8b13ec7994e9381de3cd204dc07f013539ce0158f1e99af0b4466b4da381f2368a6c7c32b1ce51f5e00f87d6863703bc18d49a78966269a69cc4bb1a7135f61538ec49a2b12d46be4ccb8d5634fa137c26f1a29261616c80f11309303e0658e9293d71a7c1878c0e8eab0ba43c287830eaa204c4f549af99f2053a349c26702f605e44d7431b82be0c6a2fcc6970d2634642fc86f698ef116c63b43a580920e941c84c6185620aa433086829013370c264880897eb04d428986ab0a06139a50dc3c51eb127fe18c835693f70b7c1ab49f3896613e468349ef97e62e8430c8bf493a307740c147d1943627443e88b33037628aa4f5c12f13cf0c4437189db890a053217ac2f509cd276635586d893af1a646c749d1943628c45a081a916c527360ef8d989393077c7cc49bf999630946b147bd8f7a05324ddc0f9057d26ce105821516f6323454449af856e06640cd8c6f0d6a0c024d3c4f908e11fb60c98329057d0dfe236837e8d8b12ac3f646bd8d7a130436248df83263dca46dc1f91ede3e547ce88cb114217fc64748cb93be3e7c4ea48a18632323a301c0330ad231822fec6030bfa151a429c1930579126e4dd89ff08c627aa0fcc1f913923dba0fcc9e71eda1444465886b119607e41848f6d0a1e136426b85130936088c1108217060626bc4ec885311be0c444ed88db0c9e102c4eb449b934e232c1848f6d0932143424d8513099a122415f82c105aa0a5c14c8d0d02d622824d3c8cb06123db418885ff1291232e0fc88cb042e26fc1aa89da91970c247b941f99f06136426b830903f20c0c7cd84990936232c4d982bf05820a544e88249134e27347b28209135927460fc89d1139a3e840d589f293673db426c84d7061207e41818f9b0a1e144c11182211366214c4fd825f1f520c4446d8a030816193c4f74fa98a2221aa46fc50f0a260c4446d85f311bd) (q (ReplayFast.packedGroup 6 0x2572764c45d04ed23ae65b8831049e21923d0c8d50e6323c433488ea80af1e84398805693af14444eb4b35841a2cd24bfc53b12fd30067e88df8934326844a08669132d2f8628886eb1f5d2f665ec8c0117aa18545eb4bd997b22f843108be4966f2cdc7658ec916e92cde59e8b59040e2cda898cbc316ba069c5b8512f95e606cc509512d837e06cc5984dd587e602625d7cdd515a10a0e141827f05122d22141cb4d05062eba6eacdd51781366e0ef8ce28bf717ec7234d1b89e2366a3f0c77f0fc1043608d810d0945120e3d58cd91a36120c370512b86a20ae279ec3191e7940ce27d90329eab13dc7aa50f786a62bfa759c21706ad3a4e2eb8a928f631c3c75944eb8f6213aa0afc0f9063e057c749835702b643dc110848d057d3a660618e98a25313dc86c51278d420bfa839d0730681394623d8e50a24b0cec6ab415782c212ec86890f702ad448e162901c9c1b08ec6b247f18f1a1fc43a88cd908f63832890cbe9223f2d7488ec20b171139de73b86faa2370c3c3738cf6a23301fc75151178bc2151a1cfc4ad070a0e7a88ac0f9222705c40ab5059961e4164583511186320802887cfc308ee34341fc84b51c51443655c8b1b05162c1a339c5590ce50f561ea839706cd442e32083f91f051fde1fc8c508ce7118c63c87f70ce519be2318c790fee19ba884c64d074e16c2173cb0f05ce2bea883c64118e91d663ac8176a20b002c003806e976b2b9457f81a515e50a061408abf16b60a145a4428185022b341418ad885030a341408bb4a207002c003806aa203009c1d743b3876616c2132c65b04c943fe07c8e0f09ca057287ec30f0a1543ee25e8c7b0022017c1dc4bb1817a261239dc0ad02e23d8236ec1651ec519c632085b0819b02c4231865b019a1b74338436b819a1cec1b54acf959e0a1c1408bb0959f2b4c13d8ace9ee329041cc8bd29ca7158434248738c4e0e6c43947f39ca611f409587f31ee1437665987c90a392bf657e90dc9eef317c3928f770a6e0992000c54f073200047ad8366a1f330946e650f7824a048402280290f9943d62b28184a1e703bc0af8ed8823f12dc06b811e9fdf0a9c7f750f1807e43be00a8058a1db152c2ba839b0c421652875c54f0f2e43a61b3879b0ebd3d3e6b38c8294cb3d3c5324fb99f72080281dc4b520751a4e18b8692a1cf172c10050e5976a2d6c13d8bc082eb05d457250e38f8e1f4c3c0879505d20cfc13090a4901f1a7c187812b19f20d04242880ea1c335fc0b344118f5633642084f0b89ee32cc6638dcd1e16339a831c745100637346f48f0b817a418a687c4b709fe3c2c6874ac197fe1ec46f44a678b8616fc1814a4f85463ef200ec01d1582293c0118a669583006c00f8ac0a1bf2cec5a781b1165d43765708ae3038e2ba27a7d0dd1e9e083c54950dd842a084453e4a6596b229947a74afd95fa06f40dc8b0895fb2c040e08afca1b7161c72e50d98186142a86bc0b501b9383e34c86fa8823104c20884831c1d43563e787d30f2a1f2465987c70f0213bc351830d025a0bac1a082050285434e2af85aea1a303bc0b0815aa19f00542a583db219b0e641b350cb825633e2594c5f316513a2674482aca19313bc28d50c78e0e0d6a862c0c50a15054618781508297039c24f814aa187346481c415199b231140a850c189da147285fc7c9198e42f62769096871701841c5509d858e32c2747c3271d1d04de09b909c9c6b1a5471a4f398c6a3ce278dc45b1e3527ae27689ea99d7078c6755051a0a20ffa716ce2d0df142ee32c83eb0ca536962768da520551a2e330868a93cf04bc66c8c450d46279a85cc66912ad42de18785f30dcd05460a7815109921202407c80f0f191b9e6228cd90dca1b9c26489da9d8315bc34547f1861e1e343c987f119b23414760848094cb084c53250b5806a061a859c5c30bcd42a623690a8a16342b45cf50af8d3e1b02776c6ab1dd942b61088b5ca08f411c33550ab984608a4845438f878e0e3a747c7051d1d42a66fc84048b43127c15f459b8b42166a853c48f0581429616182ba8b37166c2a3467da0de19dc2a3867d20dd428e1bb8d189bbb18f46ee41f5821e07d2744ce89055142865f38b87040e2e72656c4ed1959361e2f18d86a13f1174344509d84e203b284dc19d1f3542661e3841c8e771cec3ce5035878e40d421050978d423d562e986c0887f116c28783c7087e18047aa4d5b8a1e356a1bcc37908e1425628783c7087e180460b85e10bb634c2849c35503ed42460cf8246a11f16541b3908d8f361f72845c3c70876391a844c31f1d4d403628786011a613d567aa900c870f10fc1e386010a1e0e1c7038d310bc20dbc60b4d318a8e1ad469845198d323b4a215c6d90dae177c344439f88560e7c28c5075832641d2843c3351ee60afa729c4ef1ca63dc2842c38d0945420e75f85aa9c1731bc7058010999b0ca46665081818a119a83fc20b15f541f66649069a0d20cfa83dc03501c541e662f818e9ff7064c7fd437f806e0dfa83bc2510681147e21b851ea0eb07d40f785a3030d1e2e3c58766a0e739443c95071806a05fa837ce11110b301436d40cf819e2212836c4bd01ae40ea835cd4b1a1941a63c78cb31b11419e1149006a0cb19fc64150638cce320a830c6751c69417e1948b0ea0bb06bc7c0505b8e2e2c7282cc33d15fd) (ReplayFast.packedGroup 6 0x304607891468e9712ac3a543d58aaa0f52597c5bd1ed117ee2558ee0879b0f342fd45598ab231e2359c6b3165d173604485cc8cfb140c33e4b698a0641ba2d2c2d70b492d8e2808e6a96bf1ac472547bf8a0e1efa599c81d1045147e256851e965f1a548304b2d8d36333251ac1f1022e07ca518c19f057d28b63598e34945700d4150817e86f313fc1bc4a27945a289c60881c7038a28aa513ca2d144e2d7c0e48b68945b28c451681af036228d2516ca31145a06dc5c74a31835a06d40d98a30837306e489a90df035a06d45a041b9965a45b40dc81c116c52cb65978b2d038e2cca89ac1a5035645da853c48d214d221e21388869bb306040bf853d000e080269bc53f1bb1344669b84a11a2139de30791349c5b0ce430780ad1c5a44d43748e769c8713bc72150a989fe42a28d5c4fd0a62461425d8166a353269c15289f29b6f0b0c6db51a79a0e0a9c23851a585360a7423b4ef581ba11da744c2d51f352b7613382d11d112aa62f98adc95072aa41aa8a8299cb33943c84a1d838e070450e4e059c0a3bd26bac4ef1ae9468e05e8667233d468619390049ec71c3c7b1519f89ee339e6e6874f101a339a8ceccc7212d3b463508507078a3b428cdcb89173e081c5f451959b524102207c40f0be246528ccc9a71afa27ca8cbc2c3206d465604f90ff866e43fa8c9c0f92095439611d815c85070a0c87251918cce339a865c2512195463e18686a30be61b92823c2c7208d4076165901ca31b12dc2385165a2ca2b9226bc4dd09ae128a8c5c053020126fe27789bea3131404683518789f614aa441c0931105461627e852a9c871f3c0618e42a30740ac23d8df4a3031d8475a4f4185463d040c1517f943e06bc598517d9a0a1f3a8bdcc2b186201aa8bcc7091a5145de0d38b8e8f5319dc3d447558d461d52823cee10e9615648235041866e03e4820911284e71a5413982baa10f0b647244cd38dce334a677c699210d0c7618e901904ce0b446778cc0a2eb146c23e8cc49da33b4476b4eb384ce0b4475940c7858e031c6cb5173866e3f22654c4fb0db90c1e7888ec2829b04ac6e58ca90299049e093830695eb2bd40e08ade820733f40814cd199a209124e6c9cd055531b63538c6d1da9387e0148e1ea2e336ec67e8d3aa19b006486645f9864617e28b7c323057d45b65b481bd16bd45a68968a28887f13fc21f4edb84b63b6a8acc5430b5d43b678c8f2d0da943160b18ccea0ff3cb4789817ea0f313c48624d6f825603a46b74f7f82ce051a2ecc5010d4a17627b4c55f0c5a179a2cbc03f0732016477385969ecf153c1ca861b06ce42342c848a98b7a18cc2f44537a0fe14dc57243e780660f9a3fac575036a3d9a38dc71b21d914de29b8afb040e173c8ab8b1115fe15c462589d10346077c0e68a13162a2bcc2ba80410fc62c4c87690790fb51f8e1f680988e3745643ed4057807e00642aa839700ae0f521b5c079007e1c6a066c4630aaa02c406685d706d51c9625b8d068ce7193c38c466f81fe072c4544539836e14e2335c0271c9914de57d820720fe2b9457f8537034607740ef81cd14262c5457985398aea0e6400c855521d61e5c2ea8f688a6f173c83f8ae522ae00c457d817f1f323f3c58a853915722c6c13c866b0046155463c86730cde1e7c2e985370fc6164229ccfcf163600c47cc8b1502fe09e4150829b160e2c1429c866b87260e648b48a128a73196c1038aff0aaa14e48b686130ba6097c3358b1d06961fd458787251efd45b62cb8591036a15cc5798223163114e632d85550b6e1f6c39285391efe15cc5878227163131e60118c789eef02c47bb516b89fe3c4a8b4d1050129459e0d58f6b8aea010c7b54f6780863d9a696c1d71a59455e8ab8a56a2cb41fc58b4c938c82324a8b1c5751ecd274601589d09cc300b4730516187ae21b28afcafb04122b928aec2a303b63c628adc72922b3317c3cb481f8126207a8abcb17041a2bea8aac09922a3454457f5153812621fa8a8ca57040a2bea8a7d08d0b2d45362a285eca1b7067486d4bc5978a2f2a8a5ce390fd53ab61638eac8dcf0c3c3734441897211047468e468903204c3a986a309023312871c12d21c545261868333163d3c4e01c8f129c0b05c40b680ef1c09142e27880c50616142a8a3c2d90d320afa67bc30f13ce33da840c12b19f20d04242878d0f1e33646598d890dc51ea63538e108e97031423246bd861e34921efc74b0e9e1ea440686c10d7a13141ef4ecda08a13247664ee189e24202716cee11c59451616e8fdca28702f409e413f89e2031409f4ea58e1a14c222cc50909e211640968dbb0d463a928a0c50109cd27ae09589ea9aa7354c6e4513f8e8a32cc66c87c90e6b1b8c23d851a8007000c39a80a2a27b03bc1978e04a06b140c81a513b82560c3c0a18745188a336472f84851be905166a981448487074c121513996ea0d2c5c4415781de055a841c56521053fbe2b78feea19b153c8664497826a1ac419883028753125c245849f09223afc0f583a90b593d9e0c78f670b2544de27f836d07f944d619c80ad0df613842728421093e0572899c32306b2088c7e450b98d263652759c31719823acc17e46a99892170c645820086fb19fc280870d20ca2ff44f986d50dae036c2b483eb0d520df46a285e899bb33743e74faf88a6342c22a4ecba172)))) (q (q (ReplayFast.packedGroup 6 0xcf6173833b02cd0a3e173869901761a9435886ad051e118433480e106760b8c343833c851f0b9c358833b0d5a171c0a4830b02d60a3c35686a50d62134c39880c30b3622ca398c33b0d620b8c45a82c715a1171e35686b10fa21cc42e3828f9fce0cec173816b0d320c2435286b10d5a1abc26980e10966038419d82e3057603d47838667051e0b1416388ac8b8f0cec173891d0b8d1cc617386b106761ab441f8ec91fce1cc448ec2c705c62b4241fc30909ca0b9c19d91148fa30b9c184833b09ca02f406185c7222a1cc618484e501f2057417386990d4a1ac419d86ad09a60b8c7e5823b1f92149c64388c08b8f0cec35686a509a605ac451859b8966321a173c699061202ec35286b10d5a134c17383910b360dd43438ad90196223a19ecad906123f2c17b8bc1058a0cf45ce81cd019624722cdc6690d621ab4184869907221a942698375111d0e460788fe702220aea173c6a50d621ab426982e71bca23f41628b0707222c6c34386851f6615841ba8ae5162a04540e18a128723199c76584b706ea341c7f3918085cf13946d186a50d621ab4269830b05ce3f9c1ba86870e622c6a1bac4b7190d0b9e18584e51b4603c434c83090d4a1ab426982bb05ce0b020a2c4f7025a05146f442e785b60dd458d86851f66159c5728b1704220b9a1bac6670e623ad425b87611a0d0a3e5e086851f66159c5a689b3177d046e27b869d09a632cc66381411b721afa05dc0bb0d4a046c14788f085cf2c1457f821705cd0a3e35286b10616257208dc3350d621a944ae80bb06ea2c3c14786ad0d4a134c6f290251772044408d8ad5019626621bac6a511e10a3e84e88c682e72ee43768bc28237046c0888c8681db15ac2e340bb8176145419b84e501f205746fa86a50676029c8898de501da304c0048ffd06761a943588df50176145407c833709ca444c0768c1300121ab47f382611bca38b40ae80a90d32137428883751f96046c08b810d02e627b441f41738d321ab43588fcb0d5e1a9426e84d30a223b840b989270fa2166c75f839082e70b0c2778173149e43d43b0818508ee14ec1c883bb084614743e4877918760a3a770cfab11350dd660980090d621ab47f386af033e0ad4116854706ea05fc59b43758ad6159c17b40ed89ca38b419b80f902ba1a6435686af0d4a1374269851105760b0408d81170222067c110823b045a436c07685471f9238e438c903b06ea166c1dd86431dc102ee6fa86a5067602ec44a8ec9866e03e40b08e5081771a943588df501f21ab47f380bb206e22540b090251d922b42812c2c5124d02ee35280bb11293ff61148fc90e32191404a817f04363caa4f6cc1300121ac43568fe7159228bc5b081b713da43d45cb40bb9bea0cec0b082e3066e37d415a8c1300121ac43568fe709ca38b407c815d0152029c27084d31ffa02ec60980090d621ab47f386a509a609046798095204a3b1c25983071a19409604a8ec70ad63b827fec699200a1abc35284e109a608a410d81db1f9202542948f2b1e7741442f54f038f1e0d02764c0c3104d394634c82bb204a0b026fac4e51b45294e3768b1c93db1ab43528b3d1e760a345cb8e531739276e22f8ec882af0ccc0ab4907861e276c6fa47d78c3233323e1c32f1c751e4e351830d067e332472887928f3f0b54091477587b627a22a9c55322d9165e0218ffc8aa71dd410289d30922124c3cf85530f8646da2a9c79f0aa61dd410289d30922124c8db8c4b137227e44f8856b236627a400d861d0306162c015822d134a165c4d847c39e0646ca3cfd1b70aa608144e9808d09b6117426785c323663e443cf859d0b3618fc62583ff134a27a44f6839707ae241a3cfca01040a274c79183d31d3646cc2bf8f910aa61dd422d86cd139e26944dc89f913fa005482e80410ebe1d943cd872f0ff242822a9c1a3236206bc2a98a5322ee46c22a9d1b1034a272c8d881b1035a1dd404689b913ca27d44fc89f1052a0a8c2da8577236a278c4fe89e90cb6154c23187c30f3e1f5a529ca53134946c64e7916d040a274c8d891b3236f084c4fa51b589b6116c267838118a60eac20151b388ba170c2b58546a36315fc8d881c913e146c64d2853b03463e3a8d7c1b107811dd63ba916ca2ef06944e550a180b242844f44775a2ee0a8c14a820513a617248d78279046a08bc4f189fd137227c44d889cf016206c41e0877504c946be22e85790aca151a8d6c77f0ec545de102916113a545b610789caa2c3124c24a822f04660afa8a3c5bd0ace1b342f34c638ae615340e38c62a26b124c24a82bca25742342ca50f583c643d2875c45b0922121c1de83bf07da0e0286fc45b08be41ea850c39318a539a62bc8e68a0df06a43ac4e35873238d2734c45d0abe39a2830c03f00b141260e088f696eb116c22f802916e93da62498495057d3c7e013845f00f641225bac10f01bd2ce64dc80ff13491226243848881770044057845f0176144c27382fb21cd29e62bb88fb0f171e2c2fb4a69973229f41068b7494c329841078213040a2ce2530ca6114d2080c53c4a61840e08445304ee18d0e30ec8504edb8c9e115a5d7c39722c10bde5d78f1f157e0a2456c42f585ee0bd2735c0b701bd0da61cc83688fe30c3c3f84e4b869644aa71ac01921d5000600c800091a700544694ccd89ee42ba63cc70b1db5) (q (ReplayFast.packedGroup 6 0x10dc1c2858f07390b9e4778d6f118902ce35886ad01760c9c34c87d1001a1a9426980b305ce134c35286ad06be0cf40a2884d11461b0c164c12d1b86265474c88c0828b129464381019d7a129c25588c281671a6405d83270d5a1ac47e5819f1a321f4400684d7074e0cf4426839106be228c36186a50fa2134c0598c87094a040422a8918820304b427b80f50186358c3a48743028a24841648100828b25dc4df40f5917a230c27588c4816704b425488b90b362302006c35f01c21ac43568fe7017a1a6405d83270d86228c27b84d3001a0aec24780f51e0e199c673400d86be038405e833d0d86228c09684f70586003425284b51b9a32cc3e4902b118624848c58980801b0d7c07086b10d5a3f9c34c80bb064e1abc35284d30a2202cc0068fb30d621b0c45180bb06be0c9c3568fe709a6038435286af0d3202cc288800d0cce02f439e808d02891cf626b86af06be1ac448e86f184023caa059c0e10a8e1a140cf8f0701660b0226bc3910d5e1a942f385cf0d86228c09684f709ae02f40a086c309ee1a7482641018202014c6cb88e289af173c36184f70d3a134c7e1904d109a0d7c45186c3025a346c3f288c0874f213405d86ad0d4a1ac427283a709ae3c3439e8da301f214646098fe706a6002417b90371fb5135e1d384d709ca02ec39e8da301f2146487f8c1306a6029c0049037012a05fc53244d7817613946d183550a310e9e05d884d064e228c35686a50d621bac67988e9046a0e9c786856b0dba2fbc5ae8fe7051a2b6a1d3c0bb11d208a43758235109a0e441af88a3074e0c9c35686b10dba2e7c5f48fe70c4a2b6c0618822874f1b0c45180bb06be0e4419e86ad19e623a411483270dd60d740aa84d70de213dc27084dd09a614445ee8453074e0dbc202808d1d5e32cc3e48be3173e2fa428e86231335135e37886eb08aa013426b84bf123221bc5ee491989c2134c7a948e989ca02ec19380f902b9166e2cd88e912320b246b7459b92f626fa19ec0bb0e0e0cf405d8707064e0e441af86c3114604b427b89390b3602f40708bfd02821d3c406919113e640bc1b884508b37265c35686a509a6166c4474997909a0d7c36188a3025a19a4362882492731ab43578cf31df50ece2698477091a122c19386ad0d6213848518403033e182c7e5858b05ae0eca41fc2f71fce0a0a374c4b31e0d1b765e58f37176d12a62548dc287233a4405d435f81763a4436180bb07220d7a1d0cb5104fa2d2a1c8c3910d5a1a943588699064603c416c883f057612dc7f3868722190d7e36188a301760e444d0835f0dd21b741d08997096e20fa1d0c3910d5a1ac407882d9107e0aec6f284a5097a12dc7f388f70b62432449a8939023a1f2c21b858f158201443d183a089d710d42758ed68dbb02ec26986dd12750d7e4d086c301760e441af49a1864e02ea1c8c3270721265e09689411332265a1c8c3910d3203c416c913322dd0e46374884d0d5a1a9435884d307220dd43438e59111d26662538dc28337066c15f495782363b9248ec0071c0522ce07890db058102ee05d886691471ac442c435f86be146241fc6ad0d620c8c07882d9195e3f9c09047d185ae3f3239ec0f91b460c8c34c873d05760d4c28c477b85ae40da329d0550ac6194a36ec7070db9158e2b185611a0d1cf607c90e505810d7e16c8c1104460d7a006c53b09ba134c7838d07001a02cc1b88e5c8d871a9444e45c789de3c821d0c3a115750cf634c8e7885cf12d46434293843a2e2205dc0bb1099099610686c0803702c400d873d04c90a3e0b58b1c82e709f456d40bb851e02ec352817308c219a4361417382e60cd419e88c101760a4c14782e7067e1e3c19d81730d4a1ac419e88b51e1641040b5433d81760a3c14982e7067e1e3c659833b0d5a1ac427b9129018633746b188d715aa25647f38ec885cf05cc35886ad05860b1416388ad0d320cd47e6417385260a3c05d86a50d621ab434e84d3067a05cc352869d09ee0b9c35f880b0e9a171c361c68717921bb45f745c789ee1ab435286b109ba134c25b8375017a3f9c0a08dcd0256235c4eb83371ac10b9e35686a50d62134c145827f0b8e255c1ba86991fce0b9c1c845c79b9a330c893433d8586044419f83750f1a1e3c4ab87811966331c09682e909ee36146f442e78dda2eda149c28f14a62c3a147c6b1051e0c2c42c428f817613dc35886ad0b8e3f9c05e833d09ca0a3c6d182e70d320c2419d869d09a622941638b0705c6235c6e687490e9e064c3bd880d0582123c07a8f0701ba199c01782930d861cc610a8a568b8f13941478da305ce1ac455c80c3114a0c2c45a433d89ca0a3c6d182e701761a9435880e11cb63b7c451830b11650a3e147833d05ce181418484e506763f243819114851f0cf407c830909ca057414785c706760b9c39887d10dd614a429380f90d4a1ac419d86ad0d5e13842698ec9206e304c7f38009190e20fc48e81e917b2393479d491d8d0e30ec5ce483f8d0e30ec5f5861f17b51f4619e83090b8e03e4272815d1f9208a41288b9e8e63139488a45c7867a0c2427282e70676171c88a82e706121a9419d86ad09a61cc42cd868713422fba398c0f90d5a1ac47f38e508b8f0cf407c82e70d4a1ac419d86ad09a61c6429387311fce171a398cc870d0e23144d080c315b1171e184833b1ca1) (ReplayFast.packedGroup 6 0x2ee34c806706760cd4735860f0176087411183a302620b0c15f80e704c6230c46288a5117e22d4095842f06161ef2131c82b03db142c74a895882630cec0b584610202098c0f680c50262039c160829715710e8e19a8ce884c7118408082bf1f36039c09881ed918622947a888b482633aa476640bb8676019c0b580bb05a604c457f413398ae098a098c131118a094c45641318262094c4778e95133504c64908e95119d02ee19d833500ce05ac82c406780ce0cec73c817104523d82033c33b1cf20cdc60191150c1204cc1008699066e0cec88a813109ca137c73c86090c16410407c8c030176144423081711ec2056411d82c1137607b41d182d300ce038462680391dad0e8e171867d22a9019e03381f283db12fc81140bb867639e419d8ce1017607b407c8edf05c633ba0f6c6090af20ce419d8ce108c203842888c030d32445407c84df0262298417181d903da0b0413b853f0b520e8c0f1833b222a04cc0988ecb040208fa765ce39007602347658cb30f922ffc4494a618d3240dc53082ba98070ce419d8c029dbf07a40eb89ba99c30cec73c833b02e2464c19c8b7d0af232548208ce10d4a1b6a4ddc699066e26ea0acc33901e6056276bcab91622118c58d4e6b8df239ac37d4ecda2e22562765c4f1027a3aac06288b487c70f8c1f884e69d9315cc7b34ebd837e2cf275ac30b1d4b0d048ce878e9d33032c7754d6184c23582612cc251b7539e680391731cd71a9438c43318662381272ec78d20ed307e0568eff183d006e3c1801a9ae335c435d4e5b861603a48654e5982ca431a728c6950575390616c8cae9c770c0420c44539f62114a180c4e109c60c02716c7c91c57331c6598ecc9c071344700c4e10dad37b60068dec9beb1f246598df3825a41126f4c6a11ba704b48274dcd80e229026e1c0f119b92e465df821116990a2e1a68b9082e72f0c56d8173051631345f74dbd8e8a32cc62287c922e936e60068d569b470034747415f85b2057a6c2c7c719b21a8c18686e30d1e438a6b0c20d05d9356e82182ac9a2f1f1c3e487811966006e663801a97230d545c84ce794e62992031c2e102f2018a671c5db222d018e03181ee99bb1aac1948267165a0bf40ff867c999b05b458e4cc38022035456e4c99885e104263bc7c92191304e0b48eb2982343dc5cf4c0d8be63d5a5f5c06903ed262e6de8c0d10451ffe0b084bb210e1ffc0148984803704b489384f71bd237347578d850035244e27e8ea49007175448947a597be2d5c10a8a908907175c2e9898a87bb17cc34f84f30ba20f1424187a510060f725edc4fb1ab52f264d383ed17f9289e0dc8a2700563f6a5e0c1ab16cd2ee65288ad7041a2b1a5ceca4116ba070c5f14b8f95322fa45c2c20d17112de65ad8b9d041e2a5a5a5cb4b16a92dde29f915882e705cc5db4b5180420b7473843c198b60f025a7c39906bd27565cf85f793aa2e2229ac5350bed2d2e5c0820317292d1e5728b4195f6080c57f4b35971240045cf4b09971a2a241098bbe84db09b46334af580fe323c578d0e70db11e1e63c8200882f105c3c3418b98b6062a571cd17221d277e5ce8a97040a2e1a4eac205153126b64ef89d5040a26b2534ca6915c62bc41028a9295e32e14571c213040e29da56ac45b22812b4603f801082b338e40ac4acf896e2b0a530cd3704ed1f2e53087ca95871404693830723112b062808476957703c4091848d05752a16078816895030c1c6834a73832607bc8808a8093db27b45a347cb8f9629cc10a8b3494e7298c1058a72950307bc335823e87432b3c1d08ac2825f1a8c09783111ba638aa529c7cf1169293e007800901291fee07487fa93db2de41048a8493af001c78e49bf821e00a406e428d851a0a241458ac2851b2b4c1468b509367125424982ba9343074c6714999805605fa4cbc53b1c0126561518f2c92f715942d546978c161a5c80b491986463042483c90715ea2bc2483c9071612069c5744907835606d457148e9960e284c0e58b14876723a41d98d23190a23021d9c3b311d32c1c582827b04fe09f458d8ae51fde2ae2460cb0715ca0a1c55c4835907610d441a43b3830a443462680090765061601a8fe70a7e061245cc6ab1c15228e45181bf038a2d02451cb8f03762d3a411c4f7101e208c89d8753198e084c66648238256241a3e8c4ed1dae10d472047cb94c22d0c5bb820915011e8e126883c8ebb094c44c473d81c239ac15546c397f632622cdc5e5080913ae2808ffe89af03e41998e3a895313dc6f943b3853a3ef200fc555003e0d9a1d3c6fb0c721bd21cec56b13a20fac6298c4b03be0efa1c8c53b1f150d7e0db833d802a1d72173c56503be16b2164c56503be16aa0a5c50307fd051677c861081eb13bc86e813c81671a04686400d801a183c2728e2d067a213405d839106be1b0c451812d09ee1ab435284e109a602cc4cc8e991182229446286990296050475780bd011a05146438da501ea122c333868d08ee0fac1d9414b8e8a32cc62287c90296145c63b88ba81670cf4449400d867a213405d832706be228c36186ad0d4a1ac426986990fa200340a282c901660b0c26986a50d5a0d7c19e86b101760c9c34c87d1001a05141d3884d0722228c3618c87096a0b9c1ce88c31ade23b21ced02b1b4a3a643e58667117622b445f87a308ee))) (q (q (ReplayFast.packedGroup 6 0x340200dc69f09de0c3468b913f2306006c409474b89aa04a483546e38d460c343714743a0d211ea373c467018635e2371c0c30dc30b1c23dccc9067e121423d8d828ab710d428e87c908c332cc3d38cc71f42199c2e884610d81141e693881088c332ec6c4836318290dc61b88474873f2c645098b1b15e62b945568a57002a156c837426f9942468c685415780a60e7a026c4ff1a163c1c0268c0882a331742f3414f91aa0b1c45240cb861a2f2a033c7bb00ce055c426815110b2032c652882b02560c3c3a18d1b04961d146598c450dce1e3c0a785f1067e027c1628ffb1079032e0ab884d0f76054442c80cb00ce143427884610676209407084ab21fa0b1c3ae880910560c2444e813501f2359427e86ab015a029c444826f11321c244de8ad319ea139c17186671de2064c3be83d104c234a424682c084df0b1c12886bb0be61b84403415782ae1eec283826f10b21e8c67b426f8a0e09bc0ab84f10f7603c4187812b0f46203c6cf889d19ba454a283c15709e21eec187812b20121f5c42c4465861e417a0abc06704de20ac16a815688b3413c472426f8f7609bc1879079104909364079009049a22b213fc30f216e3972137c7bb04de20ac412827f10b204b4351830d1b761d14659878119b21e3c07c833307470ba4371833f04c21a3c852427f84fe03143dd806709e240243d1883d05960d0c3c78cb30b32331c715813d0e9642bc43f808d06c6173c225840084df1eec4158825113209bc42c812d0d460c346dd83a308b109be3dd826f04ff363c44e426f8d3e4024137883c818f141c71f40678f76019c063815110b1019e13f87bb00ce031c4c6892a84ff1eec063895900ce24ec0a8c6a3061a032c2788d010e8a1e0417f8cb30f1e3364371833f08f609fc40040c78f76019c4498bff0f9232cc23281510196031a0a8cbff0f8e129c27888d506520c3c669815120e617c404f824b1bce093447b446591261eec0338d65013e2ffc3e4859919661f1c3d584a709e225f442680cb1d32346c09e8465098e0d8c046889d22a622247ac8c0d10ea361c44c47418e820aaa033c7bb1126263419d806702da216482f89ed861e20aa033c7bb112626340338d8f10b126365ff87c919661f1c3c084a709e204b4351830d1d560bac102907280cf1eec449806706761c544f6816d17fe1f4c3ca87c9198e13c4530898d157736ac4154a61a0120ca43d18b1f06862c0c18782c311e23e6c34f86c1042e14da4f6c0f90676019c38a88930f762ffc1998d8510b227ae19980f90676099c8048d65026a09943d182d5019e3e6c3e1822d0442035455d8027005627b24c6c8d713d6257245fc30d061e235a406c12b025a235a3ebc6a313ce120467b87450f063aac3dec20505d51eee033889e8f73024c43d475d858e031483e833f090a3392285c12d0d460c343ae8d0088b3142c22c47a18a0639123c8c33b1af51d7605e8d5a8e9f03bc3a4c33305760afc134819d2295142e36287450e9232cc3c08cd90f721e3c175850b05d11d1e187908086df1004201836f1c251d0e18780cb21011d066c982a88dcb10f434646e1890a1e343c78cd919663624370426f859609ba348c0ad227916ee10d8b888b5305c458e450b8b76196c25584f10dc60cfc3489046897f03e41998d8488cf0ccc88a43a38d3e13c46dd830d0e8a1d3c7528cd9101a1f5c37242ed8f76119a137cd711ea9099609a832f2225019e0338265001a2082033c3a3097e0bb46d383a30196099413782ed00ce1184343850b02c230ec58d450b8f4223c48cf88d684df0bb46e283a304de12fe0958d1b19661e3c03383a79bca2264891883c84df019c176826f10550bb617683a301960e9c5ff87c91966031a176c3a705da0994033893b11da04ac68d8cb30f1e1a646f28ced1242448c4cd43a78746019c07782ed11262ffc3e987951b52226489186bb232e20f21d1c26510990bb6132800d224909961328da700ce35fc16a826510b213c4176889c866f1c0c69442ed8d32379419a8157107a4014415875d1d6a2262132c0671afe13c4132889310b2129c176887f1bea146a176c6a5200e1824305867c84cb09940338d7f0d3203c42788893113a20ac42c84a70a361a84185833521c5099603383371ae609846bf84f11126227442c84a70a3604b435087c70f921e046598cc705da09940a1432d8baa174c4c6426f82c233fa0f6c67704dd031e6e5882a8177084c3604067904a07b4063846100ce0314070832d07461d243dc85fb0956369c05d87a11012142c495432d8dfe098e3438c3b15b1031e0f680671bd635b413184ab128623c409580c719fa346a131c4ab101221320f6c067201e019c0f6832d04c6369c05d432d83da098c196850b10b10cb61d184f10e9e2034477909711ad098e0f682672012098c19643a3818a13c46dd81410256235a196c0c5095613c41968d971a7623bc07386bb16be1e3c0948746865b1d043a18cb30f2205041a1812b04a223ba14bc0f9066e1a644dd8297058107b607c904b1ada07b4131c2cb107907b642c883d1b761d74810413189f610f46ef41018d321ac419683a6817723c4285895c80cf209405d806708c2040480181308177019c19d919480cf118403380bb01c207b446188a5181e22c20f6c33b02d63b72098c1ed09e223b446b8c250a35) (ReplayFast.packedGroup 6 0x19481d869508ea0ef42808e528333400c44f4157879632841b6844901a243ea0a7c3c5084904be00d833b025e053c099412f803604bc36f8133067634cc38a89ea8267019c447412f913e35fc00dc33b02ae006c0b5812f1186229446484ef061e36ac82f88b4825f006c099812f06ee006c099824d025f04cc00d8199025e1af486a88d6825f019c4478199003623b4099895900e61d5c40c8823133a19fc28086a3101a22fc3a9878305d604bc1308cb301d232c46b58cf905860b2c347892110a6123c10291431a190666099801b02ae267c479841312bd04ce00d84bf02661af44154133826612fc00d893b08f623b2099c2e504f2006c133833b02d6019c44783310d7219fc58d8b050cb604cc0cc4331866212fc3e787d30f2a1f24663801b09de0cec0b581570e2a2982198c4bf0036019c44780cb11da04ac074830f1cbe1d4c3ab8cb31032208c4ce85010cfe30642f190451311006e0ab8331118623242778791116a1e4c18686a30eba006c458827d05fe1e143c18d0510261cd200dc4ef116a0c34351913f0eba02f43c982c300ce223c00d85010cfe3434252851b0f8e1e04285401b916a019c00d88c68663055c3c8833911261f3c3e48cb306621e4407c8067111e0cec19984bf1b0a1cec2338129066613bc33f80f9028220043a580bd1c3212d456083630bb112fe0ab889e86631e440ab8331067312fc0ab899f12b21b8c49d433186621f3c3e48cc7196613bc3c880f902ae019c447833b0666119c26a8129028202f444f8d8512ba37243338d0d100211dc25a83631c321cec2ec43318f2225640ab899f061a0cec38a83331795055e198833900ce223c065851f0c0a20846d7882509c220343e787c7188a1a744ab81570916108404f8df710551a764ae807311e1055e34e84d309de20343e787c91966050405e8cc70f8e31141bb89570d7e123c25a8667209611dc1b185d900e6239c4718157119d17664aa894f02ae23f228fd00301950ce619888ed067605ac0659003066a25641858b0e83db1bf42ec40cb91320ce406581ed112613bc44f8abb10b107b619c833b0e2e032c194816d163e27b444f414f82da36fa065c33b06721c5c033888f029e03bc19986bb03da032c24b84ef10b2213444f87931b0a0b1428f883d1b9e21d224bc0bd079f21643ae889e8197267c065895883db019c447814f06720cec38b80ef096e1a444498497026e0f3c0f6850104a21e8c1bc906d186225d480a825f174d07b607784b7026a07b41bc87c28d7703f4699889313d62164260c067113e006c44e4497878644f219cc8990672019c447814f096e125c35290070c1e1aec05e8159101a224c277814119661f2428e842f11ce13044aa46bb8d4a140427590571a19056619a80f101ae0f0c3f58159033a04444dd44978676125c6dc455b87d62fa224bc33b0e32019c447814f096e03646ab833509a602cc242c9391a910ce6033888f1bae053c28084b70d321acc23e867b20aa30620f6c89d0ab621fa0a7c33b029e0ce40b5905a829f053c19c81ed049a0cec0b58377114a22d41858335161d0dde277880d0f9e1f1c3e48c451966050406188d500e624aa126c8c311da256484e893a83db07b42778339029e203412688a5118a22d4185875120ed09360f684ef0672053c406833b02d6019c44787cf0f8e1f246228cb3049a349403983090d3239ac1bb871916390dde33f87a919e641140a08951017a0ddc560424d83da1f3c3e987950f9232cc277814f0672019c447833b11ae340440280bd0326412c1698699066a0adc2478e6b04d633cc2758e97016507b60a783391336230c4768e5b12b1053e19d81ed0e2e0ce40b5814f114a407c464414f867207b419d8717092e0934373814f0d7a12144a2414f8f9e1f4c3ca814f0d750936033888f1996201c45288c9049a231a403c7cf0fa61e5480488050d7a268c80e8928900b23bc80e88ce892f0cec0f68717067205ac476901f133d07b664f833903da0cec0b58067111e0cec24b87188dcf23bc2428940892f1acc28090190c1e1a6434b847d0cf6345460c8c0512ee113c58941ed86760ce40b588c311da03a44cd86970d62019c447912503da24ec35990391a2a26042588251100d07b6358851108b6140433f81ed1abe30144c4809314ae1b0c8874339904a0cec0b883310e2e1e4419c87cf01f20ccc24b8d85113d125e3c88858867325648a4899e8663209419c833b0662224c27787cf0f9232cc3738d6310990ce619d8067111e05c419c80f91c4e41043d48f611946139433f90390152359c560837b02b10cc60b883311a2208d424b44bf89de0cec3e787c919661b9c2e384bf12891b9e373892a90031234250874b222519b65168329024f2cb409341998cb619b207dc0fb03320af2093c6b5024e151a3ebc52917a91eee6178c6f17b513062778dbd1a0111ee18790d9058e030c260847a8f4f199c61b4743895a146a393c5fd19a110962128dfa8ab713bc2ad462981ae0de2262c6290e4e1fbc26288048e7f0b1c2588d6e88fb33cc80b414d9b960534659847d18ed12160748eac88270c2c692441188b645ea08dc2c70e8504161c2869f082610443d6873f023604142428d428f4704d43e143c381a2035c71c411b88b6131c1e1811b09cd1df61b984748ebb0c3427786a3227e)) (q (ReplayFast.packedGroup 6 0x3e422d850d0d32031c3a491a906da436c16082970532320a060c0db06f102a6048801b000601cc03380f909f212cc42c8825113a0304785833701961e3c44c901d1079024600d800300e6019c054804c80cf0ccc25981610c5243440798e38809b006c048804d1b4e2164412889f109a019c18686a30dc1030600d80c100e50136048801b00e60ccc07c800309662164064889d00ce1a64006919f18663884333804c8123006c039833301f2000c27c84b308b6143419d813501222fd435983c91586039c333867b0a8e067c34d8ebf165a0afc130827105860b8c26b8c3106f207cc05e824b06861e3c3bc8291109902460398d65026a0ccc07c8003003613e425980910896039c8168fad0606158c82a823504361952073c4f90966116c286902f1e1219b2048c07312fa222400d833b000601cc6b687131836359404f8135003612cc27c833b0e2614ac211850d104a227444f8899109a019c43a84b10be60b1c082407380e60244355801b000612cc22d80e70c5220ac3dd801b0966000c8bc8889003622646d3827f113d039e04880730676059c415801b1b4e0932048c01b0122403c073882a812320ac04880e7913e006c09b889c812301cc001801b09f212cc286833b0d3202446bf90e12012374412f8cb708222844053c825107a014c43a409180e6406430786990652000c00d84f90966143405380910cce039c05e889d09521e3c1d3884c81cf116c65083750cc222ca053c82b0006006c19d81671ba22274412884d0e7e21d2048c699205e28b423e407390b2006c00184b300e645e46d3882b113e0b1444c4073814e02440398de5029a20aa053c859113a0cec048801b02ce051c38983350d32203478590630d421d4c3c78781014e0c2c41540cb83260cd434c82c120963c243308c85190d029e19f82e90586098415d8cab01ce331440288a48123006c807807383da20aa001c01b00060ccc27c845b0a1a02444be813500e61aac27385cd060501ce22d801b09f2024400181351aca029c065897d00e60cec25984f90e2614ac211887f1132222444e83dd113d032e64f8be120310246039801b0196369c048887f10b22264444888d113e13d409686a308520f142f9918f1026205438f87af08fe1032048c0cb0036000c19980ad21a2369c42c889f104a0c34048884d00ce046a048c0ad1ec20ccc07c8c1f20ca024406d852901ed032e06580730036000c43f88591132222444e80c909ea04b4785906308520f1476886a10f5a1efc23f840e8197000c06380c98036030619980f910b22274060889e818f1a6473b409189f212cc33f9065197a036c0698c3f09ca135a039c0030036031c0398d65013e0ccc048887f111202a403380c91b1621d48a9814f0f6604f2064c01b0006031c03980a900ce21fc27a889d22a60bfc09e40a99aca02a40538135066603e427c845b0a1a099c7a786790d02049a063c33301f213e40b090d101e6047c71c407380060ccc00d900f00e5030618686a3025a3c2c831878f10261e041d14091815a181c2228f0080e721fc42c889f061a1424351812d09ea006c039889d0e1240445028889078a031c265878d0e8a1e14077834080e71a8c6e94003819601cc41582cb0256006c43f889909ea04bc44e8da71a66227c426830f04a21d1c88d8cf91b3e26bc06080c90be603ac0488002825f006c2598137113e40646f285f10c1e20f44448253085204ba165c33b02ce20ac03980cb003617bc21184b310fe22641268da7203222742f88251025d0936232889e80e7032c00d882b049a369c0398de5029b006c44e8859113220f4129814c80e7006c44e885900e62092126c82b05d609320f6c1ed1139093619d80cb0036059c0a387131056227c40688bf10fe13d400d8859104a0b2c12690fc8197006c80780cb065220ac19887090132454c54d830f113d0cc644e882b0036403c09b889e85ff175c1ef413789ee04ac1878cbf0d3e199c64180bd194d03460688136819720ac06582eb83da2274699889f10b2203445f887f059713d44f387550f1a1d1419f8f27028107b644f801b197e199c64180bd0ffa2162065c01b0676032c7bf870303da2272162c25119ed093605e906481df03bc0a141ed803607b447988c900e6257a0f6c80d003622fc34f81ed1e16120422c41ed917e235c4c588b482b317cc522414d86163c2c78140739e161d4c039412f8ba213dc31584610fdd03be35187bc81971c247bf4067904a030c426401b9126019c447812f00362162016c0b30a8d006e065801b029a03bc25b833b03da1a640ac8d5709a6003423882d50e9e00b40914159829a07b40ac801a83db006c06580fd0981032e0978859029a032c6d481ed061a227a0f6c01b029a032c6d481ed1a6604bc277801b109a0f3c44f86a30f2609f416282ff107a1e146e78d050e8621d20f6c12f092d055e2248157226d05360a6833b02da006c6df8db9067640a20a6c12f00360cec0b684ef0196093446b81ed12be1fc445f814d1a9e0cfa126c0cb1b5e006c25b833b02da03c444f84ef0f2636dc3ae41998a1e1a6c842412f86520664097833b02da20ac1878b0e83330664065412f912613bc00d8133025e1a446b2809f026a144c07884b708b622241e1813709ae0de443f84270a3a1f1c3d58def14360e0c43a84a306e6) (ReplayFast.packedGroup 6 0x1041cb90e91ee9142601f80a2808f2fa45f68be30c2a011c0378651113112ee0da8bc314560a542848ada892f125c1f6821b09762f720f4c07f03d22f0c1438e1515b5125e520849717a514265db87f90cb63a7227cc4cb2202466a27ac215153113ce1088b9e89e30f4c1fc802117a6068c1cb84f117c6189c8a790cc89e300640d181d316e2010402c87290e56317c3cd83670a66063a265c2131531125e7b890cd211a125a262c11702e1130e04c847b953211ec5f444c1973e42b45f444bf8c4e0f0225dc0c1156912ce5208bd31ee212c600c854f20c23b9c7bd44a9910e21f224bc61511fd12061118bec88fb15ac4e84431890210d4218407780ee01d423e448190fa10dc436447f8ad238a223ec5bb156911ee10a8b5c88cb08245ae4433886621ea230c209153111661118b708887115c5ee44299fa60b44006430b885225941858952861f0c44187894a86cb21fc1b2887488530c3c1888946884f152c8b1440d812622021efca4d14b2118c52e43cf93e60fac2f742ed8a7e15142f340ef8b961ada026c84d05da03cc07780fd01862b6c070891d1c2a224c54c85011402280c0a38bfd096601345ae8f4d042a08245f48b890c8e41546288fe507c21aac5fa8ad502ce0be41a783cf04f62eda1eecc190db6439c59b40dd81ba435c7f043d18a6e2c5a1c2c3c918924444180434195fe295c1078ae485db03cc449870d06ed098e58b873115c903ce13180ef01e60d0407e82ed10910ce60138dff01290bb65fe804d16ba0ce448e8e151532024c10a820905da21145f48b8913e6112c1bcc5c31bf10ce60268b5d17fa269c1768a9917920262176c093042a156c422426381de03f407980c315b6224c48e80e1028e2ff4026842316ba38541318f4d15320d3c10a820917762fa45c482890c8e17ac1f085c321522fba131c0e1009a2d745fe8423096624740018e1515320f1410a886b10d2306c6948ec517d213dc70f885d10ca21841f58f710be60e14262406d804e01b2079c0ef112603cc131888f095613c406282ec84c7098c38780fd09f212cc0268339123a38541bc83c306aa0f421bcc0fd04c60ce448e8e15009a1c3c1bc83d18bde108c25984f915ca295c10a915f1f52170c82a85e686f30134259870f0a1a0d5429483dd14ca3b1c81790b28673013425984f90e1e14346418c871faa197c3308df91e3629947258f2a84c7000c49780f381fa030c07980e104c503ce07e84f9096601341bb870f067217ac04c8a6506a20d541bc83df01fa030c026870f0bd60264221891d14ca0d5479580f3096613e422d850d0cce39547ea820104ae392c16282f905f61e9427383d11eca109a1bcc0991106295a19cc0fd01860ddc38780f3009a10346e885ef06f2247470a84290cce3f5472b83391bf21e945328257084f30d40958427113910a602684b309f227cc7848428867303f470f891d1c2a3f5472b8df914ca0d4412b88e9108103ce02684f902c60c8407c90c501e6328c19c86e90bd602647ea86f088872afc56b821514a110a614183eb06a2299219cc1630bde01341bc8339123a38547ea82011bf23caa1bcc4b3134e0fac55f8ad706f208541058a51075e2b1a176cc3b10a20bb442744279aa61f92212c99902fe00d408e44139e5a1046283817e881f14fc8a643cf97862d341aa820f171903be0778892860f12dc69383070e490dce34d8a3081df227c1bb80ef1a722092077c3cf104a21341b980ef111e1a1c207870f0bd6226444e80990ba619a48a98aa4881f02643438c3b22a62aaa077c37309f204cc04c85eb01de103c44080930baa2a4a077c4f9026604ac43e889b012603bc5d884c286e70dcc44e840f825613dc34f8f5510161d346a5898486e712ec1b98898881b12cc1b9804d09f614341a983550a520f741efcf0905050f767ea902d1bf20f560fa8a64879f20943ff882a879b2d6413d8bb2878b000c049885e87872994763905518a10e9e087907482af04140ab43a3949e3c5a077c5d701dd0e0e001897086ef000c4334375800625ba1b9c70f1a510d0607e834086db20c4029885c86d3000c4a4436386a20d0e1a78b1c8683223c07080c515b50cfe3878d448673058c27c86e9064a03ca19bc69f0d42257a198c4ab10110aee25b80f106ea343434a866105750bfe00188b685d72a245c6820f1699066e34d819a85d300cc1fe42e38a063c8a169c299207e404a066c02301990b2e101820515ca39c452b42c78cd601ec75181ee83eb026427f8f1a822304440fa42c58ac616aa016c6af09a612dc06c802c852f1a7c7aa42918be63262145c709088a46aa13fc44d076d09867a0817e84a70b4c85c425185162c3a126c2d30d2507b6281859a830b153c1b4414f8d3245ba075c27d01d5053630d8c0a826f0c8c720413382ca3d8a097c29b0309007e1ed801e824f18bc8a3411f853a3f1208dc01907a9041625b862881ef110c1e640ef89e60f7a075c1b31eed039e2a8916681a731b436a40cb8e0a17e2064c50f2069031e2fe90910e4d03062058a78815304e41e58d30812303c43cf40738fae2f8a033c29905f90136693919880370be42734003826601cc001801b0966019c02680910182031c05491790cfe419468580d300360ccc07c8859113e226443a914b061a30bc444842d1789031e25980c10666))))) (q (q (q (ReplayFast.packedGroup 6 0x3e048d682cc821b011c2af872121122dc45208ab50a662fb40868bdd0e5206a40d98b5d178631d44e4915d0a82324c6848c4b0d791ca62058041008e3e043b2872f0e6e1d5c051839700f201dc5e98b890fee2a62086c10d092f011c6ea8a9900ee01047c087650e5e1cdc8788497014514ce023855f0e4242246398533184622a2299c5790b7a18446a08b2e86cf011c394872b18be1e6c0c7853306ce0f4c4544721a1122dc45208003008e2e7c0d7872117da41743a4876717ba1f143ae8be30ea615242b48f711ef51d76023855f0ea7011c38dcdd505c7011c4ea8f4d1d360b8c38d472196e242243a98a41173e011c390859b846a2cd42cd85f68e43011c2af872109e22f723abc04721de016454c801700422d723a9ca41173e06bc0018047156a1d5c5f1855f0ea62fb482e87490eca2f7439787470b5a0e444bf83f307de275438d8f4c8eaf2e7c52081af0006011c8d784bf0eca2f743978dd50eab290454c8f4d21e2312c7b8475396fa011a3a8c3d30736010402387971c6a1d945e9872f07f243bc54c44f1973e011c11a8e2f166a13c42fb474f815a05a2390c5bd082a15e43908610813b02742f5474b87a60fac28f47498c3e13e23a3c3930756418400c8bd28e8b0fcc512473f8a761cfa3a1c56b0bd9194e2468652895312a4448473f8a8217b20c2c01903091c7e2b58e710e3e151a11ec0031061051611e81448e773d748664735949e04ea398cb7f158e118c5c34721864e0d6416b8b7c8e3f404c069404980920eda38ec205151d1c6e2e18f190306001c8888fe506b20a8c68e46fd9396277410789aa812f01ec04b46bd8a0638040a545bb8b9a27722cdce711d0e008228eca51151a118c54b44f3892a048a04ec45309e61344270809c89e717a42e084528947301404c4481a2be295a0d2cf050dad063625181a516c1011e5f4818d008e120410b8b9f0426446454c448196ba2fa42798047042e0632023d19b2242011c5c48be9031a1474240455b83961bf228ec61517c627241068a98808f06340239121039a466a27ac1d904720d62023d19b031a088c0c6837722422fa45c4825b041a2a644e480310dfa2f8c49181cb0132011c52044cb8afe25ea260c59b172e2e340e58a2e8417156c59e8a2f03862e5a0f4c019002a2a320d8c005001602520c6cbe9031a2e7c0d884cb17d22e7c88c90ac8363466c0c6c18d04ae06c20c6cbe9031a2e7c265818d09ea2fa4858818d831a2a640f48be90362082c5c28be317d2185410e8bec841709641ba418d83d22fa40d8818d03ba009c1d7911e831b2f8c2a58b710346082c0188e4d156a13047b5861517da063404c44c194823dc41cd87e317b9082e5f18b7116ba082c30a851d17d9125e204839308a9082e2a581a30132082c1e9818d17122fb42da849683d32fa40f48b9f099607a426084f5a232466a0f4cbe90362077c5ae81e909e907ae21b886283d32dc40d881e90b7606c45f481df0d7907a60ef8b5d03d6290400b8be90aae068c55a820b171208745f681e90eb113e662d905c898b2e047a28a8e884f1ccc39441b1898a2dc438d8be303622e7c27c8be883632e7c52081b100822fa431184268e3713145cf8be90426084454c8f9916b9128e0d284a316791c4e02090ee898b131441e46fd86862f0a086ca03140206a40db81b316ba2f8c5e182c90afa15ec58e834f021a05c2262c6fd16e21c4c5208f9117c606d42628bc28e27000c0d98bc3163a0d3c43346fd96e22d7489881a91482131658e834f09891bde76b888e8de329bc54481b314111ba60e581b716cd1b9e2698e248dc7135471e46e1836a2f0a35fc16d07a11af61058b5c8d7705b48b2438f88aa0e3c22b466d843a086433646a396722792336cc1d0cd91a760138fb48d2b1a548b48b668d2b1a540d4912d16991a5650f81a714651a3e3478bcf073628da347c395072e28ea13ec68f17bd09ee13d8b4904fa2afa13dc27b050e2b32328c65117ad06fe0df8b57143e072c5a641bf8d2a06fc0e08a3a8d2b2ef40e18a328d271cb43f446919566292410a8aae8d1f2d5c1058b828cdb439c37b466997ae2d5410a8a8e8ca32e041058b548c5708cc24245f189f6305a2c9c5750b25128e0d48a2e823307440e785f08217046408584a28c531adc7eb8fe90cc60ab473745fd8aca1c822fcc16f07a1039e5728aad162a039c57945f19f460d62036c06d03ed17be372848b1d891766018803908091746245848d0b1639d22e6c553135503062da80c08097012c05745cb93fa27a423189b88b37166c51d81c51779166e0e481c71465158e1088bde8ab7156c50f81c916ad156e0de81bb147506968bf81bb034a28a22a8cae504222c5a258c399096114ae35a90e6875316f4319855f0af207ac7c48b2f0752350420d861089770874797418d8a960f4c10e8b890b6e14745ae8031031a068c7e7817f18962fbc5e9822316e215d425d418d8a3a2d7410e8b890b6e0f4c2958a4104462dc42ba81dd18962f4c7fb8bef04462dc410e8b890cd6089c55a8079031a1d7c3b5879b03f61fe417286dd025e2b6a295c22316e214ac38d8bdc8a570f4c1f6851f9c6a2f4a28ec21d2239146e2b98a4107a60fcc1fc8bdd17a63dc430d854f22564332289c76b0f361c740fd87f901620b945f78c47176d142e2ae80250352) (q (ReplayFast.packedGroup 6 0xd7c7b883eb078901de0238dd51532077c232403f811e024c5208003156a00fc5b881d717c601dc5f6809d17ba186c1cd840b12c230844b3409d80ee023c01f8b7103ae2f8c0e68b5d1482005c0d1809c80ef023c22c803f834600fc5f18a4100ee2f741cd833d0ea23c5203bcab500ee023a01fca41156a00fc0d1808f0126077c5ae801701a62f740768bed081623ec3b2872f0e6e015405280fd163a05240b540ed956a023c14980d317ba290404781df16ba005c023855f007e068c1048a9911520fe45e9839706ce0162069c08f03be2d7402381a31482375424b8a9909762fb2047c08f173e024c520800301a604345b8823b17da03b45f181c90c3a2402076c08f021a03b45b8410d8126000c0478a41173e06bc41840d3811e2e7c0498a410006011c069810d17c60724480861d17da08bc285410d81a6023c076cc97008d034e5208ab5007e023c5cf80930006011c5b881af1202034c5f191af0c4e18743b28bdd17da1cbc3aa83f3004238bc5ae8569002e3dc402c40d394822e7c5b881af011e011c5be810c811f034c0478bdd173e2f8c313809306e9034e06980ed03a608b459a40ed808e157c0478bdd01a6068c5cf8a4100062dc43a484f117d9023e0698b9f0126000c047823b17da03b45f1861d10c903b6069808f045a023c0e98b34811f034c5cf8a41008e2dc40478be303e603b43a58f2281db17dc05fc07b1d45023e5208b710082011c07680d303462e7c08c8bed20ba1d9439781450b86021468485e904020fcc1f583ef0d562a647a681e90dae023c39180551afa02fc56d4145966a17dc0f182c6823316f42bc84150289034e5cf80930006034c5f1811917ba189c432411981a62f8c5cf8a41156a00fc0d180930006011c08c8bed0c3a12cc2b9896b04aa15a41f5876d0ed21ccc3ea851b171216e403c81fb0bea36b40504119823208bc02385bd03b104660698be3173e290455a81a30006011c5b880ed078212fc30e8bdd17da1d2c71740d38346034c0c9810d973e2ad45f680470abe290401f80930006280c5008b7111f61d243b28c5f17ba1cbc39b876d0e8e095408685c31a1217a428183f307c22a64123807511a60c2417a80a30142349435485f30d4a25b2086c047171217dc03c83f30351034e2bc80470b7a157c0868547165e340c0698c07184618ac308410d8af2011c2de8b9f0bee2cd438f8b2e8127046412d8119021a08840868119042e2e240498119148206dc2ad8be2836f04640868c89008d024e520810d023206dc55a81cf17da024c5f1803f04562f741cd814d0d261d5a115c1b7023229040868ab5039e2fb40498be3008e375454c80150139024e01f80470abe34b41c98217171201e40498bdd08161d5c2138508812701e41c980470abe00fc6ea83ab15322f4c0f490f10e5616e4104809316ba144c0c1803515b5073e08c8223021906de12b8118813b290455a803f008e02741e983eb17a63dc439d4119821a29040238b9f036e04640e781bb03922d745f180210afe18b431f8a9917da2f741158ab5045a17da115c56b0c2600fc03a840b01461ce43da809308720e4c2d741cf821a073c55a8b9f008e08b411b8b8906b208141688a991ce22cd20e7c119036e184c5cf8a410006011c0e78bed04aa1dbc3b6872d0e6608ac5f184b32176312c5ae801720c20b8c3aa422b807e011c2af863f17ba102c3ab80a307260e5c03a8bd315320fe471441cf807e184c00180470c6218b45ee8be307361d5c397877104a9046608684f9034606dc3098b9f021a29040018047156a08ac5f1811917da196425983eb04aa13d43b7872d039e2d7400b820f20c22a64171c39308fd073e2e1856907d6073c01c838106c20d6475b85ed1a660c940b44119845604620dbc44f173e29040db8be3039204341718bed0c3a20ea28dcc51008d142e5c48b35040a008454c42e3845e2cd4023856b00420b8a227c10d089e13e6116823706b2073c59a444f973e29040db8be30392000c55a844f17da15cc30e84b304aa1dbc3b687df0faa13e45ee839b081614d47bd44f9808e15a41f58c5109eb2e7c04c85f6889f06dc08c810c83b32e7c02385f70e8a2cd208cc22f02322cd20dbc10d008e15fc2af8c91008e157c086857f036e113c27a85ab03b2043227acb9f17da2f7430f80470abe15fc55a840b0456245461085ac83b3076411b8358889f011c2af871b0457074c0ec835904562cd20dbc04709ea325a086c10d04b604343098b711482000c5cf81af036e13e45f641b796e229040868b9f036e2f8c0d786130006011c1e0859b156906de0d78003008e18b431f8bed0e922f72086cb711482011c8448721021a2f8c0db844f17da142c55a821b171214cc54c851b013114ce1048b5d0126312c28f450b836e010447d84970eca2f74397839b0ead113e1148a41036e010455a807717ba0e6c8ad875680ef011c6ea8a9900ee29040db8041008e1e5c19e876507263dc439b83eb0353028c204844e821b1c848448a4116e20104023855f021a086c5c4822917da16e40d48bdd0a162a6403b801504122d740c18c4b006a2f4c56d83d70a262c743af834f1f0206cc5e1450b808e0084726809916ba00cc1e9850b17a506a6023821b1712157c0018dd5153208245ae8d9b030609e401a8adb163a0d3c5e181b301fe) (ReplayFast.packedGroup 6 0x64e25b87611e223ef439240b7896e34cc28080f106e632ac0c98ff3057e02dc13a80b9093211cc27584711b9e1b1c2a38ad5079200246f843e7858e224a079c5150e0e03ca1e0c0e512790ece55f8b5308c62d6a1ceca85057d0e1615880b705550cde4dd8e0d20310496245849f024906ee072804c814b02940dd8a0f03922ba2192ca471486118c50642df9242233c47b8ee9115906f60728920837702940de81bb142908263588ccf06a632720f4cf0918ce3c1a06cc8f71282163c49a40b383d20394016809185be036425b82671cf6024480482a901663e3a0f4c3e7005906a6168831706b60c74388402d913a07a401681a9058e37a447241e9876600b642c802d0352337c0f48da3113d07a643f87d1113100b6104812b035207a4350904f19be0394016898e83d308240d4895101ca00b40958337209d00b616f8323123203c419280d9096e144422d8587005a383c0488699185609bc6f2860f0d02073c0f4806e84130e74163851505a2109c1e08209070a1f44462438583520f0445e82098d4204ac27784af13221f3c1048da50f8e1f2405e86670f02331c22c8384884f05a46a8439d85a20f0466f839d11910f061e08e2d14a50f060d48950852f05a414b426f86e6430a0d4c0e50352075c1e041a98352216444e80e5096e09bc22781b7895a21d20d4c859084e06dc0d488c70b8e250a0d4c0e504de06a427790bf0a2d06de163880d118a06dc4a04427858e203444e82d101ca09bc35081a9084e1a8427781a9095a432410487c70f9202f43c08cb3198e0ab475784599ac21b020d4c983035222ea227cda50f4e082221cc2131729109e33384ad03e50fde53f835515410e0e18c80cf05be03c484d8ce9064a07f466140e5911e0e0c60780e4874b140c44240e5909a0e0c1d283f707ce0b7c18b8cc119d203c4192821706b21c2c0728adc87ef223c1d283e7094e13bc28a8d7f0f6e0b7c133831719ae33042ff8e7b19d203c44d987410b0e085c1ac87111b8607fc7919013183100a6015802905610f9e163851518250e9642c83e71d220e921f3c85911320f046a0888f17fe1f2466390bd11390f061d2885887670b1c46b43a5870636b444f4383858e20aa17fc77f05990b1e05d837684cb1c6401f41eb8c2a2e920afc25d06ad02ee0af80bb0a2a05c400183a504ca333c0f5426585fe02ee1c1813504ca02ea061c353212502ee06182c707060c843858e851dda02ec1d942c7904a1f3c3e383831aca027c4be8899058e227a1d9d0ed06d3026412d8f4c866314048768291966a2bd47a640c3913a0e0c14883a5104a1f3c3e48cb3018604f43f284c70662223c7218667026a1f1c3d58d65013e0da48a94291870620943e787c9196613bc14880c30fca3624263897d113e226423c8888852320943e787c7017621444258d6512fa027c1488846874b02ec4264383904a02ec42685c710b10da621f8d0b11123d6443a42658fb235920f5c5c7129106de3e787c91966171c3f2895a817707ac05d8da903d606dc28a904083d707ac09a81b70a2a119a0f5c1eb036e0da20f5c265074a1f3c3e48cb3017606dc2778515025a07ac0a0867f0a0202f4686848b091a119c3d48db3070636c43178ddc84cb06dc28a87150b5102ee05d919304c90e0e26a8d2084cb14540db8717163a06dc28a8170817702ec0db851508ce135409484e5074a1ea42778515196a1f3c3e48cb3028202f44478d3f1abe1c5c7e19038817702ec0db8382817706dc12f83a50f9e1f246598cc7036e13bc28a800301f2119c13281290e3241040a18b9f129a02ea1d2c003036e206a192c26b1ca106de16881b7064a0e946ae889c874b3a7c1d243ab989646921d2c82510b20b441cec4ef0d421f3c3e48cc70d821f1c3c084af041202f40f98667132204b46b082ac870b0b4415641b7836e22621bdc36318210a4e1aa8092836f20940db8d41063a21640d4889c836f226441281b705250dd603e8734850b0f2c1c240cd850a03320ebc25b03ad0dc60e484b0846f19ec11b41d583aa1a721b3cd33159d0d8646f8f6e86bf0fe423f417384f205ca19ec1a3144d0c461ce8380861f09e41d942c7852222220dbcd8f0f9e1f2465984ef10b204b46f981eb028221fc33f80bd036e0c9416880f906e60b1a149c8251d3e0a4c44e42e39d8e3f9453242c79b6a2da214bc71116390a4e3e787c9198e06a414b885a84770f1c21d8c231c2e377a11bc37b158108ae07784e6842b0fdc1f34209a1f240aa0f9c4ed197107ae447812d1ae907a622d84b701b207a486d40e5817a03646e580e5111d07a625a877c83b314dc59541d78e0a181474783271d0612142698652839f12d41b841b789fe40f20d7c07f0cd906a685f87ce82d72ff44474145a2a6297a081c00311c103a609580e9020504660128758821b3e14122410389563674062810281db0e9408540d38a7a3bf2052ca111602070c570409d8ba62af2047c973061e238203bc8a511920c4445a4053942e283c10a8a06808f21d40298824807f023c01f809304bd00fe047803f0442023c049800316e2011c5ee807717da02745ae81df17c6186c432409d9482068c5b8807717da3e043b2872f008e2f7402080930006005c02c81eb10c901de01f8229011d011e520808f008e00fc10d8b890126375454c807717c6))) (q (q (ReplayFast.packedGroup 6 0xd4c161851502ea0b7a01ec51500be024401e825705ae08240b489fe807b017c1048515012205a401e8d411d021a6470e8927013e0d440af8afe813f35043589019063a1a6470e831713fe3dcc34b821d013e07f47969071221a0f0204fd165136e241a048c05f1bca246416c9019063a3a046a081370446037202fc51500be3a7c0488c13062e1aac13687a905a2099c4d985ff198233a466b8d3301e2223c2c384a709d22ffc3e485990e82426c0ff88b902fa151a048c05f1d3e1454609805f01220e0a02fc2c70a2a027c0b4805f18f20b1c28a809f02d2017c18b803d04b60b1c1ab82d7124e213c41687fb104d027e18b82d901ca017c28a809f0d560d9c280870b0db2336c73e8e850c820a1a04fc31705b203c413980e5096e03f402f803d013e0974742835702ae349c0cc81a91f6610c4782850708ea02642068eb7017a043c088822d01ea2a345048a9300ae292204fc05f04b6039425b8413062e0b64078827301a2017c01e8359014a133426984d509fe07d42068a651e1a18bc31e8a670bda15a423a80bd01ae0b1c705819d067a091c468809f0fe5029602f831705b2039425b841301e2064c208905504e60dcc39385471c9a07fc763405f80be0c5c10581f305860b5c1b180e50a0241fc163851502d20d740f484b5058e14540b480a505bd07a628086ab082607a44e186cd07a907ce1058317058e145402f816906ae095c163851502d20c5c1ab80e50d66140414b848d091e3f641b98e3704e209bc69381f284df12d42d8826f22ca457c06c84a314b50a5e163851502d20c5c1ad80e50a021aac20981e90d9a270c0fa826284170b1c28a805f052d064e25b844e80bf039402f831703260cdc12b82d906ce0d6410588cc866f039428083670d560c5c16c80f104e6145414483550dae0dcc64a828781262f0c5ae8be3021e070456d8287105d0a261b382d9096e03c41ac820b0246035c20883730a02128c60283c2841714041b384b7021e30c423986cd0821064e072805f0a020d9c18b82d906ae095c07880e5096e0b6418b8373058a2c1c58a8ae5038220f202fc5150e22039428a82d9062e0d6c07882730126043c02f8d0f084e110a0afc24f113500f601e80e482730dd463f40dd862e1a1c80c800d01e232bc48c8271045e1614181813901ba3c647518a6881bb2cdc7638c751e2e041c7a482f718520362059c28907563f6201ec03d00cb1ae4059403d8d7200b405d83170d7200f416b806502be1fb406e4065862e00f40328e85007a0b5c032825d0325037669381a909a603720cccd271342168c20390b50415064e18b819319cd057e032803d04ba0b5c18b86b901e212dc139815f0332349c7d984750a0e0e9a0ccc15f062e00f416b80f104e6019435c8e8502af0b5c078819b04ba0cdc532809902ae066219bc4b70c7a3c340fb8ce300d2043c730847482bf0c5c01e82d702be01920c9c63d1cd900f618b80651b4600f416c8192864715441bd41938a2a05a41bd84ed0326104c0bf8f2d094a00c4789902b09fe1f246638e2b131e42bc15dc21314ad064e1bd824b06ba0dec5728211162e064c31e902685272e445c6420b88e211d426a85611f59064e2768929215e202c8be88ac807b019428a803d02d20c8a01ec06504b601940c98323062e03c41398359096e104c0688099062e184c35c8a651d8e1cfc4db8f0d0b863d1c5bc85ed20aa15a4269847501ae043c105854d1c1600f40ce915322c629ba0c9c065062e1ae428a84ff066e05a407882bb04e6043c0ab829309fe0c5c0788273032606660828199082329941d78b36833312dc078845b19c63c3434d819908620afc86d83f91f290cde032832384b627fa0f9cf2d03e5055e0ab8f0d1a150826104833680cb02ec032428d966e299403f820121ce182480342899896469a0f9cf131de903766a6811f08ea141c06e41b78aca310a0d4cd27150102962d88071014901960db851502d2019435c8515035200b2032c06505ae1ae401681b70a2a05a40f9426f9a4611a446041f384ae3f8a032c065064600347078ded0a2206dc28a816903e60dec1378ae51a4e28ac78c8f2d08ee2c5c27f848284df116c107821114ae2c5c04c83f907f6049c792847683e70194191800d036e14540b481f303fb383c34c8d27082641c47968477080e13fc1178f7322a907ce0db86b9005a0194191800d1c1e144428a816909da07cc2528407205608bc3e485371966331c36084c922be050a0f9c1f51fc608742404065836e01920e7c49d057d019635c8515052d017e068805f00ca043c15d84d31c1506de07881b70ef606dc35c85150e2200b416c83171cc906de35c802d026e0b6418b80d101e209cc04881cf0d72145438884b7082206dc68585eb098506de35c85150e2206dc0f985b103fa03645f141fd8a2a0a344df803e83e716c45868425164e2bbc14480d8839f1ae428a87110cce06dc44f86b90d0a15b42b08f0d0cce12dc656880b1a0a430428284231b8e0edc0328c7b03fa07640878d0f10fd06de0db869f113d06de0db81f2826f0b6418b80f104e6024425b845b0a22003434c8137123209bc80c8cef03ea183c11790db08a2342c0e785eb20e21f2a228c11f1e1a1f2a227c0d7203510ce36682aa886313fc3924427886221c4219889084eb13f44898eb108a1) (ReplayFast.packedGroup 6 0x1c3436786c9003e1aa417c82ef1a82363401e8209001501ce02f889080a702340028f4c803f083c046800514ca1c2c38686cd00a6002c00f828280a70014155801f86a62b92005c941049e017c47a400584c200146be856f1e5a19fc61e8f8f1f2e09e4005870b0e1a1b340298b0902fe007c1098ad700e628f200fcb0918960cec5c58ac9172628bc07f801f0f321e74075877f16c20b3426584c0803f2e64867801f02362e5c1c985b3172905fe130800500161b342b78f9700a62c243868f2d1f1e35f453e8a51141201ce07f81c505b20b7a029c00500161b342b78f971e5a19fc61e826106aa0d2c15c9156801700142b78f8f012600142b78f8f1f2e0004796800b0cfe30f46be8261189634e427e825b00a63ac460d834905fa2a6436e885480a729042d88be317862b6c7b8866e8003002c002856f0306001c7cb8f8f1e5a19fc61e8d7d04c2312c10b81a509fa014c4ec85c30632096c2f4830106b605fc1e9814b08462904039851f16d62b145b980ff039600020d2c0050ade3e3c04940539fca2bc2005c00b000a15bc0c180071f2e014c7f289d482ff16c460d8f8280a7002c002856f0306001c7cb8f8f14d2439c36c84fd0125002e1308e7c800b0014625800b0ad6060c01a8ac1000e09840298d990042223c198815584ce3f92002c25b1896002c010856b030600d4003817f1fca2b044478ed70692014c0d28db509ba0d540fc800507221af40cf8155001615ac0c1803518963e3c1308be3064a1ba441e41a5801615ac6258183006a2b044478ed706aa3e3c67d809282ff312c005856b030600d456086ab111e05fc76b8355069206920bfcc4b001615ac0c180351582223c13080531b320be410c8d5d2016140c68e83551dad002e36a8db300163e5c29d853d0a7e05fc1aa834b03da1aac1d2809b060507b664683d082ff1b54386817f0327017c490417f8326134c36a800b1f2e14f429d853f02fe32341e8834d1f3200c4385870104c213043358099036201bc11d810c8327002c7cb853b0a7e0e9404c417f8daa1aac60c83a501360f441a68f04801736cc36a8053189608dc0bf834d00161aac6af8fa70639002e11b8c4b001600d40c9400b846e312c005819395820c72005c053053608dc53481830a7a08040058c49189607b436a817f069a0984386870b1e6a35a453481830a7a080404285651892312c7d8845300b628e4191805f03250c8e55b8bf717462fcc1b88bf082ff08dc53486d50e1a1c2c1308c4b06ae05fc01a81830a7a4444042808903da08cc0c042378daa1c343858db300a6312c1aa834b02fe00d414d81831dc6455c625821d043631240f681819f62114c02d8b1282ff2b0437b4053a1da3c6479480531bb2455c1aa8a6880a705fc8388181046e14fc29d8f1921da1c34794826118961aac1d2888f00a60b141aa87b907bd09866258a2b132a098478c8f29064509865158c4b132a2b04130888f052a0c646a68d1d06a63b5a130ca2b189626545608261000e00c41918fe5111e0cc41a78ed68663277c02e851d040a2b1c2318b7e86472b0436a8351063909865158c4b132a2b040c182610a7a15ac1a8835307a2323418ec2c5111d0c3e15b840705361dda137cc4b1e323ca41374307858e20e216fc05f11550b6669981bc859706cc7c042c580ba14741098ad717a2118c5f342c397ae2d541088b94852f2c5c572821115fd0a462e48546805300a423e873d18c10a2602f8208850f07040d58a6c84e709cc0e08bc084e72cc40da8b4c84e303944cd858f130109be37386d284bb2d5c2b18b9684171cfc869420984f20132081c1030bae000c46c41fd8ace1a2a0f9c00d0e2107ae27f8f0d08ed07a60e68f96833b0d2c1258199043244e20ccc46116b9064e4c485d51335016e254805b032610bc43d419380b621e20aac5fd1912441c33882490af642ac0578155221103ce38680f282fb134c77b417587e612020afd12102b72cdc0abc35522c905061f99186826f14dc58b8afb05962bfa096c3c918ba0ff2088c32919d103d619483731a5d037630686e481b7246438840d782d20d6a068c0f91db102ee0b8815a813f092c04f80a4816f06d42c940b381662e845d48617175502ce05986210c362eb2059c1eb174502964f7861f0c4a2fe204fc61d0c4e2fda02fc0a5007a02dc16882d905ae0d8c072850120fe02ec16380d10e16017c048809f06f62b9436680b31a162b8c76740d18662039205dc34f06a60a4205bc0a501ca02ec029803d0a2a0c7c0688169016e4222068c31f1fb9014e05d80528167140422d86c9191e0372029c0d70a2a05a4695831f007a02946a080e501ae1c2c0688501016619fc15880db017a14540b48357049613bc5838053025a05041288cb30f921f3c03b40538a2a05a441e8053096a01c42d888e880a714048c48053120e067403588e880a716c416283b11a1615fc04c88551f06014c0d98a5481a314540b480d081af0c7c06b80a51d160d6c07284b7014a34cc280803d0a2a03d46998501060e0a1a06bc31f01ad03d669b82c50d3615fc7e540d7814a035c072850101e2064c01e83550e1612dc6998501060e116c14484110a8a1a9c33a846f23120d7c76380dd9f2a1aa206bc0e5014a34cc01e80d1861e2132052c03d0059027e2d880d9162902461a9832280bf)) (q (ReplayFast.packedGroup 6 0x2c4c58a825106de12f41da8e4881b706cc00985c306a20d5412b809d004a096c2c680f3067e241c06d86cd0d922d8c0de40db86aa009412d833f01b50e361aa8b12867f1c3419f40f383660d540098b130436087412b825b06aa0d44079836f88aa0e3c76d8e310916127c0928905024103ce1a8835504ae027412d870d0a4217ac1f0801b84b6170c3868df90e0e143410d821d004a0d2c1aa835101e60aac06a89c1003608da128c70d12fe31d20d9c35506a2095c0098481013b11f41d3811c80270274009802506aa0d440d98f9104a1047e08f8b0a84a32c1c57981b5162906ce8978b0682af2c2c57b81b3142d047e57b81b51645027612b8013000a00941a58351013a047c15b409d86a20d5412b8013004a096c1a5809d20e20a6c15b409d82ae001404e82ad162e312c1b789250bae243c1288ed712350dbe625836f0ba6094476b891e84a313fc099409d884a26644538941013a23e20abc27920e23cb4886401386aa098c1c683d302ae086c10e802506aa0d4403f83af020e3854009803304a20e4c4608695162e0f042ab8af316321d6455643c1941e2bb456f8ae71f021554874425182ae0d541a8838d04a2086c10e825b16260ec622a8e31093e127471b404f892a124422f804e871b0d541c6425182ae087412b825b06aa1c3444c825107620f041968fa88783149412d870711321c3410e825706aa40cc49385d312522ca448b43b187622262128c25b1132055c10e825706aa09441d8c66917b216c46e8809884a3009412b825b06aa0d444838fed0d290096012821706aa0f42068ca930c2a2a5203bc1d51f6a00ac795402586aa085c012807708fa120203bc025042e095c12d835500ee25fc002848080ef0d540128221042e095c12d834b06a2092c068825109022c1c50980051e3215ac1d382ed1572047407f8eb3218601da012c2570042088c1aa8351160e2c6457283b107a60fcc1fc8b13162200946448b14804b00940e082608763095c010835515ca27041a88b071386096c2f586cf0d9a1b247c38d231e4a2c546ac90488757026404a83fb00fa2fec3648150874f15ac6c843a58bd6170470185670bd10e3604c8262870f011c04c4383881e3eea1bdc5c30e850dc604c89ab0d46207a0ccc19914f50dbe2e9880286b708641ad433f9ba217aa194c5c322210c26013802f02390b6600188431b46017c02642618c360982166c53d05b105ae13c883e82670eac83f40d58cc6035204bc031012d03a63308546818f0ca40634047800604cc07e84fb0896219c387833f02d60b34415907901d20c240238e851079066e317863d19c6388c24f819a82670ddc27d813310490db64e9820793ba081c4fa43678a8215142e1836e86bf3b1c3228f2a859b058c3d8428b9efa1f6a027c04f002109ce14d8fea8423440c083420b97f63a8a0b5c70f02d504163b08f291e32100207bc36d1035035617d80ee819f272c4fa821113b900ee222860700760d7c3878376815b37840b340ab84e62882031ca3d145e084450f403b888a181c10d80f7045a08c404282cd0b863f9401d868d09f60f1c2f0849f093a403417c82c080770414042821b01ee0b347f284450c0e02b41168231015600ec03181670e1e110432c8f3d0416434c27e8601034a0c02031c099068100ee04282cd1fca170c0678ea100c600ec4fd8003176a240a01dc0d50132059414585ed0ace15a415881170075041610d80f7059a170c30380ad046202ac04281050bbe17842b3856901322de44f98c3a859b29942088099006617c2082c201059a1c243878105013217b453241058402111434684fb1ebe0f1c24e838d02ce4034295854705f231bc33281050d0d0b362228bfd088217bc32b86590bda1aac27e828b08563a145bb426d97a62f7454c8baf148103de222821b0c0e02141368fe50caa0b34116823102fe150407b8e070b5e127c24e81e3057d0d8e05c82ac84db1114303821b059a08c4055808503fe0d8c1b3826d0bda1c248c286ab09fa404436b848b187a38ea136c4450c0e086c166826d09a213543008d2e84db181c10d84450caa3e4432b870f0e1202ac1b181ff059a08c41bd84e10602047c1c18ea104da0dc21c1c03500723c4c18e437b815a02ac30384450c023db420c900d0b5e122c24f8c6f03c614b401a812302cd0b362b582cc86e3061c75b82cc86cf1a3427d8131078e12441c6856b07fe14ac01c87ba86c700c404d8c6f09f610fc1c38c5321290d7e20f841d09163a320fdc5b900f207ea19ec01904c10cde2ce8fbe8657121c27942918af20a42192c2c710c5072633186b68387228c0e481c316750c8e1f78c808393072445143179a8e405a177c03f13a22e7a16fc56b18e102ce09a832b0605029620083ff0ad60f242f3409f8166027c31180a485b315041e48e1a859b159432a42b989c2134c018803907fd09862a783950ae6423a11bc6a90491084e18b8ce8841f1ae41e88af30bd60fcc1f589b71ba2295c5888b1500e22d3c50941ed853a0a6c19841a9820e04720d2cd1d05320d620bfcfb90481046e0d8809518de01fc18140eb93a6277410189ca80a70f7403f8b36807b469c0d4401f800a02347a68005003e023437e8a651d8e3e4c36686cf0d921aa46a08005007a0dec6ca804c803f023400286fd1d8e29947c980530e16) (ReplayFast.packedGroup 6 0xb441ac81f91e7e0ca2000c15b004a3ccc2e1856b0bda000418f8e8482b7009412d81450132094404c80250b863d3404c82eb028a05a4385863d0bda3d1c2b381f9021e07dc0e4883c804b05140b485c3013217ac79185e90abe00940ad91530301056e7a3822f146a056c128c3531e9906067a3889902d23d340c0835308ae2fac0ad40258132004c10d83a522a6087422980251541060654a861d0c360fda0adc899003e2a240c9824f0382298a0a2c1450b8606042f6856b01320d040ad8181828a094413880991e4609e41ae827504360e9410e818084eb086c1d28d3504ea122c10e842084f308647a64271828a0944791809900260d02128c1450b861e1c12880070bbe061c385836884a31c2c7e0421397021c745ca4187830e0b740c1420f9d8e3c4c01c803503e70cc444741bd98de020c3e68363027505160a2915483530b5c0024145802602640a2419d8026092c177819c82b7096c2f541578e1e1c342f541258d3616842c540659242019449341218352055c092815b002604843668e550e0a084c0de41c9839628720decec70e7e150c2a080eb11961adc09c41a982b604842b386cd002603ac76388cb0d0e1a0c1c1865f0cc20fec63f8f2518c20d1c17e837482af004c0ad88cb1d8e03ac09086cd024a055c0de81a9013106f62b38f0d1c9e31fc20741578026056c092870f024203ac76388cb09aa1394792815707f246340d48169026d06a633c8ce282af0264763412580263b1c0ad81210d9a17ac1f98b4b07f237e42df897f024a049c07588cb1e4a06a460089a7194211c43888c07091a3d2437d8157069a0d1c57e806d107506a60098ec70d9a17ac1fc8125231a3002090c01301d63b1c465815b039204940908203041e06a404c83f307f210c412883ab012a157c2f28bfb1e9207cc158810f01860eec13881bc84a3004c7638125005e01720d4c20f0242056c0098ec7039203ac46583090756004c763820f02420c240ad81c9024a03ac46581a90d92179470441a9824a09447928bfb0351094600983570dda0c647f4420f802604840ad8ec70392049407588cb04a20d5c1078f2509ca1bb436482371fd20bcc155813684a3080c0b44237824a31740a885e90d9231fa107c2b1026d080e0ad81c900263b1c092870d0bd60fcc08f83f913e6293c829805c823f059481840d9823e414c6ed82b107760362090c2d1002604820e4c01303920d4c09b82d10393056c0098ec70132176c1fc83fb0e161c1407588cb04060ac41558f2504260722101c09905b2047c17b8431074507e615882f705b106ce16882b0834f0bc463f41578c36189c5cd414f80be24ea092c6cf07f617aa02ecec7221e3b1c447860300ba1cc410183b282430d4c09b411f84f20a0c63e82f681e70e6c1cb8a9c81b701441ec868f10d903265df820d151102d630d833c813b117c05a877280b70a6c7f34029938a26d423189c6804b108c02d8c21084d004e079825b00e603cc0098423004a095c12d834b06aa0d4401480050e02047c8b280db013a1774064916509020fe48558121077619ac12486110b06101c1db4121a2ca12041fc8c7516fa048206dc35106aa095c0148005023e459424080130846009412d834b120e036c63a8b7d221604862be82490cd6101c1dc411f80520d441aa80250026095c002812104b603cc10e821b0e0204940a78157023e1b344838f8301b6342c85580e51325055e211809d213220da0a7c42f0be6225a092c21d06aa2c62090c6170a6e087458c402981e6004c01485d3024100a61a8835504ae009400980f30052032408f80db120e11f447440c9819220ca014c35106aa096c12b8025002603cc09290ab005220dc217883880530d441aa8257004a004c211811f0052241c625847d077500a612d802504ae0d2c1aa8351165e34242e18249029e0084014414f890219ac34a4125813a17ac08fcb0b15ee047c0ab81a71f222baa090c895086a10bc21b8881111642ac43b40f386aa096c12b80130e1a22640908423004a0d2c1a880f28243185c2ea86210ba614dc440821d1ba216c459240f381e6101c29640f389f602648a985eb1525032621b8838813b20d441c401b803610b421b8936803724cc21789308027004c012825704b60d541a880f3071a006c06d83b50052087410d85c3023a34243668d23073d00a612b825b06aa1204002897f136d006e079801306aa0d4400d848108fa23a4009825b06aa03cc00d848104ae00142b5838d12fe0bb404e825706aa1204002802504b600a410789268053095c1aa8481000a096c861871080370e34009802504ae096c1a5835506a2087410d85c3023a2c54483801b0d9e1c3436686c91a4606f422d846f1f5e3b6c06c850f01920aac17c82368037096c00985c31bf20e342f583ef06aa095c08e8351004a241c00d846f067e348c1f5809d0e22017c0a788f500523bca00dc25b0bd60f841f7821b043a0d441d8825b04ae006c08ec0051d3503ce1aa80131baa2c4a06dc2570ce10276009802504ae096c1a5835506a2027406d8309075e025472680991baa09241e583f9024e10c4079812513ae047488283a9097a0edc24f8120824b049c0fc82b11ed216f404c83fb07563c9429d86eb0c2103ce1e58c230836441409240db81b606cc10d8013043a0d441aa825704b6)))) (q (q (ReplayFast.packedGroup 6 0x124424991b3043a162a03bc45b08be01dc03c8096809f022c027409780ee116c02d8c53012e0a742e5409780ee276c030845b00b6314c26f84950b9615bc07a4079806a0a6c071407793ea136c267845b00b6314c03c8405012e073410b89ab13d201dc1ed89a500b62804058857f0c960b9a058c9f1073225e204bc061226901e64e4806108b6016c629806913ea27944f489f100f2025c4d283990a7224340e689ce80f3072c0da89a503aa273a034c06108b6016c6298493092a172c2b781e90579018603081db0062008472689f500c2076c01881830a7a3ca414a8069191a274c5158fcf1392116c02d8c530b9627f44f189b913e226c405889e9019a01e407e8071134901e6011818506d61e62034c4df09ba3e32030c06908b6117c03c907b00c101e622e845b1d7501860ed80691e320182034c45b00b6314c15082a303010186267845b00b6314c26d84050379016e02d806100f2116c40b80e10ae211746be80fa80c3016c08c81450922121c1df80e100f200e422d83810ae2136c22e845f0926133c62589d100c2074403480f31d4244641b384030a8e1b342c591870239051602d807908b615c422e86828233016c22d80790ae21174341845b00f20e041d683eb01c2137424a8d77028a0a9c614807908b60e041f684470b76004c08c414588b601e42b8909e81c3116c22e8f4a80b701e402d80e103c6312a070c079007215c402d818708b60e0424884871a4e312c17081e1077e2704223817080b7137426780e100b6051436d807908b60e042b88491092612542438d2718960a6c0b5836d13a2073487583bf057e1124223819d04c905ae03c8d27223216ec24984951c6d051602d845b00f20e042488493090e0c441f583bf189603cc0e891b322c2162a02dc0e108b601e422e845f0922121c0a2805b04ee05ac18886030b7505ae22f80e108ba051413b80790072124c24a91b502d6312c568838b046238620b5c079236a27241b6414580f2099c69340fb9896169c2cf81df01e646cc148819481e7116c4e9836d0c060512070c0f3049601e401c845f0926312c07d836d033203844d540fb80f2349c1568c4b01e6092c01c845b0702117c24884870c060fac0a289d32366167c1df806901bd03ce03c80f313ba116c2488487062227d2079c4dd099e173c36d845b00f20e042b88491090e349c079820513a20efc2238a01002619ca079c0791896173c01c845f09260db40cc89a901c301fc07d8010812f2dd44e0407982d601e414d82a7054212442438097040a0ef423e8097090e12440b5807905420a9c14d8205077a077407080f313ea08344f489e513e2274c1ed8217122206d44e742058aca2732079c0f31355025e0798079012e0e9c0f6c1991355025e243816b00f20a8404b8491077a0a6c0e89134833346dc4ee409782d601e401a8493092a1594675818280f305ac0cc82a3092a01e461480e106e101e603c81990ade27444ee407982d6066414e824b012e07b44e98205040e3c7c0108f9103a226e44f489f113c626c44e78023016201e42cb91ae840b17340b541ed82d6092c0f6409782d6092c04b81ed83da16ea04bc16b0332121c24883b9077a154c125856f13560db47cb8e69012e090a0f6c0e10135075e22d888e837b116c2e5898713ea1dd44d5416b88b603cc0b590df037a00ac7618eb7063906f62438491077a159486f845d08b61a240ccc45b0303172c447416b8922121c7398d9b077903ce04c80e181e6111c22484db08be124424984cf090e05ac202856b01c20ef4015847d1f1e0514034806103c207444e98ea12366162c08ec11909be12541198f4306ad03860c081df04be047407041818ad605144e991b31d36167c002818311d6001c7f286970e2e27820b5c0f307e605ac7cc81df0301065619589f513ba1a8c4fc8619118905ae07983f30892124424383bd02d6060688c836c82d7077412f80131401056e009835a82af274c0a2c9ab040a277208cc171138103ce248848707723e441db40ef88b61aa40eb80ee81c3004c049847d1e6100068a98000819707b47634001800202640ad80cb0c6618bc4ea40cb82d6056c0008099019618f44ea40cb823203840ad80cb00be0264000816b152a03cc16b8a8903460cec5488a7d028a082416c824d02ae277c6238caa82af318c3f082ce828b05ac04c8001028a0d344ea40f382d600040a2809901e60d4c4ea40f3813200040b580e102323e3c625815b00be0c7c1ac81570c8618f41dd8a0904261304079890882d7096c0adc001028a02640ad834d069227520adc5eb1132046407080051c5e02640ad818104ae05aa0c0ca910c3a2a520b5c099000226b42f580e1000a046471785e9028a26a44ea83530d9e1b3462e820f1d6e0904122819502a606f20adc1191c5e17ac1c880e1059200140e9800104810386000809901c202640008ec6823315ac00080991d8e15ac000809901c3004c0cc4001828a0004012c16307cd00068a98001028a055c04c802501c2362c12d8f4d18aa466454f8365111d038627e81570132170c76a8f230bd23d3453585490abe159c2b4824b069e086c10e82171546347454f8a8302d6292c143811914e1009600085c3013217b42b3856913e6223c28e80010bd6096c0a281650b8617b42b3856913e603842b585eb02ae) (q (ReplayFast.packedGroup 6 0x38dc187812f093a048c4e88f910a7a0804043800f220a09fc0b6406b8066086c022913d042e096400b8c4b04b63a240808d9b1332015c0b6806b00de038a035c71501a1015e28a804c808b00cc10d801704b60114023809b00ae35940b3804701c5015e019801704b2376402280470136312c8cc82170432096c03582b714560a8c02b406b84b2096c00b8033008a011c04d812f188e312c8cc8057911e0f1428e40499de6429c69e82c0808b00cc10b821b043a096c309804502de2c5c5568b1d15e62c642da864f0aee010c589819108161e2a022c0f9019900ce12d80330452089c02b8045009e17e2022c057006618dc31d863904b2005c625825b00920eec0224057806618e431b863b0452088c12c80171896184c5f48be301a22f4c5b88ab517ba152c73983951ed60b543704033806600ec5c7404998963e44024404580e203dc520403b8c96193c12c80171896096c01d80450d7e0cbc04b813505fa38141818111026608840be80331e5a2664838806d07760322022c5150e060444026403b8c96193c12c80171896096c30983d100661004262803b0a2a1c0c02b8077011e01ac5458225078a013453b8a931522292416a80450de20302047c7090e06000c04783c51526040c2eb830a80af192c3278259002e312c12d816100920eec05b403b84b61afc12d80da801f001c00784d68067005c12d80310132293c751804700fa135c35f40178066005c32280f304b6036c35d401780ae02ec32386330c8200ec07d83d307f22f8c5ce8a4116ba2fb45e98bdd002e098205dc03b0cd602ec079825b01b2043c7b08ccc81b3015c05d80d9007607e403086610132159c1fd85e307f24634341406180c20aa416c40d9807619ac02b8633006602ec08a811705aa0b6477782b3056a092202bd121006702ec07e803b043601fc08e81050066192c3268d8100ad01b65eb806d147100ce01d807f012a00cc082811d042e034405d803b00fe02540198099020a047410b821b01e6096c309864f0232140c06c913d02da2c4c34780e6820b047410b821b017603cc01d825b0c8a1904647913d013205b4082411da20200ea08cc25b0e2a355c08090e6820b0f4c1fc8b21164e286471a8af881f7026401d40bb81f6096c079828f01f603cc12d80f9066602ec08281531639041612d80f308cd03ee079803b04b6096432786450c9603ec028817122ca0ebc01983bb01ef000c07b40fb81e600ec12d8259036205c46ed8a1281e70e1c01d40ad82de120201dc25b01e6191401d80db015900ee079864506be086c348864f0cd218e412d80470e1200ec00183c501f6102c54a40fb92c63a4c4b440f388f6190412d82591e62085c5f18b5d16e206ac11e406b842e087c5454049805601c4035844d09720122071c3c514ad03860ff83168193223c064851c81b7000c19240d981320ebc62482e880af2fa45ee8bd3156a015c52040d197d22f8c5e98b710a722902066c219043602ea064c0c917a628dc322864b01b62f42064cbaf07ae28fc5058463130d03065378a9501822a4a05bc003078a03dc50440b1989208aa056c16d04c5025e1978f0481170aac16c406f8a0609bc3278104808b3cac01585b70a96022c5348e7303ba2744625856f151a2a5c04b8a6f036a15d405680b70fea1f043ee8a490cb61e6c0228a8700de0a6c1c98559177102b63098a990026097a04bca6903ba00ac1118221043e034454a8a49151615cc04b87db0b220e4c7da40978ae61da43ea81fb029a17d45478a99061a004c327896e81172efc045820d16f5022e0648a7480ef059c1e8406d96da2f3429c8bd480d3306c654802700c60b5c053400d88521a648d0808b00d201dc0368e591a821bd400691210ae205ec04b809922a622641968aa6812f306c3738339014e2902045cfb7069201b403b81d880db01b403bc0771f6d01b60348567000240bc60d80471952157c2b5856901163b1c7a481b1149e0fcc03680d8811701a42b5855f0002306c654825700e206fc41e4069a3423504034407985c603ac09c40699f6e022c03484fb00f202b437c8097069207a44e485d10a5d02b673386ad19e5025e60d86f90de60d24373814718a501e603b808b00f23caa045c5e718e21abc379407980d213ec03b8485069214c41f9912080d302640344077843a3b4a034c51900d20d242424069843a00048ab406184f63fe202dc5c90b7a2cda027c0f9017500a60eb8077009e008412b8097009e022c0148c4700d100a6027808b08b6016c629802900c2124c03b856b03d2125415f847d01160cac26f82250159013e03b808b08b6016c62984db099e013c1ff85cb1402191436685ea809f02c44e0808b00c201dc23e832b0ad6116c02d8c5308ba117c323816704be073403c85cb0d1205e471c804e81632704267808b00ee116c02d8c5309b600041ff80b102c610f406685cb08fa15ac22e845b01c20734344817900f2013a070c56b08ba116c0028682819b15ac12b8de3030502c64e084cf08b6016c62984db00ee022c26f800107fe191c1a4806108fa0cac24a81691c66115204bc0b1043a025a058c07700b61244249809723663e940ef8670812f022c03b856b08b6016c62984df09ba11741828c390b95022e2498077074e073424a806111ba3faa027c4df09b6013a03cc1cd03be) (ReplayFast.packedGroup 6 0x1b2c6be80c51c29032646580eb1e49031603f807d119603ac63f40c3802e35f404b85eb1bf2232c07583fb0b7e3c9200bc0971afa005c59a40b788ba03ac2e18546802f35f43668097119603ac0618017016d030e36685670a8a16fc2ed86c308d61a0a05bc6cd0ace17b41fd8d7d012e03ac46585470cbe3c9200bc73f07f6150c2a0862f1afa025c07588cb0ace385403d801700f62fec12286ed0d6d02d60b68b46815f02646548c1b014d02467ad906081170a0c045408986a6002a041c2011fae3124645406f8822347c532403382c6004c294834d0242007401590b30065018e015803280bf0f242ec40598a7a4444043808905ea139c1938fe880731c3c44c402b86023122011cb9917be18745f2400b80262bfc011802b0026017c000801107f20fec45085c300720d5c03180591dde0b5c16882d90bce1c3400540638046025c015405f804600ac03f80131d460a5a02cc5671f861bda01cc8a116a20d5a015c02300260f4400083f907e60f4c57f8b4115ca2c4c588802116a2068c1ab802b142607940e88b1515e6153c1ca86270aea0a2c2ca402b83462c4c00c839700562bcc0208f7900b100ae0d181d3162a02d411c8b188047004c8a880131382270c0118011068215ac00082850056017c74d864300720c7c6a6403985ea0ffc1ab8039030d017e0008011050a1b3c00282f51fbd00ae0098023068215ac7f2800703063adc18f914480472c5c15d8afe8023008c05c801d005600c403e81b10021008e015801d0002008c13983fb221e0fe41f48e7100422d442b5826706c2223c2e5823709ce3174382870b0c5100ae0008055003a020c693856b0d92018c04d806f000a008c1398ac105ae223c24d809102960f1c75b802b00121c2c38088990e1a28b402f80f50b4a31a407881b70412006c49b893f115e031455440918646125407a408380de015400e8001000a008c129406f80aa1b3c00e8063063e0004364800503523f940038eb70bba19f41b98361092a1aa2031c31f00260074000802300aa01bc1a98157135a177436480050d9e15ac1078eb700c61dcc05c826b0342020c7e3406f83520d5a031c06f0196223a02ac31f003a018c6258055052a0004135819b0002018c1fa8013003a3a6c4d68c6502ae317405782df00aa09a4133829506ae1c440b18091027502be3828c6505be16fc707409181060912031c01d00020154037829b004615ac009888f0662170c74d80630a8e18bc2e18267063e067c0bf406f89fe4692031c26b00ab000400e80231d6e45ac7f58d27002607cc75b802b1e32015463440239afa198414e86cd1d82349c0f5401d802602440118ec714ca170c3668001024e159c0578df901d20f4c175863d0e1e190c4cb8e551e8e032427f829f003a11c4245848d0b16065c03281c703822e5459f8ec91689008e04880130046018c03780af8d9a0a64787406d8c42189c5cc406380260a5c011c09906a60d34048866100260f4c06a8b371f3a033c03f80db05f60be410a83e301b203440118561052203a42be857f0d1a091c33581b100c607bc0578163016e0c1a011c01305862cdc03f835304ba3854083806301860eec1cd806d10e6242c5c9854f0045034600980d5166e02441a9870f01c608bc068863503e2064a071c70b0026035459b80911f3a033c06d82fb05f20f8c32a856104ce316206cc3c901b1036e00980d5166e01fc0678f9d06a60d34048866118923234873853d0a82036426a8129017204ec0a98c9b21e6058c02f828d14e600cc083806301b6192412e806d060d036e009806306a6199c3888d5f0b56223c12e806d0d8a22aa06cc53d09ce0b3427f868281ab024400986cd0ace0fec1fc83f301aa323c46580eb01b231fc0a8812d0e0a3f5a06ccc8f0242004c093834d02a6091206ac0d5013604d409040d58122159c366834d14ce03a41338e5481a3068c79c81b8819b323c17d8c7e8193026c2e1800109fe116c00983f907ca0fac7ca84e70d920bec33180ef1e7501be1ab88a10642048200dc01b00dd024604880c780be224a04dc4e509b2137c26a80c68123024400080130a1a003438684fb0136047c1f98ec70dfa035419180c785f21aa204dc09b0099030603f8dfc81371c34048870f000213ec16882b10136149c10185c30bce415479f815481370b4415880910002004c1ab83cf1e7e0ca410140918122026a05dc6b121cd026e0098b3714ca01fc70a809a816f0a4c0e28ebc81370ac404d804d8a2a0034026409b85ee0ac40a7409780fe3852047c1e7001d0036383800c80ab18f474d4015802a015203bc1d3099501be16c894080470e5404f8621046a08bc5658ab116862d9401181ab008615d4874818e80db07240e1400f801e097a035c5fb184e04fa022c4a1091a041c70a81228067299420882e90131005e063800f84b2005c625800f0c8e190423e83bb0042191413680330cce096400b800f0ad6060c23e8f190c8e19043228c4b07a60ae45f18e1117a6290471a8ce3033e2dc2019c259002e003c78c864500660a8c5f74033802e003c23e86470c6619043228259189600cc1e98bc317c62fb45e98bdd1482072c05a403384b2005c625800f0c8e190423e83bb00421914136400f802e00cc88c80450066085c10c8259002e312c12d806b1bb203c416a82b7080e))) (q (q (ReplayFast.packedGroup 6 0x10ca00dc377001e000c16887a90046006c46d8a010271008e19080f906e6128a00dc0030f520ddc168800f00360fe42f288db0a06137427286cb070a0ac43d0802f0046414c683848f1c9a05a4190815c80471a6c08481130b0e2cd41a482be80370fa42818d3906fa1c340b18141149e0dd424490530d9606ca007c15f06ed000e016800f007233542818d770046000c00d803b0166333201dcf31140600fc500808f1e4a31fc1d080b902e500e600780030d561a9c8908f310d963ae4527827680472cd4007c00f0046178c00d802d0e2d008e59b801b004609f43258003001e1c5c28a820880472cdc01186390075008e01c86510046226201cc03d007214a48b2803d007214a40ba403d8bc6193c59b4039803600e2001c01b005a0b640018039801e1c5a001c01b000600b600780568007000c666401b82be006c3658039001e178c02685031e62280c0dd845b17f6041c01f401b80723cc401c8e03005a057c00783f317ba0fe41f9804d0a0606ec8878d0b231200bc00d848b1c9a106a01cc15f0a061b3400986c91d8e031470a805c805b0a24007cd41005a003c7638b370d4a031428880791bd602d2016c00f1d8e2cdc35280c50a061bfc64e86cd00063b1c064810705020bdc15a818d026e05c416d8306801f1a94288800f066a419c6d38cf1200e3794305804f015a05bc8b286cd180a117451681388047188400a400380060b1c496401f8136033200cc0470c2600e48a98f14802b0ddc19d802d17d2004c005834d002a1b7c0068019003e2a4c5348a6500e62f1c5cc8be5049e008c03b8f9116de28f463587630eca1e2439783130e260b941c980d31f71007e5f4800b069a004c00c804917d2006400a800b069a01fc05d8e0e8033005436f8be900160d345e38089177e004c5cc833b00322dbc0d6801f007a01fc11a8da115660b940c48417062500f600f8be900160d3400c8013166e3a8c03d823e803f2fa40448bbf00160d345e3801916de004c5cc81ad002a1bbc00686df067629a411a8ab303121d8c3c4831502920e7200ccbe90026007c01e8019002a2fa43758013173200b44fa89f7045e2cdc03b8bdf0c4e2f5c1f8820a807b0054006802d00e500665f480130031007e1178a68803308bc04c8a68802b006404c80148033006400acbe9002629a4549803d173200b444c824f001627d44fb8015046a08bc2e48ab316de01d402181890eca1cbc39b80a3014210240a4861102d216042c180fd0216234c51e401597d2004c5328a93007a2e640168899049e008c7c88a3d002a074c4d0801f00c90056016889917d2004c5cc8be50c3e2f5c01e800b069a093c0448bbf16de091c02082cb0eca1cbc3898015072603f43a7845480332fa40098b99005a2264127800b069a02245df833b00322f9430f8bd707da2f44024911900fe440400e8b59079a385451e8a230aba05dc56b875b01fe0bfa024cb37017e091200cc3d3007a2fa40098b99005a2264127800b069a01445ef862717ae0fc41f68bd1009210545598053223208fc0c981d1147a43341cc80190121014e5f4800b00260d34044801d1ad22cda024cbe900262e640168899007a002c1a68bdf0c4e2f5c4fa89f708aa014c00e8411166e009c117804880a744640188ea31c9a01f42e2810c80a32fa4005834d002600b42bc80510c22016c2e480311f32074c726823e80a315e401e802d17d2004c02883f108761c4460381b700a501462bc803d17d200b402885030e2101461e3805f07f900f6016889917d2004c5cc800b13ea27dc29181630a523e7c30f806d17ca2f7c2bc803d00a201546e0805f8476310202ac1b1185a18441ba8c6f00be016a028c1310dc630b201ec02d11322fa4009800b1f3e01b45ef8b990c3e2f941278099152629a45328235045e06dc7c88ab316de0e4c51e81890b121c4a016cbe90c260cec009808900162e645df834d005a28f401e8a651f222f7c0e3883d03a22dbc2ba818a807b2e643358107004e01fc2088f9117be08fc0e381d1107900b60448bbf00262e640e2805100161c2c309803900aa27dc41e80831526026404e80e5058e00b427f8169066e12dc03781f5007a15c435a409d912a225c27b90af10161d3409e81431d5e03fc0958857104a0c6c41440838c2600e44498013011a29a40448bbf17320714005861300720cec163816901fa09543b7872d11a600545598041045a2dba02ac70517d100de1bd80471d35005e2b38d7d002e3b1c7ca86fd0b8602dc6fc85ed0106030c05e80cb050a015417a8687054a0d641ab89970d06190c31e862f01821ad4054865d06fe00dc04e908b18f6037c0768c4e81970a7c0fe40559afa005c05b8083017a3d3402a800b069a353205ec0c3010635f400b8ec70b86159c05b85ed1bf2011c33380bd05c6223c4eb8f3f054a0bac7a6863d00163d1c08787e703ee072441c40c39afa005c76385c3016e37e42b385ed010611b42358f4d0183190c02a828507fd020e6be80171d8e170c05b8df91e9a190c2b385ed0dfa3e5406182e30182020c26980471aae1c52041c5c30ace1aa404189971a310306236846b0181030e6be80171d8e170c05b8df91e9a18bc2b385ed008e038438a40b79afa005c3668f4c802f35f42b3802f002e030c36586d101960e442f480b70b86232c70440cb8186) (ReplayFast.packedGroup 5 0x1ac40e4007801e00041a780148007001400083431669000600280012242000c00080050059000e0008003000a130a001cca91836000c7318257015e3732001c0070003001400880c70a1a000402384fb0006005c00688991952095c7988047183625fc6898071043a085c2f780ab1252029c0ac8916802f0d6437e8ec700b242ca001ce63018e0004002800302b60d242f2804d0046306c0238257043a085c2d88124802b00147a64011818e0004002801100060fcc0268ca917fa3184527905280230004002807f1c2a0044286804d02820aa4243801e802301fc4508e1506b206bc6478e7f0b8600041fc83fb000a00446fc8477056206ea008c07f000222841ac8217191e0fa42f2801117ea035c0228ff48023125426f80f4801301840458017005d001e23d8005801e004462580c702ca00140108ea30132084404084fb07fa14a40578a40800b031c0088c4b2332223c0208005002a002400980068013312c53483a718020cc2003c015001e031c00881630a1a0104021800500522e3c000856b18ca13ec0c18c5d000e00246aa813a802b00440208043005600542b28ff10306001c6aa8200802b004462580c72332003c0b28005006e00ac01a8041043a22640188014806b223c625803900760b1401a8f3f030614f401f403b800a15bc7e88183000e00fa01ccc4b14562654162402b802200140638037189646640218013003600e427084e3189200ac7d3803c807300446258041018e1434006800f02c6226400280370026006c294852703da00ec29180a500720224024822f046a106c24f81ce8093027c72385b0807321bc024809f0072420c042804a809317f42e483b707121842021c04d018d010600c80c6807f29a4888835880632f8c30a8bec804b139c36581508023004400d908880233a9c00980110062393488c8fc68023004400680c68023002c0448013004a031c286870d009a148c01f8011006e07b4655826b04d202c4043813a80230224009801114d100fe063824d00990096012800a80230044655403d911e30f4162403b802a10e45474039848e01dc04f402f966e025c532402d88f601fc013c1070125008e2818db5004619dc36b40239b6a30146bb401b869a002a001c3770006003e0058b1c80070ddc0018ec700263cc2001c3770006140c007802300363474013834500cd009e1bb85030006003c011801b1a3a1aac46d802d004e03ac0d381a4804f003c2f285dd06ee140c00180230036347401680e90cce332c44786ab07e6178c04683490606046c0948027012634e460d8141091603745ee806b166500b615482fd0692005a011c0890022)) (q (ReplayFast.packedGroup 2 0x4c004801b0016031c02685230a5200cc0b182ab0ace018c09040018002003c1a780051e9a000c03f80270002003c1a2834f00060014286804d02ca0b7400c8899000e023403f8099015e385404a810709f6306c5e48069111e323c0a08dd507d2121c2458a39003e0abc33383790ace0b4c01280dd0252) (ReplayFast.packedGroup 0 0x3770002000c38680c6800700140008089003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25146 : (runProg 6 (evenMask 217) (s25146,get4 s25146 0) p25146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u14 := (R (R (R (R (R Z4765 u8 8) u60 60) u72 72) u78 78) u124 124)
  have good : Claims4 f s25146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1093 u81 81) u86 86),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,Z1992,Z2819⟩,⟨⟨(R u65 Z227 65),(R (R Z4881 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z6978,Z1315,Z1315⟩,(R u43 Z2221 43),Z2992⟩,⟨⟨(R Z586 u16 16),Z5378,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1515 u94 94),(R Z7338 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2361 109),Z3294⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R Z5808 u60 60) u124 124),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R Z1782 u97 97),(R (R Z7599 u30 30) u94 94),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2612 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4744 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1180 87),Z6788,(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2048,Z2852⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4927,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1347,(R Z7026 u64 64),Z1347,Z1347⟩,(R u107 Z2240 107),(R u45 Z3115 45)⟩,⟨⟨Z614,(R (R Z5409 u60 60) u124 124),Z614,Z614⟩,⟨(R u91 Z1604 91),(R (R Z7382 u16 16) u64 64),(R u91 Z1604 91),(R u91 Z1604 91)⟩,Z2475,Z3322⟩,⟨⟨(R u91 Z982 91),(R (R Z5869 u60 60) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1863,Z7673,Z1863,Z1863⟩,Z2666,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4798 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1196 87),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2080,Z2879⟩,⟨⟨(R u14 Z465 14),(R (R Z5044 u60 60) u124 124),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u91 Z1412 91),Z7195,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u45 Z2300 45),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5647 u60 60) u124 124),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7429,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2511 113),Z3433⟩,⟨⟨Z1004,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1004,Z1004⟩,⟨Z1889,(R (R Z7739 u30 30) u94 94),Z1889,Z1889⟩,(R u113 Z2713 113),Z3735⟩⟩,⟨⟨⟨Z177,(R (R Z4861 u8 8) u72 72),Z177,Z177⟩,⟨Z1254,Z6933,Z1254,Z1254⟩,Z2155,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u78 78),Z5275,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1453,(R Z7295 u16 16),Z1453,Z1453⟩,(R u109 Z2325 109),(R Z3232 u64 64)⟩,⟨⟨Z810,Z5757,Z810,Z810⟩,⟨(R Z1677 u94 94),(R (R Z7503 u30 30) u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2550 113),Z3501⟩,⟨⟨Z1029,(R Z6490 u64 64),Z1029,Z1029⟩,⟨Z1972,(R (R Z7788 u30 30) u94 94),Z1972,Z1972⟩,Z2772,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1101 22),(R (R Z6722 u30 30) u94 94),(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z1996,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R (R Z6992 u30 30) u94 94),Z1322,Z1322⟩,(R u107 Z2227 107),(R Z2996 u124 124)⟩,⟨⟨Z592,Z5385,Z592,Z592⟩,⟨Z1572,(R Z7357 u16 16),Z1572,Z1572⟩,(R u45 (R u43 Z2394 43) 45),Z3304⟩,⟨⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R (R Z5829 u60 60) u124 124),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,⟨(R u107 Z1818 107),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4779 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1184 87),(R (R Z6797 u30 30) u94 94),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2052,(R Z2861 u64 64)⟩,⟨⟨(R u87 Z343 87),Z4943,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1354 u94 94),(R Z7035 u64 64),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2244 43),(R u109 Z3139 109)⟩,⟨⟨Z618,(R (R Z5416 u60 60) u124 124),Z618,Z618⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z7392 u16 16),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,Z2481,Z3351⟩,⟨⟨Z992,Z6054,Z992,Z992⟩,⟨Z1873,Z7678,Z1873,Z1873⟩,(R Z2675 u124 124),Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4833 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1200 87),(R (R Z6892 u30 30) u94 94),(R u87 Z1200 87),(R u87 Z1200 87)⟩,Z2087,Z2883⟩,⟨⟨(R u14 Z476 14),(R (R Z5055 u60 60) u124 124),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1427,(R (R Z7229 u30 30) u94 94),Z1427,Z1427⟩,(R u45 Z2311 45),Z3186⟩,⟨⟨Z724,(R (R Z5714 u60 60) u124 124),Z724,Z724⟩,⟨Z1659,(R (R Z7435 u30 30) u94 94),Z1659,Z1659⟩,Z2522,Z3454⟩,⟨⟨Z1008,(R (R Z6292 u16 16) u64 64),Z1008,Z1008⟩,⟨(R u109 Z1924 109),(R (R Z7774 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2720 113),Z3759⟩⟩,⟨⟨⟨Z187,(R (R Z4866 u8 8) u72 72),Z187,Z187⟩,⟨(R u91 Z1283 91),Z6942,(R u91 Z1283 91),(R u91 Z1283 91)⟩,Z2197,Z2965⟩,⟨⟨(R u43 Z519 43),Z5298,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1489 u30 30),(R Z7302 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2330 45),Z3238⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5772,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1755 u33 33),Z7526,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2554 113),Z3517⟩,⟨⟨Z1033,(R (R Z6574 u30 30) u94 94),Z1033,Z1033⟩,⟨Z1979,(R (R (R Z7793 u30 30) u64 64) u94 94),Z1979,Z1979⟩,(R Z2783 u86 86),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3881,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1108 22),(R Z6767 u16 16),(R u22 Z1108 22),(R u22 Z1108 22)⟩,Z2020,Z2834⟩,⟨⟨(R u14 Z256 14),(R (R Z4894 u8 8) u72 72),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1330 u30 30),(R (R Z7004 u30 30) u94 94),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u107 Z2232 107),(R u43 Z3016 43)⟩,⟨⟨Z603,(R (R Z5394 u60 60) u124 124),Z603,Z603⟩,⟨Z1588,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1588,Z1588⟩,(R u109 (R u107 Z2420 107) 109),(R Z3311 u124 124)⟩,⟨⟨(R (R (R Z962 u17 17) u23 23) u27 27),Z5839,(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,⟨(R Z1833 u97 97),(R (R Z7652 u30 30) u94 94),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R Z2649 u60 60),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4789 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1188 87),Z6824,(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2060,Z2869⟩,⟨⟨(R u1 Z414 1),(R (R Z4988 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1359 u94 94),Z7114,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2251 43),(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),Z5618,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R (R Z7402 u30 30) u94 94),Z1614,Z1614⟩,Z2485,Z3359⟩,⟨⟨Z996,(R (R Z6134 u30 30) u94 94),Z996,Z996⟩,⟨Z1879,(R Z7696 u64 64),Z1879,Z1879⟩,(R Z2679 u124 124),Z3686⟩⟩,⟨⟨⟨Z141,(R (R Z4837 u8 8) u72 72),Z141,Z141⟩,⟨(R u22 Z1216 22),(R (R Z6908 u30 30) u94 94),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R Z2098 u72 72),Z2887⟩,⟨⟨Z489,Z5206,Z489,Z489⟩,⟨(R u91 Z1440 91),(R (R Z7248 u30 30) u94 94),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u109 Z2315 109),Z3201⟩,⟨⟨(R Z749 u16 16),(R (R Z5729 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1669,(R Z7452 u64 64),Z1669,Z1669⟩,(R u49 Z2526 49),Z3460⟩,⟨⟨Z1018,(R (R Z6368 u30 30) u94 94),Z1018,Z1018⟩,⟨(R Z1939 u97 97),(R (R Z7778 u30 30) u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2748,Z3763⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4871 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1292 91),(R Z6958 u64 64),(R u91 Z1292 91),(R u91 Z1292 91)⟩,Z2203,Z2971⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5310 u60 60) u124 124),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1504,(R Z7310 u16 16),Z1504,Z1504⟩,(R u45 (R u14 Z2336 14) 45),Z3248⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5786 u60 60) u124 124),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1771,(R (R (R Z7538 u30 30) u64 64) u94 94),Z1771,Z1771⟩,(R u113 Z2558 113),Z3550⟩,⟨⟨Z1037,(R (R Z6582 u30 30) u94 94),Z1037,Z1037⟩,⟨Z1984,Z7819,Z1984,Z1984⟩,Z2787,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1176 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2043,Z2844⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1337,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1337,Z1337⟩,(R u107 Z2236 107),(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z609,Z5403,Z609,Z609⟩,⟨(R u87 Z1600 87),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2457 u16 16),(R Z3316 u124 124)⟩,⟨⟨(R u91 Z970 91),(R (R Z5860 u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1853,(R (R Z7656 u30 30) u94 94),Z1853,Z1853⟩,(R Z2654 u60 60),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4794 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1192 87),(R (R Z6850 u30 30) u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R Z2072 u8 8),Z2875⟩,⟨⟨(R u65 Z449 65),Z5024,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1408 91),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u107 Z2273 107),Z3158⟩,⟨⟨(R u109 Z664 109),(R (R Z5640 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1618 87),Z7419,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3390⟩,⟨⟨Z1000,(R (R Z6198 u30 30) u94 94),Z1000,Z1000⟩,⟨Z1885,(R (R Z7733 u30 30) u94 94),Z1885,Z1885⟩,(R u49 Z2694 49),Z3710⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1234 87),(R Z6925 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u45 (R u43 Z2103 43) 45),Z2891⟩,⟨⟨Z501,Z5269,Z501,Z501⟩,⟨(R u91 Z1445 91),(R (R Z7263 u30 30) u94 94),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u109 Z2321 109),(R Z3208 u94 94)⟩,⟨⟨Z774,(R (R Z5744 u60 60) u124 124),Z774,Z774⟩,⟨(R Z1673 u94 94),(R (R Z7457 u30 30) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2530 49),Z3488⟩,⟨⟨Z1024,Z6440,Z1024,Z1024⟩,⟨Z1959,(R (R Z7784 u30 30) u94 94),Z1959,Z1959⟩,Z2762,Z3773⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4876 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,Z6967,Z1307,Z1307⟩,(R u43 Z2212 43),Z2982⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z5350,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1509,(R (R Z7319 u16 16) u64 64),Z1509,Z1509⟩,(R u109 Z2356 109),Z3262⟩,⟨⟨Z923,(R (R Z5793 u60 60) u124 124),Z923,Z923⟩,⟨Z1775,(R Z7577 u64 64),Z1775,Z1775⟩,(R u113 Z2602 113),Z3564⟩,⟨⟨Z1042,(R (R Z6590 u30 30) u94 94),Z1042,Z1042⟩,⟨Z1988,Z7843,Z1988,Z1988⟩,Z2815,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3873,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u22 Z1096 22),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z1993,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z231 65),(R (R Z4882 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,Z6979,Z1316,Z1316⟩,(R u43 Z2222 43),(R Z2993 u124 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z5379 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z7342 u16 16) u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2363 109),Z3298⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z5811 u60 60) u124 124),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1784,(R (R Z7600 u30 30) u94 94),Z1784,Z1784⟩,(R u113 Z2613 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4747 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1181 87),Z6789,(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2049,Z2853⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4931,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1348,(R Z7030 u64 64),Z1348,Z1348⟩,(R u107 Z2241 107),(R u45 Z3121 45)⟩,⟨⟨Z615,(R (R Z5412 u60 60) u124 124),Z615,Z615⟩,⟨(R u91 Z1605 91),(R Z7388 u16 16),(R u91 Z1605 91),(R u91 Z1605 91)⟩,Z2477,Z3325⟩,⟨⟨Z989,(R (R Z5870 u60 60) u124 124),Z989,Z989⟩,⟨Z1866,Z7674,Z1866,Z1866⟩,Z2667,Z3654⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4828 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1197 87),(R Z6868 u64 64),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2081,Z2880⟩,⟨⟨(R u14 Z471 14),(R (R Z5048 u60 60) u124 124),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1413,(R Z7201 u64 64),Z1413,Z1413⟩,(R u45 Z2301 45),(R Z3183 u30 30)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5650 u60 60) u124 124),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7430,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2512 113),Z3434⟩,⟨⟨Z1005,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1005,Z1005⟩,⟨Z1890,(R (R (R Z7740 u30 30) u64 64) u94 94),Z1890,Z1890⟩,(R u113 Z2714 113),Z3739⟩⟩,⟨⟨⟨Z181,(R (R Z4863 u8 8) u72 72),Z181,Z181⟩,⟨(R (R Z1276 u17 17) u27 27),Z6934,(R (R Z1276 u17 17) u27 27),(R (R Z1276 u17 17) u27 27)⟩,Z2175,(R u113 Z2937 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z5282 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1465 u124 124),(R Z7297 u16 16),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2326 109),(R Z3234 u64 64)⟩,⟨⟨Z813,Z5761,Z813,Z813⟩,⟨Z1731,Z7507,Z1731,Z1731⟩,(R u113 Z2551 113),Z3503⟩,⟨⟨Z1030,(R (R Z6498 u30 30) u94 94),Z1030,Z1030⟩,⟨Z1973,(R (R (R Z7790 u30 30) u64 64) u94 94),Z1973,Z1973⟩,Z2774,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1102 22),(R (R Z6755 u30 30) u94 94),(R u22 Z1102 22),(R u22 Z1102 22)⟩,Z2006,(R u87 Z2831 87)⟩,⟨⟨Z244,(R (R Z4887 u8 8) u72 72),Z244,Z244⟩,⟨Z1323,(R (R Z7001 u30 30) u94 94),Z1323,Z1323⟩,(R u107 Z2228 107),Z2997⟩,⟨⟨Z596,Z5386,Z596,Z596⟩,⟨Z1575,(R Z7358 u16 16),Z1575,Z1575⟩,(R u45 (R u43 Z2395 43) 45),Z3305⟩,⟨⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R (R Z5832 u60 60) u124 124),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,⟨(R u107 Z1819 107),(R (R Z7634 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1185 87),Z6801,(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2054,(R Z2864 u64 64)⟩,⟨⟨(R u87 Z345 87),Z4947,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1355 u94 94),(R Z7036 u64 64),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2246 43),(R u109 Z3141 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5605 u60 60) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u91 Z1610 91),(R (R Z7394 u16 16) u64 64),(R u91 Z1610 91),(R u91 Z1610 91)⟩,Z2482,Z3352⟩,⟨⟨Z993,(R (R Z6066 u30 30) u94 94),Z993,Z993⟩,⟨Z1875,Z7679,Z1875,Z1875⟩,(R Z2676 u124 124),Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4834 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R Z6900 u64 64),Z1201,Z1201⟩,Z2089,Z2884⟩,⟨⟨(R u14 Z478 14),Z5197,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1430,Z7234,Z1430,Z1430⟩,(R u45 Z2312 45),Z3189⟩,⟨⟨(R Z746 u16 16),Z5715,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1660,(R Z7443 u64 64),Z1660,Z1660⟩,(R u49 Z2523 49),Z3455⟩,⟨⟨Z1009,(R (R Z6314 u30 30) u94 94),Z1009,Z1009⟩,⟨(R u109 Z1925 109),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2725 113),Z3760⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4867 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1284 91),(R Z6945 u64 64),(R u91 Z1284 91),(R u91 Z1284 91)⟩,Z2200,(R Z2968 u60 60)⟩,⟨⟨(R u43 Z530 43),(R (R Z5300 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1490 u30 30),(R Z7303 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2331 45),Z3239⟩,⟨⟨(R Z826 u78 78),Z5779,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1756 u33 33),(R Z7530 u64 64),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2555 113),Z3519⟩,⟨⟨Z1034,(R (R Z6576 u30 30) u94 94),Z1034,Z1034⟩,⟨Z1981,(R (R Z7794 u30 30) u94 94),Z1981,Z1981⟩,(R Z2784 u86 86),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R u22 Z1111 22),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u22 Z1111 22),(R u22 Z1111 22)⟩,Z2021,Z2840⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R Z1333 u30 30),(R (R Z7005 u30 30) u94 94),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u107 Z2233 107),(R u107 Z3037 107)⟩,⟨⟨Z604,Z5395,Z604,Z604⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R (R Z7364 u16 16) u30 30) u94 94),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,(R u109 (R u107 Z2421 107) 109),(R Z3312 u124 124)⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z5844 u60 60) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1837,(R (R Z7653 u30 30) u94 94),Z1837,Z1837⟩,(R Z2650 u60 60),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4790 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1189 87),(R (R Z6839 u30 30) u94 94),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2061,Z2870⟩,⟨⟨(R u65 Z434 65),Z5006,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1387 91),(R (R Z7141 u30 30) u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u107 Z2269 107),(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),Z5620,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z7406,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u49 Z2490 49),Z3382⟩,⟨⟨Z997,(R (R Z6136 u30 30) u94 94),Z997,Z997⟩,⟨Z1880,(R (R Z7701 u30 30) u94 94),Z1880,Z1880⟩,(R Z2680 u124 124),Z3688⟩⟩,⟨⟨⟨Z161,(R (R Z4849 u8 8) u72 72),Z161,Z161⟩,⟨Z1219,Z6910,Z1219,Z1219⟩,(R Z2099 u72 72),Z2888⟩,⟨⟨Z495,Z5207,Z495,Z495⟩,⟨(R u91 Z1441 91),(R Z7256 u64 64),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u109 Z2316 109),Z3205⟩,⟨⟨Z752,Z5731,Z752,Z752⟩,⟨Z1670,(R (R Z7454 u30 30) u94 94),Z1670,Z1670⟩,(R u49 Z2527 49),Z3462⟩,⟨⟨Z1019,(R (R Z6414 u30 30) u94 94),Z1019,Z1019⟩,⟨Z1943,(R (R (R Z7781 u30 30) u64 64) u94 94),Z1943,Z1943⟩,(R u22 Z2749 22),Z3764⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4872 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1293 91),Z6959,(R u91 Z1293 91),(R u91 Z1293 91)⟩,Z2204,(R Z2972 u60 60)⟩,⟨⟨(R u107 Z551 107),(R (R Z5311 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1505,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1505,Z1505⟩,(R u45 Z2337 45),Z3258⟩,⟨⟨Z883,Z5788,Z883,Z883⟩,⟨Z1772,(R Z7551 u64 64),Z1772,Z1772⟩,(R u49 Z2576 49),Z3553⟩,⟨⟨Z1038,(R (R Z6584 u30 30) u94 94),Z1038,Z1038⟩,⟨Z1985,Z7833,Z1985,Z1985⟩,Z2795,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4741 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1177 87),Z6779,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2044,Z2846⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4899 u8 8) u72 72),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1341,(R Z7015 u64 64),Z1341,Z1341⟩,(R u107 Z2237 107),(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z610,Z5404,Z610,Z610⟩,⟨Z1601,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1601,Z1601⟩,(R (R Z2458 u16 16) u64 64),Z3317⟩,⟨⟨(R u91 Z971 91),(R (R Z5863 u60 60) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1856,(R (R Z7657 u30 30) u94 94),Z1856,Z1856⟩,Z2660,Z3633⟩⟩,⟨⟨⟨Z87,(R (R Z4795 u8 8) u72 72),Z87,Z87⟩,⟨(R u87 Z1193 87),(R (R Z6851 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2076,Z2876⟩,⟨⟨Z455,(R (R Z5026 u60 60) u124 124),Z455,Z455⟩,⟨(R u91 Z1409 91),(R Z7183 u16 16),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u107 Z2275 107),(R Z3179 u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z5644 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1625,Z7424,Z1625,Z1625⟩,(R u113 Z2506 113),Z3417⟩,⟨⟨Z1001,(R (R Z6200 u30 30) u94 94),Z1001,Z1001⟩,⟨Z1886,(R (R Z7735 u30 30) u94 94),Z1886,Z1886⟩,(R u49 Z2700 49),Z3713⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4858 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1236 87),(R Z6927 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u49 Z2902 49)⟩,⟨⟨Z505,Z5270,Z505,Z505⟩,⟨(R u91 Z1447 91),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u109 Z2322 109),(R Z3209 u94 94)⟩,⟨⟨Z775,Z5748,Z775,Z775⟩,⟨(R Z1674 u94 94),(R (R Z7459 u30 30) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨Z1026,(R Z6448 u64 64),Z1026,Z1026⟩,⟨Z1962,(R (R Z7785 u30 30) u94 94),Z1962,Z1962⟩,Z2763,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4878 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,(R Z6970 u64 64),Z1309,Z1309⟩,(R u43 Z2213 43),Z2989⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5363,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1510,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1510,Z1510⟩,(R u109 Z2357 109),Z3263⟩,⟨⟨Z924,Z5796,Z924,Z924⟩,⟨Z1777,(R (R Z7588 u30 30) u94 94),Z1777,Z1777⟩,(R u113 Z2603 113),Z3566⟩,⟨⟨(R (R Z1068 u17 17) u23 23),(R (R Z6592 u30 30) u94 94),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,Z1989,Z2816,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1098 22),(R Z6625 u64 64),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z1994,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z232 65),(R (R Z4884 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,(R Z6981 u64 64),Z1317,Z1317⟩,(R u43 Z2224 43),(R Z2994 u124 124)⟩,⟨⟨(R Z588 u16 16),Z5381,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3299⟩,⟨⟨(R Z933 u81 81),Z5819,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u43 Z1789 43),(R (R Z7601 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1182 87),Z6794,(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2050,Z2856⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4934 u60 60) u124 124),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1349,Z7032,Z1349,Z1349⟩,Z2242,(R u109 Z3134 109)⟩,⟨⟨Z616,Z5413,Z616,Z616⟩,⟨(R u87 Z1606 87),(R Z7389 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2478,Z3326⟩,⟨⟨Z990,(R (R Z5994 u30 30) u94 94),Z990,Z990⟩,⟨Z1867,Z7675,Z1867,Z1867⟩,Z2670,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4830 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1198 87),(R Z6882 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2083,Z2881⟩,⟨⟨(R u14 Z472 14),(R (R Z5051 u60 60) u124 124),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1424,(R Z7214 u64 64),Z1424,Z1424⟩,(R u45 Z2309 45),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5651 u60 60) u124 124),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1657,Z7431,Z1657,Z1657⟩,(R u113 Z2515 113),Z3451⟩,⟨⟨Z1006,(R Z6266 u16 16),Z1006,Z1006⟩,⟨(R u45 Z1892 45),(R (R Z7770 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2718 113),Z3756⟩⟩,⟨⟨⟨Z182,(R (R Z4864 u8 8) u72 72),Z182,Z182⟩,⟨(R (R Z1278 u17 17) u27 27),(R (R Z6937 u30 30) u94 94),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,Z2177,Z2942⟩,⟨⟨(R Z511 u78 78),(R (R Z5289 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1466,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1466,Z1466⟩,(R u109 Z2327 109),(R Z3235 u64 64)⟩,⟨⟨Z822,Z5767,Z822,Z822⟩,⟨Z1742,Z7508,Z1742,Z1742⟩,(R u113 Z2552 113),Z3505⟩,⟨⟨Z1031,(R (R Z6534 u30 30) u94 94),Z1031,Z1031⟩,⟨Z1975,(R (R Z7791 u30 30) u94 94),Z1975,Z1975⟩,Z2777,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1105 22),(R Z6763 u64 64),(R u22 Z1105 22),(R u22 Z1105 22)⟩,Z2017,(R u87 Z2832 87)⟩,⟨⟨Z247,(R (R Z4888 u8 8) u72 72),Z247,Z247⟩,⟨Z1327,(R (R Z7002 u30 30) u94 94),Z1327,Z1327⟩,(R u107 Z2229 107),(R Z2998 u124 124)⟩,⟨⟨Z597,(R (R Z5387 u60 60) u124 124),Z597,Z597⟩,⟨Z1576,(R (R Z7361 u16 16) u64 64),Z1576,Z1576⟩,(R u109 (R u107 Z2409 107) 109),Z3306⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5835 u60 60) u124 124),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u107 Z1827 107),(R (R Z7643 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4782 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1186 87),Z6819,(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2055,Z2867⟩,⟨⟨(R u87 Z346 87),(R (R Z4949 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1356 u94 94),(R (R (R Z7059 u16 16) u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2247 43),(R u109 Z3143 109)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5612,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u91 Z1611 91),Z7399,(R u91 Z1611 91),(R u91 Z1611 91)⟩,Z2483,Z3353⟩,⟨⟨Z994,(R (R Z6068 u30 30) u94 94),Z994,Z994⟩,⟨Z1876,Z7682,Z1876,Z1876⟩,Z2677,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1212 22),(R Z6901 u16 16),(R u22 Z1212 22),(R u22 Z1212 22)⟩,Z2092,Z2885⟩,⟨⟨Z483,Z5198,Z483,Z483⟩,⟨(R Z1434 u27 27),(R (R Z7239 u30 30) u94 94),(R Z1434 u27 27),(R Z1434 u27 27)⟩,(R u109 Z2313 109),Z3195⟩,⟨⟨(R Z747 u16 16),Z5716,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1661,(R (R Z7444 u30 30) u94 94),Z1661,Z1661⟩,(R u49 Z2524 49),Z3456⟩,⟨⟨Z1016,(R (R Z6316 u30 30) u94 94),Z1016,Z1016⟩,⟨(R u109 Z1930 109),(R (R Z7776 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2726 113),Z3761⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4868 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1286,Z6949,Z1286,Z1286⟩,Z2201,(R Z2969 u60 60)⟩,⟨⟨(R u107 Z542 107),(R (R Z5304 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1491 u30 30),(R Z7304 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2332 45),Z3241⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5782,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1768,(R (R Z7533 u30 30) u94 94),Z1768,Z1768⟩,(R u113 Z2556 113),Z3545⟩,⟨⟨Z1035,(R (R Z6578 u30 30) u94 94),Z1035,Z1035⟩,⟨Z1982,(R (R (R Z7795 u30 30) u64 64) u94 94),Z1982,Z1982⟩,(R Z2785 u86 86),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1114 22),(R Z6774 u16 16),(R u22 Z1114 22),(R u22 Z1114 22)⟩,Z2032,Z2841⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4896 u8 8) u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1335,(R (R Z7006 u30 30) u94 94),Z1335,Z1335⟩,(R u107 Z2234 107),(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z605,Z5399,Z605,Z605⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R (R Z7365 u16 16) u30 30) u94 94),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,Z2435,(R Z3313 u124 124)⟩,⟨⟨(R u87 Z968 87),(R (R Z5854 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R (R Z7654 u30 30) u94 94),Z1849,Z1849⟩,Z2651,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4791 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1190 87),Z6843,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2063,Z2871⟩,⟨⟨(R u65 Z437 65),(R (R Z5009 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u107 Z2270 107),(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z5622 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z7411,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u49 Z2491 49),Z3385⟩,⟨⟨Z998,(R Z6170 u16 16),Z998,Z998⟩,⟨Z1882,(R (R Z7703 u30 30) u94 94),Z1882,Z1882⟩,(R u49 Z2682 49),Z3696⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4851 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z6918 u16 16),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,(R Z2100 u72 72),Z2889⟩,⟨⟨Z499,(R (R Z5244 u60 60) u124 124),Z499,Z499⟩,⟨(R u91 Z1442 91),(R (R Z7257 u30 30) u94 94),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u109 Z2317 109),(R Z3206 u94 94)⟩,⟨⟨Z755,(R (R Z5735 u60 60) u124 124),Z755,Z755⟩,⟨Z1671,(R (R Z7455 u30 30) u94 94),Z1671,Z1671⟩,(R u49 Z2528 49),Z3465⟩,⟨⟨Z1021,(R (R Z6416 u30 30) u94 94),Z1021,Z1021⟩,⟨Z1955,(R (R Z7782 u30 30) u94 94),Z1955,Z1955⟩,(R u22 Z2750 22),Z3765⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1296 91),Z6961,(R u91 Z1296 91),(R u91 Z1296 91)⟩,Z2205,Z2978⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5347,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1506,(R Z7315 u16 16),Z1506,Z1506⟩,(R u45 (R u14 Z2338 14) 45),Z3260⟩,⟨⟨(R u22 Z894 22),Z5789,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1773,(R (R Z7569 u30 30) u94 94),Z1773,Z1773⟩,(R u49 Z2579 49),Z3555⟩,⟨⟨Z1040,(R (R Z6586 u30 30) u94 94),Z1040,Z1040⟩,⟨Z1986,Z7834,Z1986,Z1986⟩,(R Z2809 u23 23),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4742 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1178 87),Z6781,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2046,Z2847⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1342,Z7017,Z1342,Z1342⟩,(R u107 Z2238 107),Z3105⟩,⟨⟨Z612,(R (R Z5405 u60 60) u124 124),Z612,Z612⟩,⟨Z1602,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z1602,Z1602⟩,(R (R Z2459 u16 16) u64 64),Z3319⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5866 u60 60) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1858,(R (R Z7658 u30 30) u94 94),Z1858,Z1858⟩,Z2661,Z3637⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z88,Z88⟩,⟨(R u87 Z1194 87),(R (R Z6852 u30 30) u94 94),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2077,Z2877⟩,⟨⟨Z459,(R (R Z5033 u60 60) u124 124),Z459,Z459⟩,⟨(R u91 Z1410 91),(R Z7184 u16 16),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u107 Z2277 107),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5645,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1630,(R (R Z7425 u30 30) u94 94),Z1630,Z1630⟩,(R u113 Z2507 113),Z3418⟩,⟨⟨Z1002,(R Z6230 u64 64),Z1002,Z1002⟩,⟨Z1887,(R (R Z7736 u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2708 113),Z3715⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4859 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1245,(R Z6930 u16 16),Z1245,Z1245⟩,(R u109 (R u107 Z2140 107) 109),(R u113 Z2921 113)⟩,⟨⟨(R Z506 u78 78),Z5271,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1450,Z7280,Z1450,Z1450⟩,(R u109 Z2323 109),(R Z3210 u94 94)⟩,⟨⟨Z776,(R (R Z5750 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1675 u94 94),(R (R (R Z7460 u30 30) u64 64) u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u49 Z2532 49),Z3498⟩,⟨⟨Z1027,(R (R Z6458 u30 30) u94 94),Z1027,Z1027⟩,⟨Z1964,(R (R (R Z7786 u30 30) u64 64) u94 94),Z1964,Z1964⟩,Z2768,Z3794⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4879 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1310,(R (R Z6973 u30 30) u94 94),Z1310,Z1310⟩,(R u43 Z2214 43),Z2990⟩,⟨⟨Z565,(R (R Z5370 u60 60) u124 124),Z565,Z565⟩,⟨(R Z1513 u94 94),(R Z7333 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2358 109),Z3292⟩,⟨⟨Z929,Z5798,Z929,Z929⟩,⟨(R Z1780 u97 97),(R (R Z7597 u30 30) u94 94),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2604 113),Z3570⟩,⟨⟨(R u87 Z1082 87),(R (R Z6594 u30 30) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z1990,(R u87 Z2817 87),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1099 22),(R Z6715 u16 16),(R u22 Z1099 22),(R u22 Z1099 22)⟩,Z1995,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z237 65),(R (R Z4885 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,(R (R Z6983 u30 30) u94 94),Z1321,Z1321⟩,(R u107 Z2226 107),(R Z2995 u124 124)⟩,⟨⟨(R Z591 u16 16),Z5382,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1518,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1518,Z1518⟩,(R u45 (R u43 Z2393 43) 45),Z3300⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R Z5825 u60 60) u124 124),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R u107 Z1815 107),(R (R Z7603 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113),Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4749 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1183 87),Z6796,(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2051,Z2859⟩,⟨⟨(R u87 Z340 87),Z4939,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1353,(R Z7033 u64 64),Z1353,Z1353⟩,(R u43 Z2243 43),(R u109 Z3137 109)⟩,⟨⟨Z617,(R (R Z5415 u60 60) u124 124),Z617,Z617⟩,⟨(R u87 Z1607 87),(R (R Z7391 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2480,Z3337⟩,⟨⟨Z991,(R (R Z5996 u30 30) u94 94),Z991,Z991⟩,⟨Z1869,(R Z7677 u64 64),Z1869,Z1869⟩,Z2673,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4831 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1199 87),(R Z6883 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2086,Z2882⟩,⟨⟨Z475,(R (R Z5054 u60 60) u124 124),Z475,Z475⟩,⟨Z1425,(R (R Z7218 u30 30) u94 94),Z1425,Z1425⟩,(R u45 Z2310 45),Z3185⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5709,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1658,(R Z7433 u64 64),Z1658,Z1658⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3452⟩,⟨⟨Z1007,(R Z6286 u16 16),Z1007,Z1007⟩,⟨(R u109 Z1918 109),(R (R Z7772 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2719 113),Z3758⟩⟩,⟨⟨⟨Z183,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z183,Z183⟩,⟨(R u91 Z1281 91),Z6939,(R u91 Z1281 91),(R u91 Z1281 91)⟩,Z2178,Z2946⟩,⟨⟨Z512,(R (R Z5295 u60 60) u124 124),Z512,Z512⟩,⟨Z1477,(R Z7300 u16 16),Z1477,Z1477⟩,(R u109 Z2328 109),(R Z3236 u64 64)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5770,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1754 u33 33),(R (R Z7522 u30 30) u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2553 113),Z3506⟩,⟨⟨Z1032,(R (R Z6572 u30 30) u94 94),Z1032,Z1032⟩,⟨Z1976,(R (R Z7792 u30 30) u94 94),Z1976,Z1976⟩,(R Z2782 u86 86),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1107 22),(R Z6764 u16 16),(R u22 Z1107 22),(R u22 Z1107 22)⟩,Z2018,(R u87 Z2833 87)⟩,⟨⟨(R u22 (R u14 Z255 14) 22),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R Z1329 u30 30),(R (R Z7003 u30 30) u94 94),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u107 Z2230 107),Z2999⟩,⟨⟨Z602,Z5393,Z602,Z602⟩,⟨Z1582,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1582,Z1582⟩,(R u109 (R u107 Z2419 107) 109),Z3310⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R (R Z5836 u60 60) u124 124),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R u107 Z1828 107),Z7647,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4786 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1187 87),(R (R Z6820 u30 30) u94 94),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2057,Z2868⟩,⟨⟨(R Z348 u72 72),Z4986,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1358 u94 94),(R (R Z7073 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2249 43),(R u109 Z3145 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z5614 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),Z7401,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2484,Z3357⟩,⟨⟨Z995,Z6120,Z995,Z995⟩,⟨Z1877,(R (R Z7688 u30 30) u94 94),Z1877,Z1877⟩,(R Z2678 u124 124),Z3684⟩⟩,⟨⟨⟨Z139,(R (R Z4836 u8 8) u72 72),Z139,Z139⟩,⟨(R u22 Z1214 22),Z6902,(R u22 Z1214 22),(R u22 Z1214 22)⟩,Z2096,Z2886⟩,⟨⟨Z488,(R (R Z5205 u60 60) u124 124),Z488,Z488⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z7247 u64 64),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,(R u109 Z2314 109),Z3198⟩,⟨⟨(R Z748 u16 16),(R (R Z5722 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1668,Z7448,Z1668,Z1668⟩,(R u49 Z2525 49),Z3458⟩,⟨⟨Z1017,(R (R Z6366 u30 30) u94 94),Z1017,Z1017⟩,⟨(R u109 Z1931 109),(R (R Z7777 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734,Z3762⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4869 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1287,(R (R Z6950 u30 30) u94 94),Z1287,Z1287⟩,Z2202,(R Z2970 u60 60)⟩,⟨⟨(R u107 Z545 107),(R (R Z5307 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1503,(R (R Z7306 u16 16) u64 64),Z1503,Z1503⟩,(R u45 (R u14 Z2333 14) 45),Z3242⟩,⟨⟨(R Z828 u72 72),(R (R Z5783 u60 60) u124 124),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1769,(R (R Z7535 u30 30) u94 94),Z1769,Z1769⟩,(R u113 Z2557 113),Z3547⟩,⟨⟨Z1036,(R (R Z6580 u30 30) u94 94),Z1036,Z1036⟩,⟨Z1983,(R (R (R Z7796 u30 30) u64 64) u94 94),Z1983,Z1983⟩,(R Z2786 u86 86),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1175 87),(R Z6775 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2041,Z2843⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4897 u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1336,(R (R Z7007 u30 30) u94 94),Z1336,Z1336⟩,(R u107 Z2235 107),(R u107 Z3042 107)⟩,⟨⟨Z608,(R (R Z5400 u60 60) u124 124),Z608,Z608⟩,⟨(R u91 Z1599 91),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R Z2456 u64 64),(R Z3315 u124 124)⟩,⟨⟨(R u87 Z969 87),(R (R Z5857 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R (R Z7655 u30 30) u94 94),Z1850,Z1850⟩,(R Z2653 u60 60),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4792 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1191 87),(R (R Z6849 u30 30) u94 94),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2066,Z2873⟩,⟨⟨(R u65 Z440 65),(R (R Z5018 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1407 91),Z7159,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u107 Z2272 107),Z3153⟩,⟨⟨(R u109 Z663 109),Z5633,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1617 91),(R (R Z7414 u30 30) u94 94),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u49 Z2496 49),Z3388⟩,⟨⟨Z999,(R Z6172 u16 16),Z999,Z999⟩,⟨Z1884,(R (R (R Z7704 u30 30) u64 64) u94 94),Z1884,Z1884⟩,(R u49 Z2688 49),Z3708⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4854 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1232 87),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R Z2101 u72 72),Z2890⟩,⟨⟨Z500,(R (R Z5265 u60 60) u124 124),Z500,Z500⟩,⟨(R u91 Z1444 91),(R (R Z7261 u30 30) u94 94),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u109 Z2320 109),(R Z3207 u94 94)⟩,⟨⟨Z773,(R (R Z5740 u60 60) u124 124),Z773,Z773⟩,⟨(R Z1672 u94 94),(R (R Z7456 u30 30) u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u49 Z2529 49),Z3467⟩,⟨⟨Z1022,Z6428,Z1022,Z1022⟩,⟨Z1956,(R (R Z7783 u30 30) u94 94),Z1956,Z1956⟩,(R u22 Z2754 22),Z3767⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4874 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1305 u81 81),(R (R Z6962 u30 30) u94 94),(R Z1305 u81 81),(R Z1305 u81 81)⟩,Z2206,Z2979⟩,⟨⟨(R u107 Z556 107),(R (R Z5349 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,(R Z7316 u16 16),Z1507,Z1507⟩,(R u45 (R u14 Z2339 14) 45),Z3261⟩,⟨⟨(R Z907 u17 17),Z5792,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1774,Z7574,Z1774,Z1774⟩,(R u49 Z2588 49),Z3560⟩,⟨⟨Z1041,(R (R Z6588 u30 30) u94 94),Z1041,Z1041⟩,⟨Z1987,Z7837,Z1987,Z1987⟩,(R Z2810 u23 23),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4743 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1179 87),(R (R Z6784 u30 30) u94 94),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2047,Z2850⟩,⟨⟨Z300,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z300,Z300⟩,⟨Z1343,(R Z7021 u64 64),Z1343,Z1343⟩,(R u107 Z2239 107),(R u45 Z3108 45)⟩,⟨⟨Z613,Z5406,Z613,Z613⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z7376 u16 16) u64 64),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R (R Z2460 u16 16) u64 64),Z3321⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5867 u60 60) u124 124),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1859,(R (R (R Z7659 u30 30) u64 64) u94 94),Z1859,Z1859⟩,Z2664,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4797 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1195 87),(R (R Z6854 u30 30) u94 94),(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2078,Z2878⟩,⟨⟨(R u14 Z460 14),(R (R Z5039 u60 60) u124 124),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 Z1411 91),(R (R Z7193 u30 30) u94 94),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R Z2294 u124 124),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5646,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7427,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2508 113),Z3432⟩,⟨⟨Z1003,(R Z6244 u16 16),Z1003,Z1003⟩,⟨Z1888,(R (R Z7737 u30 30) u94 94),Z1888,Z1888⟩,(R u113 Z2712 113),Z3733⟩⟩,⟨⟨⟨Z176,(R (R Z4860 u8 8) u72 72),Z176,Z176⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z6931 u16 16) u64 64),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R u109 (R u107 Z2141 107) 109),(R u113 Z2924 113)⟩,⟨⟨(R Z507 u78 78),Z5273,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1451,(R Z7293 u16 16),Z1451,Z1451⟩,(R u109 Z2324 109),Z3211⟩,⟨⟨Z809,(R (R Z5751 u60 60) u124 124),Z809,Z809⟩,⟨Z1676,Z7502,Z1676,Z1676⟩,(R u113 Z2549 113),Z3500⟩,⟨⟨Z1028,(R (R Z6460 u30 30) u94 94),Z1028,Z1028⟩,⟨Z1968,(R (R Z7787 u30 30) u94 94),Z1968,Z1968⟩,Z2771,Z3795⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z4880 u8 8) u60 60) u72 72) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,Z6976,Z1311,Z1311⟩,(R u43 Z2216 43),Z2991⟩,⟨⟨Z579,Z5372,Z579,Z579⟩,⟨(R Z1514 u94 94),(R (R (R Z7334 u16 16) u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2360 109),Z3293⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z5803,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R Z1781 u97 97),(R (R Z7598 u30 30) u94 94),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2605 113),Z3585⟩,⟨⟨(R u87 Z1083 87),(R (R Z6596 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z1991,Z2818,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25146 ok25146)
