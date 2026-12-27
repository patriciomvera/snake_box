import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 1071954578587369522) (lf 57349)) (node (lf 1279038238836817932) (lf 6862900443329807499280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16644472984) (lf 95669054717996) (lf 16644472984) (lf 16644472984)) (node (lf 6241820749) (lf 1044957720908464176) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 1062952877293404198) (lf 79791760533807327459983364)) (node (lf 15503515783) (lf 83565568294936) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 113261777895476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 6272640657369000624136) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 1071964476071067716) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 113254932480028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 116561923440716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 846773496364531724) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 918828887084392492) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 918821190502973470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 680007) (lf 1071972719723921428) (lf 680007) (lf 680007)) (node (lf 16712130791) (lf 846770198366470164) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3408153) (lf 1098986071956291652) (lf 1597575)) (node (lf 8191075032088930599054) (lf 774698305040252944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911211163) (lf 7822230230848925761582) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 130856045215854) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3260741) (lf 855787294702420010) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 10200875032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 9150503897146556252218) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 846774595607740424) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198697607) (lf 3342709) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841409253391) (lf 11677319196) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 139653010145376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040714415) (lf 747685508603494414) (lf 16040714415) (lf 16040714415))) (node (node (lf 954846693886673028) (lf 123158389325888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16308936883) (lf 9372062969021915398174) (lf 16308936883) (lf 16308936883)) (node (lf 2023575) (lf 122608298491966) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 1044916484390387732) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 846773497975144484) (lf 4630814725)) (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 7600959373956556062766) (lf 35738356244511) (lf 35738356244511)) (node (lf 876611) (lf 630578719991365640) (lf 876611) (lf 876611))) (node (node (lf 42332338626565) (lf 3457359) (lf 8560090987698906873904) (lf 42332338626565)) (node (lf 1417261) (lf 1116976278525181976) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1144024264971190336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016101) (lf 1062924286098538504) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361882121) (lf 13087408144) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221927) (lf 524316) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523123217) (lf 116009215295500) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 8781397854696597929998) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 12148170901) (lf 12482723880) (lf 12148170901) (lf 12148170901)) (node (lf 14564368537) (lf 1004407181514620964) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443678942) (lf 792724804620124198) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9597689991) (lf 3260715) (lf 9003074047650059616292) (lf 9597689991)) (node (lf 125906229502117) (lf 9150485859658302554128) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 900818886352961588) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 765699906710355976) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3391835) (lf 9003056039848619868208) (lf 112711552868493)) (node (lf 130303739125925) (lf 9372062965723380514840) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 1144050653250650176) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 103364831576076) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773261) (lf 878297595452440606) (lf 97317584773261) (lf 97317584773261)) (node (lf 8781505959783715651726) (lf 837756396002148382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 1062965520066510862) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 738678309751390228) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 119307280490633) (lf 8264825971336519286800) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466535) (lf 927853678659469352) (lf 1466535) (lf 1466535)) (node (lf 2056413) (lf 1044957720237375526) (lf 2056413) (lf 2056413)) (node (lf 3285391) (lf 1062942981286101034) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3326223) (lf 12617777232) (lf 155655)) (node (lf 10478164980977407000588) (lf 783705503087001616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957843482) (lf 11543248940) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 116010422763570) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869320014209028) (lf 3162431) (lf 8781532975879558823974) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 900803493189877784) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 136351522422836) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 747672310303211528) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431691) (lf 3309933) (lf 130854501072976) (lf 113809185431691)) (node (lf 1433647) (lf 327708) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 116562057658446) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584176538450182190) (lf 9002812825677532119052) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46732801187861) (lf 11678277678) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702673) (lf 1116979577060065310) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038938879508502) (lf 90170691674148) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 7010555462912068419604) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3375389) (lf 134151156957264) (lf 1597587)) (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 8264979110216524578862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714764448) (lf 1098994320306765886) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5033517067) (lf 3408201) (lf 1062952877561839658) (lf 5033517067)) (node (lf 90068884532267569981440010) (lf 7822203197156533583896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 9371873833230728282170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 882808890184990728) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049810447) (lf 12080021532) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 950349690455752712) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372022478413690945710) (lf 103364831592462) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087250813060) (lf 1597504) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16308986035) (lf 927837185984806952) (lf 16308986035) (lf 16308986035)) (node (lf 5973385289) (lf 130856850292846) (lf 5973385289) (lf 5973385289)) (node (lf 17114816699) (lf 765702107344224292) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 8781442902787499622436) (lf 13221568645)) (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 113261375242286) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 846754804398145544) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3293521) (lf 1044938479454978096) (lf 42334217805837)) (node (lf 24741897609229) (lf 8265042148516679974936) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 13690830912) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 720654015100207116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389073414974177288) (lf 107212584779800) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015105904807) (lf 954873077803057180) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750395921) (lf 122608164110348) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 846773496498749454) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261021641035644936) (lf 1144037463741677664) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702322573477) (lf 116553870213160) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885001) (lf 1044957720103157796) (lf 16711885001) (lf 16711885001)) (node (lf 9408965512754617893054) (lf 882796797167697958) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 846773498109362214) (lf 11208351879)) (node (lf 1026919682631049378) (lf 8265060158517142978576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019321196232862) (lf 1116991671687970868) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7852630117) (lf 855771899257929736) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 9002893911361545863218) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 86865713807388) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 8265060189303468556360) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1044923083876270092) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378060) (lf 10940039198) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 35737416622125) (lf 6862972508620426952734) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 116009215361044) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641074869) (lf 801728704534691860) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14563942553) (lf 79167521783824) (lf 14563942553) (lf 14563942553)) (node (lf 1564823) (lf 1008919572671741992) (lf 1564823) (lf 1564823)) (node (lf 1826971) (lf 950357389318963242) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 103365905481776) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 134153036365940) (lf 1106053)) (node (lf 10551960965571011592206) (lf 927820693310341136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105016045559963) (lf 7822338316140471222316) (lf 105016045559963) (lf 105016045559963)) (node (lf 778319) (lf 1071972721737187378) (lf 778319) (lf 778319))) (node (node (lf 84122371432581) (lf 3408193) (lf 8781695105466144456742) (lf 84122371432581)) (node (lf 26940786647049) (lf 10200776728) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 918836583665762362) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 7010528434717234380808) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 3244399) (lf 1099005865044639848) (lf 96217938927759)) (node (lf 61026184060971) (lf 837765192095219740) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097464460) (lf 9372062995410194464846) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718443) (lf 1044938477039058956) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237060) (lf 1144021519816441908) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 32439150206995) (lf 8265042151815214858270) (lf 32439150206995) (lf 32439150206995)) (node (lf 2023641) (lf 116009886548010) (lf 2023641) (lf 2023641)) (node (lf 8121131113) (lf 855787293226024980) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 6494001601647080685604) (lf 1409359877)) (node (lf 123705863905425) (lf 7527055287578597376016) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399665325) (lf 900815587818078254) (lf 103916399665325) (lf 103916399665325)) (node (lf 876645) (lf 1099005866588143720) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3342667) (lf 9002866885365735079978) (lf 13624254603)) (node (lf 102815948431499) (lf 9371756720948718764056) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 9372062984415078187066) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 1071960074534895624) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 61027123585039) (lf 1008908577555300380) (lf 61027123585039) (lf 61027123585039)) (node (lf 999912930287337614) (lf 122608164077576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906709681) (lf 1062937482520002574) (lf 15906709681) (lf 15906709681))) (node (node (lf 1677910023) (lf 13423370312) (lf 1677910023) (lf 1677910023)) (node (lf 29140480991253) (lf 98960341893160) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 1004393987374891044) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 855774099891798052) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 103365099520036) (lf 11074183301)) (node (lf 29140078370853) (lf 927820693310537744) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216607263) (lf 9150593962542034059310) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 720657313366704136) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136398098442) (lf 3424597) (lf 8781505959779352690736) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 9150503878454858579992) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 1117005965339246656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960491) (lf 720657313635139596) (lf 7449960491) (lf 7449960491))) (node (node (lf 79724190736521) (lf 107212987154460) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458746027) (lf 1144026463994478620) (lf 131404458746027) (lf 131404458746027)) (node (lf 12396644407632368042000) (lf 950350790370050062) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 64329148440629) (lf 846774596010393614) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1261056275853246472) (lf 16644595832) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12148056213) (lf 139646432968744) (lf 12148056213) (lf 12148056213)) (node (lf 761931) (lf 950352991003951142) (lf 761931) (lf 761931)) (node (lf 8120967233) (lf 1098969579281874982) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1122313) (lf 3326257) (lf 8560081975002093977638) (lf 1122313)) (node (lf 1368103) (lf 113259361976336) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 7822320306140008218676) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1071944681372106760) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3539297) (lf 104466221760574) (lf 1171471)) (node (lf 130304812916909) (lf 954849988058529820) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194458083372) (lf 7231862344203410636812) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 3422724115) (lf 13086752808) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622097) (lf 9371729702649489375262) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470204565) (lf 950352989795991572) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004367540) (lf 87970862989332) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3959660571) (lf 918813493921284112) (lf 3959660571) (lf 3959660571)) (node (lf 12819259559) (lf 1117015860944044072) (lf 12819259559) (lf 12819259559)) (node (lf 2056395) (lf 116009885892650) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 1044931881311469616) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1098982773421408318) (lf 1597573)) (node (lf 88521357615247) (lf 9664004112) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001394393267) (lf 123156845821996) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 14161510480) (lf 1827023) (lf 1827023))) (node (node (lf 900799099506311300) (lf 3547567) (lf 9002803834970951778346) (lf 900799099506311300)) (node (lf 10920940892388331929608) (lf 83567179005976) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8412670172895966150788) (lf 12482773050) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 7010555456314998652936) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955787) (lf 3178869) (lf 8560172060188781084734) (lf 113810124955787)) (node (lf 34637904994319) (lf 927837185984806940) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139599) (lf 136353669906516) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 720657313769357326) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031319405306755432466) (lf 113260301500446) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728663) (lf 116010423418930) (lf 1728663) (lf 1728663)) (node (lf 16712114409) (lf 1062952876085444628) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 6494019616045590200356) (lf 2483134469)) (node (lf 123156108132496) (lf 9371729694952907980816) (lf 123156108132496) (lf 123156108132496)) (node (lf 103916332548268) (lf 1116988373153087534) (lf 103916332548268) (lf 103916332548268)) (node (lf 876647) (lf 720652915320127496) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3457357) (lf 9003083058147849257002) (lf 11476885643)) (node (lf 8633913991695816810658) (lf 918817891968090136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135754527527676485877828) (lf 954873077803057216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757233557544) (lf 8560145008904202862600) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 26939175854089) (lf 89619861667856) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524510351) (lf 112155286831132) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523156041) (lf 1044951121154342920) (lf 44535523156041) (lf 44535523156041)) (node (lf 15973843120) (lf 846766899428884494) (lf 15973843120) (lf 15973843120))) (node (node (lf 10268893319) (lf 1144026468625399884) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460461703188) (lf 12080021544) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120901657) (lf 950357388916310052) (lf 8120901657) (lf 8120901657)) (node (lf 115457101795695841518534718) (lf 1062939682751217700) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3457321) (lf 1098981674178215972) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1143993478645547024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 9372062977818008420398) (lf 17114325179) (lf 17114325179)) (node (lf 1990851) (lf 666607517010395144) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3359063) (lf 9002893910262034235440) (lf 112709673787531)) (node (lf 97318390292621) (lf 116558433779736) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296242312) (lf 14227767360) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 738678309214519308) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 286748) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384938639) (lf 14227767324) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 116011094360078) (lf 1728707) (lf 1728707)) (node (lf 112434528969722038816768052) (lf 1044938477173276686) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10268893321) (lf 17047249022) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460757) (lf 1008916274136809512) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608356753915930) (lf 1004407181648838694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 855777398426681386) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 855787294433984550) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 136349106503696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 846766899026231304) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3342691) (lf 1098982775300456510) (lf 43432789811215)) (node (lf 130303739076749) (lf 95660598951964) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 139651399532616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 846767998806310924) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1597480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 7822257243650597011486) (lf 35737416572945) (lf 35737416572945)) (node (lf 9002984002601856041108) (lf 950363984912433172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1098966279941685268) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 9663905808) (lf 12550660251) (lf 12550660251)) (node (lf 1482905) (lf 1144050653250650152) (lf 1482905) (lf 1482905)) (node (lf 1810525) (lf 1098994318964588586) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 103366039699506) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 1098976176351641650) (lf 90117)) (node (lf 10478164980977407000588) (lf 711647910256951312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1531963) (lf 9371729710346070769708) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 1071979318672736304) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 1071960076548161574) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 783709901133414424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 116560312827956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 6494001586253917896712) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044590043146) (lf 3342697) (lf 1098986073835339844) (lf 81605370723245044590043146)) (node (lf 8707709976289488486540) (lf 116553870016540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 123158993305676) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 792710505600253964) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 837765192699297838) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681310224) (lf 927828389891932190) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 679959) (lf 1098994317488193556) (lf 679959) (lf 679959)) (node (lf 2040055) (lf 765693305882492948) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1204363) (lf 3424537) (lf 127554087092304) (lf 1204363)) (node (lf 8191210140627843104918) (lf 7527046280379342618640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528610987) (lf 98967723868206) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709890961569) (lf 134154580099188) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1006739467) (lf 3293509) (lf 882808892466692138) (lf 1006739467)) (node (lf 90068884532267570048622626) (lf 7379472332187444281368) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 112162668904506) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 801715505831755784) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049810471) (lf 1144009971319816220) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 139654620758136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485231) (lf 765699907113009166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087250813074) (lf 136352529055808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816485367955) (lf 139648580960286) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002143725928598) (lf 14161281104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 1098959680724140052) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 7010555471708161441828) (lf 9463472261)) (node (lf 352291) (lf 837748699823554576) (lf 352291) (lf 352291)) (node (lf 69823350956091) (lf 7600977388355065577518) (lf 69823350956091) (lf 69823350956091)) (node (lf 942147) (lf 720654014831771656) (lf 942147) (lf 942147))) (node (node (lf 24740957921293) (lf 3539279) (lf 855787295105073200) (lf 24740957921293)) (node (lf 26941055131685) (lf 10201071640) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 927853678659469376) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 1071931485487497224) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 878304192119652376) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015240155279) (lf 139646432968732) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 950349690724188172) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 6494019603950962294798) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302679) (lf 1144030866671910996) (lf 1302679) (lf 1302679)) (node (lf 16443154611) (lf 109955995140136) (lf 16443154611) (lf 16443154611)) (node (lf 15101272265) (lf 950367284521107492) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443547838) (lf 801732003874881574) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 846770199574429734) (lf 10134560903)) (node (lf 125905692565637) (lf 109960827043856) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 918833285130879028) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 792721504474628104) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3539291) (lf 9003083061446384140336) (lf 112711552835717)) (node (lf 103915460059277) (lf 139648178307096) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772262603) (lf 17046683712) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 855771899526365196) (lf 16846250155) (lf 16846250155))) (node (node (lf 97317584773257) (lf 900827138461597726) (lf 97317584773257) (lf 97317584773257)) (node (lf 8781505959783715618958) (lf 86865713889310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 1071972719321268238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 747685509006147604) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14563877013) (lf 9150269686876188377104) (lf 14563877013) (lf 14563877013)) (node (lf 1466519) (lf 954875276826345512) (lf 1466519) (lf 1466519)) (node (lf 1810587) (lf 1062965521677123622) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 1071950180540858410) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 127555966599272) (lf 155659)) (node (lf 1279072873654419468) (lf 79169132494864) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 94905178124557991190806554) (lf 7527172396562072010796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832804045) (lf 1044951123972915250) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3326271) (lf 1044926379995037734) (lf 84122371432583)) (node (lf 26940786663433) (lf 918817891967795224) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 9372062981116543303732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3342701) (lf 134153036005456) (lf 87420906365063)) (node (lf 26941189349415) (lf 139646432772124) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 123159127523406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503516619794991923246) (lf 855787292689154060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83417800140907063963435012) (lf 13087653934) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 10603724830) (lf 11879686289) (lf 11879686289)) (node (lf 1777875) (lf 122606553661476) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 792714903646765076) (lf 2089207) (lf 2089207)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 1062977066146562152) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 9371720687753653223440) (lf 88521357598865) (lf 88521357598865)) (node (lf 9224227824150619963546) (lf 9150422825756193669166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 116011630723140) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9597722763) (lf 3424585) (lf 1071960076816597034) (lf 9597722763)) (node (lf 102816082665643) (lf 95667712540696) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 116560715481146) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 103363220471816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581174410) (lf 3219847) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34637770711055) (lf 1144013269854748700) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 950350789967396872) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960233) (lf 855771899660582926) (lf 16040960233) (lf 16040960233))) (node (node (lf 1237015) (lf 139651063988288) (lf 1237015) (lf 1237015)) (node (lf 133603213598867) (lf 1008901980485435432) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901717) (lf 134154579869812) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 792723705108496420) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 846774597486788644) (lf 10000375941)) (node (lf 1400995) (lf 9371783738148436525072) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 9371873826633658515502) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 7010402333927667777544) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 1062952877964492848) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 9150485864056349065240) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 1144026463994478656) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 6493893502061884063756) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750796) (lf 10939990040) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 96218744414351) (lf 13422362652) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 950340894765252622) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 7010555459613533536270) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 16643981347) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058213) (lf 123151745286184) (lf 12685058213) (lf 12685058213)) (node (lf 14564270233) (lf 1062965521542905892) (lf 14564270233) (lf 14564270233)) (node (lf 8523817057) (lf 91270203179046) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 7010555472807673069606) (lf 13355835527)) (node (lf 1026915284114751620) (lf 112159850332176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592305) (lf 12080119860) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 87970057682952) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401546) (lf 3440993) (lf 1044932977064804402) (lf 918828891648401546)) (node (lf 97318390243469) (lf 900806791724777500) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 112163608428616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639370194860933196) (lf 1071944681640542220) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 792721505079378056) (lf 13087522846) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 26941189365777) (lf 783713200876404766) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206597) (lf 122606285127700) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 103364831641620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14563877001) (lf 783705503086903312) (lf 14563877001) (lf 14563877001)) (node (lf 2023615) (lf 1117009263874179112) (lf 2023615) (lf 2023615)) (node (lf 1728715) (lf 116011094589482) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 855780696961564720) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 882809991307231294) (lf 1138821)) (node (lf 10551960982613777399830) (lf 954842291477217296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528627387) (lf 112161729380396) (lf 138001528627387) (lf 138001528627387)) (node (lf 1040479) (lf 1098994319501459506) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3440961) (lf 9003056034351061729318) (lf 110511187435657)) (node (lf 57727649128485) (lf 1143997876691763224) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 927843783054721082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 765686708812726280) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 3285391) (lf 1071986466303623276) (lf 113810124972175)) (node (lf 34637904994343) (lf 95661806960668) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 139651802185806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 1062952875548573708) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190675) (lf 900827140340645946) (lf 99516071190675) (lf 99516071190675)) (node (lf 11289668610479358230546) (lf 109961766567966) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1777815) (lf 122606956314666) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 882808890990297108) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 846768000416923684) (lf 2483101701)) (node (lf 88521290481808) (lf 7600842263873569800208) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 918829986595995694) (lf 103916332548268) (lf 103916332548268)) (node (lf 942181) (lf 1099005867393450088) (lf 942181) (lf 942181))) (node (node (lf 10403045515) (lf 3375437) (lf 8560172049193664806954) (lf 10403045515)) (node (lf 129205167038635) (lf 8264979098121896673304) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 139650460008506) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004648) (lf 1098981672299167752) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 12482723868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998050958) (lf 950367282642059272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15973843176) (lf 1071944681774759950) (lf 15973843176) (lf 15973843176))) (node (node (lf 2080563207) (lf 1144024269602144328) (lf 2080563207) (lf 2080563207)) (node (lf 64324987412517) (lf 918833285130780712) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 950352990869733412) (lf 6510288921) (lf 6510288921)) (node (lf 8523833455) (lf 882795697656070180) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 1044938478649671716) (lf 13221666949)) (node (lf 55528894308389) (lf 1008885487811166224) (lf 55528894308389) (lf 55528894308389)) (node (lf 11732696719620923932718) (lf 123156980039726) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1990887) (lf 6493920521460625080328) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 9002866888664269963312) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 112160387203096) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 13825065024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 846758103201513484) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417992845) (lf 107214866432028) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403384971407) (lf 954876376337989660) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 950352989393338382) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 855787292823371790) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893333) (lf 1144050655733727352) (lf 10268893333) (lf 10268893333)) (node (lf 16443154597) (lf 918844280247222312) (lf 16443154597) (lf 16443154597)) (node (lf 761883) (lf 1004399485067329574) (lf 761883) (lf 761883)) (node (lf 1729451534196670528) (lf 792727003643379754) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 22541129293831) (lf 3162419) (lf 846774597621006374) (lf 22541129293831)) (node (lf 10846892702916925472774) (lf 9371873810140984098832) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1614019) (lf 9150485879449511854132) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1098966279136378888) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270731) (lf 3162467) (lf 1044939579771912254) (lf 43431850270731)) (node (lf 130304007577741) (lf 1008893184392282140) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 123158724870216) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 738667310071709708) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 109962102112296) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 6862999530218191224862) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 950356288330924052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 1044923084413141012) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3959676955) (lf 927820693310242832) (lf 3959676955) (lf 3959676955)) (node (lf 12819161239) (lf 15033172008) (lf 12819161239) (lf 12819161239)) (node (lf 1663131) (lf 1044951123436044330) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1062946279820984368) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 107762877595716) (lf 1138823)) (node (lf 105014166282395) (lf 1143993478645350416) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399583387) (lf 136350985551916) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089183) (lf 127557510332520) (lf 2089183) (lf 2089183))) (node (node (lf 900803497552822404) (lf 3178821) (lf 801734197529428010) (lf 900803497552822404)) (node (lf 1400875) (lf 918817891967893528) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1144016568389730362) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 792708306576998408) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697611) (lf 3228021) (lf 9003083069142965534782) (lf 113811198697611)) (node (lf 61027123601455) (lf 954858784151683100) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523106831) (lf 139652204838996) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 6124985643284297842702) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 109964249595968) (lf 117110136316053) (lf 117110136316053)) (node (lf 11289920815357025861650) (lf 116558836432926) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023647) (lf 122607493185586) (lf 2023647) (lf 2023647)) (node (lf 16712114393) (lf 1098981673104474132) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 846770199440212004) (lf 4630618117)) (node (lf 1008894837821472912) (lf 810727102059282448) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685050028) (lf 11677466670) (lf 12685050028) (lf 12685050028)) (node (lf 942183) (lf 6493884492663606050824) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3359055) (lf 846774598292095024) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 927825091357048856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 1008916274136809536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016103) (lf 8781505937789120135176) (lf 16712016103) (lf 16712016103))) (node (node (lf 44531361898505) (lf 878304191582781456) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221931) (lf 113254932676636) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750412365) (lf 1062965519663857672) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973810352) (lf 6494001589552452780046) (lf 15973810352) (lf 15973810352))) (node (node (lf 1253527) (lf 13825761358) (lf 1253527) (lf 1253527)) (node (lf 1387172460461588500) (lf 1144013269854748712) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 116011094540324) (lf 15101272277) (lf 15101272277)) (node (lf 140204578889967) (lf 1071946882005975076) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 882795692287361060) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 7527172381168909221904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911243935) (lf 139649654702126) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990819) (lf 8781316786604770230280) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3424599) (lf 1044931877553176624) (lf 112711552835723)) (node (lf 130304007577771) (lf 9371900836136794882072) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 15033172032) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 747685508469276684) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773263) (lf 1335324) (lf 97317584773263) (lf 97317584773263)) (node (lf 131404458745999) (lf 15033171996) (lf 131404458745999) (lf 131404458745999)) (node (lf 1990867) (lf 122608164126734) (lf 1990867) (lf 1990867)) (node (lf 13724904574675183108148) (lf 1062952875682791438) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88520954912905) (lf 684626310076760080) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322458773) (lf 1117002666804314152) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 950367284655325222) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 882798996190953514) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 882808892198256678) (lf 40134926016521)) (node (lf 10847144907794593103878) (lf 9372062961325334003728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 9150503893848021368884) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 7231862342004387381256) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3178857) (lf 107764756643908) (lf 43433863553039)) (node (lf 130304812884109) (lf 4295295004) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 8265069198701746569292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8560036924712169029644) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 139651063988264) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 9150422816960100646942) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 950367283447365652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 846766899831537684) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 1143993478645252112) (lf 12550627475) (lf 12550627475)) (node (lf 2039989) (lf 17046683688) (lf 2039989) (lf 2039989)) (node (lf 6510321749) (lf 116011094638640) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 882803394237464626) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 104466222415934) (lf 155653)) (node (lf 1279072873654468628) (lf 86871082516496) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 34638576115755) (lf 7527082324569524437036) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 116011094655026) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 1098981674312433702) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 837753097467166744) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 123157382692916) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 846767998537875464) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3178861) (lf 127555966140496) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 123151745089564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 136353133035596) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 8560081960708442816524) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074117) (lf 95668450885678) (lf 46730922074117) (lf 46730922074117)) (node (lf 11215908654132547092496) (lf 954849988058808350) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 581655) (lf 90170691575844) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 9002776801278559600660) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335435) (lf 3473689) (lf 129753110380624) (lf 1335435)) (node (lf 8191210140627843104910) (lf 7600833256674315042832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7010609527555859234970) (lf 9371756733043346669614) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709958095064) (lf 1044957721847988286) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 2885787659) (lf 3342661) (lf 103365502173226) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 94568200896536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 9150512904345811009594) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 8560090965708674318344) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637770743823) (lf 837768490630152220) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 116009886015530) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 792721504877281294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 1335360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213615283) (lf 11543085096) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 129756533358700) (lf 1777753) (lf 1777753)) (node (lf 17114816755) (lf 9003074038853966594068) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 792723699739787300) (lf 10000343173)) (node (lf 417827) (lf 8264979093723850162192) (lf 417827) (lf 417827)) (node (lf 35738356146207) (lf 8265060175009817395246) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 6272532570977943535624) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3211601) (lf 882808892869345328) (lf 42333143965709)) (node (lf 26941055131661) (lf 1143997876692058136) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 1008918473160097856) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 1098953083654373384) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398537) (lf 83567178965016) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458762415) (lf 918844280247222300) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750395977) (lf 950352989259120652) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 846770197963816974) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237127) (lf 15033720928) (lf 1237127) (lf 1237127)) (node (lf 103915996995749) (lf 112155286831144) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950553) (lf 116009483239460) (lf 16711950553) (lf 16711950553)) (node (lf 1148555359906676926) (lf 103365234393126) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 765703201487142950) (lf 11208302727)) (node (lf 125906229436549) (lf 9371846788543219826704) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 954862082686713908) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 801728703729385480) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 3318163) (lf 1062952878098710578) (lf 774698310208405636)) (node (lf 130304812884139) (lf 86864103194652) (lf 130304812884139) (lf 130304812884139)) (node (lf 13758980235) (lf 7600977402648716738632) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 882793497290637324) (lf 15772246187) (lf 15772246187))) (node (node (lf 720655664502898824) (lf 918841536971112478) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 10603528222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 1071979316391034894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 765699907515662356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805780617) (lf 83572547584016) (lf 10805780617) (lf 10805780617)) (node (lf 2023603) (lf 1008918473160097832) (lf 2023603) (lf 2023603)) (node (lf 1827019) (lf 1098994318696153126) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 1098971778305130538) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3408145) (lf 129754989854828) (lf 548883)) (node (lf 1302559) (lf 900799095143464976) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 7822320301741961707564) (lf 105016045559987) (lf 105016045559987)) (node (lf 123160135106764) (lf 1044957721042681906) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 110510650499207) (lf 3350935) (lf 1071947978161913894) (lf 110510650499207)) (node (lf 57727649128487) (lf 927825091356753944) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 139650057355316) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 6494019600652427411464) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387271) (lf 3162479) (lf 1062977068025610344) (lf 96216999387271)) (node (lf 34637904994347) (lf 11543085084) (lf 34637904994347) (lf 34637904994347)) (node (lf 990904631520952460) (lf 9371954909019137376334) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584176538449985582) (lf 882808890453426188) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 83418980732527781374738436) (lf 12080930868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 1144001175226941470) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827033) (lf 116009618112550) (lf 1827033) (lf 1827033)) (node (lf 2023655) (lf 8560081965106489327636) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 3440925) (lf 1071986464424575084) (lf 1089541)) (node (lf 123705863954585) (lf 6862972500923845558288) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224218816401005428890) (lf 102266258800686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958062240) (lf 1062965523690389572) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 10403029131) (lf 3457353) (lf 1098981674580869162) (lf 10403029131)) (node (lf 96218878664843) (lf 810731500105793560) (lf 96218878664843) (lf 96218878664843)) (node (lf 40136939708425) (lf 123157785346106) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1044938476770623496) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174406) (lf 3416479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61027123585063) (lf 102258876825628) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 950352988990685192) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960177) (lf 882793497424855054) (lf 16040960177) (lf 16040960177))) (node (node (lf 1677910035) (lf 918844288233209928) (lf 1677910035) (lf 1677910035)) (node (lf 8929061900174174208146) (lf 11677319208) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385241) (lf 134155385176180) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 801730904363253796) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 855787294299766820) (lf 11074117765)) (node (lf 1466531) (lf 900799095143661584) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 116559910174766) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 639585919246123016) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 1071960077219250224) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 109961363914776) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 954876376337989696) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 846754804666581004) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750792) (lf 13087473688) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403384971431) (lf 927853678659469340) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396576851988690042896) (lf 122606285078542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 792711605111881742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056275853262868) (lf 16644333688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685058197) (lf 136347495432232) (lf 12685058197) (lf 12685058197)) (node (lf 16711884953) (lf 1071972720797663268) (lf 16711884953) (lf 16711884953)) (node (lf 8523817025) (lf 1062940782262845478) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 7231916401692590342182) (lf 11208417415)) (node (lf 1026919682161262724) (lf 9371864802941729341456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 175926223028272) (lf 1144013269854847028) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 1044923083607834632) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3473761) (lf 9003074055346641010738) (lf 918828891447050372)) (node (lf 130304007577765) (lf 918821190502694940) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 8265069196502723313736) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933164) (lf 1098966279404814348) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 792721505079361672) (lf 1144021518340046878) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416622121) (lf 7600842271570151194654) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 950349691261059092) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498644) (lf 855771900063236116) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7969714099905612644488) (lf 79169132396560) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1368215) (lf 14227767336) (lf 1368215) (lf 1368215)) (node (lf 2056403) (lf 950363986388828202) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 882802294725836848) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 104464342712382) (lf 1204357)) (node (lf 10551960982613777399822) (lf 1008885487810969616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916399648939) (lf 113261241024556) (lf 103916399648939) (lf 103916399648939)) (node (lf 778271) (lf 116011228954686) (lf 778271) (lf 778271))) (node (node (lf 684626317392527492) (lf 3473729) (lf 846773498377797674) (lf 684626317392527492)) (node (lf 57727112224777) (lf 6641539518842936737816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 954865381221597242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 8781415865796572561416) (lf 7449927751) (lf 7449927751))) (node (node (lf 113811198713999) (lf 3342703) (lf 1099008064067895404) (lf 113811198713999)) (node (lf 26941189316623) (lf 900815587817930780) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 123159530176596) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943791) (lf 1071960074803331084) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235091) (lf 918841538850160698) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920815357093109794) (lf 8265060166213724373022) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1728711) (lf 116010289201200) (lf 1728711) (lf 1728711)) (node (lf 16712130793) (lf 103364025778196) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 747687703466000420) (lf 4630585349)) (node (lf 1008894837821472912) (lf 8264925050528321617936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685099188) (lf 927837185984954414) (lf 12685099188) (lf 12685099188)) (node (lf 827459) (lf 1099008065611399276) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 3391821) (lf 1044928579018293290) (lf 11476787339)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 918844280247222336) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 7231979435594699227144) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854093) (lf 3244417) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524510375) (lf 1144016568389681180) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770998018190) (lf 116007604191240) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 130857723297968) (lf 1098966279539032078) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10268893331) (lf 927853686511222860) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412501) (lf 954862082686615592) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 950356289404665892) (lf 8120901705) (lf 8120901705)) (node (lf 8523800639) (lf 90170691551268) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 1062952877159186468) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 1116971880478670864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9371954891426951331886) (lf 12819325103) (lf 12819325103)) (node (lf 1990891) (lf 846758102933078024) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098436) (lf 3490133) (lf 882802289357127728) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 7822347312344609701912) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 1144027563506122816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 666609716033650700) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 109964249595932) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015105872015) (lf 13825064988) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 1004399483456716814) (lf 696403) (lf 696403)) (node (lf 64328208916533) (lf 882808890587643918) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88520954929289) (lf 1144050657881211000) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443154581) (lf 927851479636181032) (lf 16443154581) (lf 16443154581)) (node (lf 614427) (lf 116011094556710) (lf 614427) (lf 614427)) (node (lf 211114286383168) (lf 801734202898137130) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 40134925950983) (lf 3195187) (lf 801731998506172454) (lf 40134925950983)) (node (lf 10847144907794660253730) (lf 116557896908816) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1630403) (lf 109963242962996) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733))) (node (node (lf 43431850270727) (lf 3228003) (lf 1062953978281427006) (lf 43431850270727)) (node (lf 103915460010125) (lf 10603446300) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 136352864600136) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 9002749775282748817420) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 123156241842216) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 98966650126366) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117540287063797563540) (lf 950357387842568212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 1062937482922655764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671579283) (lf 1008885487810871312) (lf 10671579283) (lf 10671579283)) (node (lf 16577454247) (lf 1144037459110920232) (lf 16577454247) (lf 16577454247)) (node (lf 2056347) (lf 1062965521945559082) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 1071953479075741744) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1062957274937262148) (lf 1204359)) (node (lf 88521357582479) (lf 6420241635954756255760) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001394393259) (lf 139649520484396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826975) (lf 129756533588076) (lf 1826975) (lf 1826975))) (node (node (lf 900803498022609030) (lf 3195205) (lf 8560090984400371990570) (lf 900803498022609030)) (node (lf 32438747504683) (lf 954846689523728408) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302198343) (lf 9150485882748046737466) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 8560081958509419560968) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 3277173) (lf 1098986069003206724) (lf 96217938911367)) (node (lf 61026184060943) (lf 1008901980485435420) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 136354475212896) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 846758103335731214) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283269) (lf 112163272884288) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 123155906297886) (lf 12550840499) (lf 12550840499)) (node (lf 2023623) (lf 14161510560) (lf 2023623) (lf 2023623)) (node (lf 16712016089) (lf 882786896194338836) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 765702101975515172) (lf 2483200005)) (node (lf 123156108083344) (lf 7527082309176361648144) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 1144009971319963694) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 846753704886501384) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 7231925414389403238448) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 954846689523925016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 1117002666804314176) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 882780299124572168) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 79169334018064) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015240155303) (lf 116553870213148) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 1071972718918615048) (lf 44535523155985) (lf 44535523155985)) (node (lf 15839592624) (lf 846767998940528654) (lf 15839592624) (lf 15839592624))) (node (node (lf 10671546515) (lf 13826023502) (lf 10671546515) (lf 10671546515)) (node (lf 12685058227) (lf 102258876825640) (lf 12685058227) (lf 12685058227)) (node (lf 14564368585) (lf 122608164306980) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 1098968479770247204) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 9002893903664964468772) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 7822320286348798918672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866543) (lf 837768491032854580) (lf 140200551866543) (lf 140200551866543)) (node (lf 8929278100447367282850) (lf 738678308946083848) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3539287) (lf 1071953475720052784) (lf 95117487743109)) (node (lf 103915460059301) (lf 123155503644696) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 1144037459110920256) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 765699906978791436) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520417976457) (lf 548892) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959783715651750) (lf 16643981340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1004407180038225934) (lf 1728659) (lf 1728659)) (node (lf 13724918087123332661300) (lf 1071960074937548814) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10805780629) (lf 684626312492679184) (lf 10805780629) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 13422362664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 116009617457190) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 93469226434602) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926082057) (lf 3326259) (lf 103365233737766) (lf 40134926082057)) (node (lf 11745419399) (lf 139647641436176) (lf 11745419399) (lf 11745419399)) (node (lf 55531042086981) (lf 112162266251316) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 738665111048454152) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3211625) (lf 1044942878306795588) (lf 43433863667727)) (node (lf 6936768500368374268044) (lf 109955994943516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 9150512914241415659596) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 846770197829599244) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46730922074131) (lf 918828887084204067) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215908654132681343016) (lf 102265185058846) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729159) (lf 1044951121959649300) (lf 729159) (lf 729159)) (node (lf 16712130803) (lf 738671708118220820) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 711647908646338576) (lf 12550627467) (lf 12550627467)) (node (lf 2039961) (lf 7527055302971760164908) (lf 2039961) (lf 2039961)) (node (lf 6510321741) (lf 122608164405296) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 97867272945714) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 107764757299268) (lf 90119)) (node (lf 1279072873654468620) (lf 9371657637358869921808) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11585104751532957909018) (lf 102266124582956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 950367285460631602) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869320014209030) (lf 3506491) (lf 8560172046994641551398) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 83567178907672) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 9371954894725486215220) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7010510420318724866056) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 3244397) (lf 129754989428816) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 136347495235612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 801717704855011340) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 918841538044854318) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 1008893184392560670) (lf 11879702701) (lf 11879702701)) (node (lf 974871) (lf 116009483894820) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 846773496901402644) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1597579) (lf 3522841) (lf 130852622024784) (lf 1597579)) (node (lf 8191210140627843072142) (lf 9150359758868735950864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029098) (lf 837765192497971246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 1071979319612260414) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885804043) (lf 3375433) (lf 1044938479052324906) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 783709902341521432) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 113262180548666) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 855787292420718600) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585067) (lf 98960341893148) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644899552838074382) (lf 950340894362599432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773255855) (lf 801728704132038670) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087049461892) (lf 548928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 95661806960680) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 129757338665068) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 747687708834709540) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 8560081973902582349860) (lf 11074084997)) (node (lf 1351843) (lf 9150422809263519252496) (lf 1351843) (lf 1351843)) (node (lf 69823350956079) (lf 112161863598126) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 6493893499862860808200) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3244369) (lf 103365904826416) (lf 42334217707533)) (node (lf 59926672416811) (lf 7822320290746845429784) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 1117004865827602496) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016073) (lf 9003056017858387312648) (lf 16712016073) (lf 16712016073))) (node (node (lf 10035244958226898321416) (lf 83567380529176) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403519221903) (lf 927851479636181020) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388905489) (lf 116011094343692) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 8560054940210190172174) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 134702859460787) (lf 113254932676648) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272217) (lf 1044951123033391140) (lf 15101272217) (lf 15101272217)) (node (lf 1148553160883421374) (lf 855775199403425830) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 8560054953404329705510) (lf 13355786375)) (node (lf 810742502000967812) (lf 7600977371862391160848) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551768223) (lf 1008905279020466228) (lf 140200551768223) (lf 140200551768223)) (node (lf 7047258149) (lf 103364831543304) (lf 7047258149) (lf 7047258149))) (node (node (lf 918813498284261508) (lf 3375457) (lf 1098981675117740082) (lf 918813498284261508)) (node (lf 130303739125901) (lf 783713199668314140) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 7822338331533634011208) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 87970326118412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 792713258540826760) (lf 954870333990141982) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450033) (lf 94568603549726) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1098994317085540366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 792721505279934484) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119307817394313) (lf 711647907975233552) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564839) (lf 13690830888) (lf 1564839) (lf 1564839)) (node (lf 2056415) (lf 950356289807319082) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 801737501433020464) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 130854501482606) (lf 77978150488493595035746308)) (node (lf 34636696838159) (lf 918813493921382416) (lf 34636696838159) (lf 34636696838159)) (node (lf 105016045559979) (lf 109962706092076) (lf 105016045559979) (lf 105016045559979)) (node (lf 794719) (lf 1062965522482430002) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3375425) (lf 1098969576328790054) (lf 110511187370119)) (node (lf 57727112241161) (lf 954846689523630104) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 900822184887844922) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986815079) (lf 846770197561163784) (lf 7986815079) (lf 7986815079))) (node (node (lf 113809185431687) (lf 3211631) (lf 1071984267280367720) (lf 113809185431687)) (node (lf 26941189349391) (lf 810743593928343580) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062962225558880396) (lf 136353267253326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584176538181550126) (lf 103363488907276) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980840614172431630340) (lf 13087703092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 7527172388865490616350) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 122606687879206) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 846774596413046804) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3473693) (lf 1099008062188847212) (lf 872488965)) (node (lf 123705863954577) (lf 783705504295010320) (lf 123705863954577) (lf 123705863954577)) (node (lf 9224227823600260169882) (lf 9371783754641110941742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1071972722945146948) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3539273) (lf 8560145027595900534826) (lf 11476770955)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852101) (lf 136351925076026) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 1062952875280138248) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 3359103) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049777679) (lf 954865381221548060) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770998051014) (lf 116011094310920) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040927409) (lf 87970460336142) (lf 16040927409) (lf 16040927409))) (node (node (lf 2080579607) (lf 927851487487967304) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 1144009971319816232) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 950350791846445092) (lf 6510288969) (lf 6510288969)) (node (lf 1144052310303654074) (lf 103365100175396) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 882808892064038948) (lf 13221601413)) (node (lf 1351717) (lf 918813493921579024) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 9371900848231422787630) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 8781289765007005958152) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 1098981674983522352) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 7822338305145354944536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258756) (lf 1008919572671742016) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742763) (lf 639588118269378572) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 1144021517937393688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015105904783) (lf 13690830876) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396644407632502259728) (lf 950349690858405902) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 8781442890692871716878) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275853262856) (lf 16643981379) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16443220149) (lf 524328) (lf 16443220149) (lf 16443220149)) (node (lf 9150593986187708924056) (lf 1098994318561935396) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523620417) (lf 1071947981517602854) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 792724799251415078) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 8265069165716397735952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 7527172400960118521908) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062937482117349384) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401540) (lf 3514795) (lf 882809993186279486) (lf 918828891648401540)) (node (lf 103915728511117) (lf 927828389891653660) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 113263120072776) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 846766899294666764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1204243) (lf 95662008287272) (lf 1204243) (lf 1204243)) (node (lf 26941189333009) (lf 95668115193886) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206549) (lf 950350790772703252) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498612) (lf 882793497827508244) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 2080612379) (lf 900799095143366672) (lf 2080612379) (lf 2080612379)) (node (lf 2023591) (lf 1144030862041055272) (lf 2023591) (lf 2023591)) (node (lf 1728667) (lf 950367284923760682) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 96767761317936) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1062953976402378814) (lf 1335429)) (node (lf 10551960982613777367054) (lf 1116971880478474256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399648923) (lf 116559775957036) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 116011631607876) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 792726998274670634) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1116994970222854202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 846773496096096264) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3482023) (lf 882809985938522174) (lf 96217938911371)) (node (lf 61026184060967) (lf 918829986595848220) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 1098981672567603212) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 954870335869190202) (lf 117110136283283) (lf 117110136283283)) (node (lf 11289920812058490978322) (lf 112160789856286) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023635) (lf 122607358967856) (lf 2023635) (lf 2023635)) (node (lf 136905641238745) (lf 1044938477575929876) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 123156108132504) (lf 95667175669776) (lf 123156108132504) (lf 123156108132504)) (node (lf 12685099180) (lf 1008901980485582894) (lf 12685099180) (lf 12685099180)) (node (lf 827427) (lf 5239505895649074839560) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3440973) (lf 9003056036550084984874) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 900803493190172696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 927851479636181056) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757367775272) (lf 855758701360300040) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 44531361898509) (lf 79169333723152) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015240155307) (lf 109955995140124) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 122604673957896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723297968) (lf 6125057700878335901710) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10671562903) (lf 13691805772) (lf 10671562903) (lf 10671562903)) (node (lf 64324987297813) (lf 1116991671687872552) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 1004399484933111844) (lf 5973286937) (lf 5973286937)) (node (lf 8523735103) (lf 1044925284241702948) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 1071960076413943844) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 9664200720) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 136351119769646) (lf 12819325087) (lf 12819325087)) (node (lf 1925283) (lf 7010429355525432049672) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3539285) (lf 8560172052492199690288) (lf 95117487743115)) (node (lf 97318390292645) (lf 113259898847256) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296258696) (lf 1117009263874179136) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846266603) (lf 9002677717688710758412) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 116561319460892) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458746023) (lf 1144027563506122780) (lf 131404458746023) (lf 131404458746023)) (node (lf 1745107) (lf 950357387439915022) (lf 1745107) (lf 1745107)) (node (lf 13724918087124272316468) (lf 103363623125006) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805780631) (lf 17046986878) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460773) (lf 954873077803057192) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007643) (lf 122608164323366) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 103365502828586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3227955) (lf 8560090982201348735014) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 123154966773776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 9371846808334429126708) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3309923) (lf 1071961177536184382) (lf 25840603766799)) (node (lf 130304812884133) (lf 1144001175226662940) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 9372062992111659581512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 6494001588452941152268) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 1335336) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 837756396404949022) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 116011094409236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027413064843444) (lf 1071944682177413140) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10671579275) (lf 1116971880478375952) (lf 10671579275) (lf 10671579275)) (node (lf 1107989973884518550) (lf 16643981352) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956932425629850) (lf 1071972721200316458) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 1098975076840013872) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1071964474192019524) (lf 1335431)) (node (lf 105014166282383) (lf 6862963493724590800912) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276715) (lf 810743594733699118) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 129757338894444) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609028) (lf 3227973) (lf 9002812842170206535722) (lf 900803498022609028)) (node (lf 32438747488267) (lf 1116976278524985368) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181639) (lf 109963645616186) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 8781442887394336833544) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 3309941) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637770743847) (lf 1116988373152940060) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 9372063005305799114848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 738678309348737038) (lf 17114718383) (lf 17114718383))) (node (node (lf 810731505810817156) (lf 123156241842240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 136350046027806) (lf 12148170899) (lf 12148170899)) (node (lf 1630359) (lf 116011228725310) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933528) (lf 9002893894868871446548) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 9002776810074652622884) (lf 4630683653)) (node (lf 303139) (lf 9150395787665754980368) (lf 303139) (lf 303139)) (node (lf 35738356244527) (lf 7527172397661583638574) (lf 35738356244527) (lf 35738356244527)) (node (lf 942187) (lf 7231754255613330292744) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3440975) (lf 801737496064311344) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1008889885857677336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485861384) (lf 13422362688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 1044909887320621064) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175837705) (lf 10939924496) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524477583) (lf 136347495432220) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 1098994316682887176) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 8560036925811680657422) (lf 1990771) (lf 1990771))) (node (node (lf 1237139) (lf 1117009268907638868) (lf 1237139) (lf 1237139)) (node (lf 12148170917) (lf 1008908577555300392) (lf 12148170917) (lf 12148170917)) (node (lf 16711885013) (lf 950363985986175012) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 765703206855852070) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 1044925280483409956) (lf 2617368583)) (node (lf 99517413499013) (lf 8265042144118633463824) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551866527) (lf 102266661453876) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 747685508200841224) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3359067) (lf 1098975073886928944) (lf 112709673787525)) (node (lf 95119232770189) (lf 136349643374616) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 16643981376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 792721504743063564) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316510998665) (lf 1597468) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 17046683676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 116008006844430) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 8560145012202737745934) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268876937) (lf 7822104113566684741648) (lf 10268876937) (lf 10268876937)) (node (lf 1564851) (lf 1144024264971190312) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1044951123167608870) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 1044928582776586282) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 1044938478783889446) (lf 79790579942186610048679940)) (node (lf 15503581351) (lf 711652306021744664) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 7822347327737772490804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 3228009) (lf 1062957276816310340) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 112155286634524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 113263388508236) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 8560054939110678544396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215841098488869093392) (lf 9371783745845017919518) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 729111) (lf 1062965520469164052) (lf 729111) (lf 729111)) (node (lf 17114800375) (lf 846767999343181844) (lf 17114800375) (lf 17114800375))) (node (node (lf 837756402512576650) (lf 6346391609265000529936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711590041) (lf 7600842279266732589100) (lf 16711590041) (lf 16711590041)) (node (lf 6510321693) (lf 1004407182319927344) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 1062947379332612146) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p36721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c00751bd86360df28ddc1fb085146e63ed800ea3630904184827489fb013412384fca35f11cc24cc5070931457e237866f0ac2120a27ec3cb04dd099628184fd0bed034e12380d30582457c06982651d361a0476082d31c823aac8d4c3cb1d75034e0698eaa904f24a443947eb8fd6209a8d0c5f10a21466e40e891ea33321dc491885ea32b1914482892911e530168d48400923b11cc24c47df80de168a1ebc46f09061d6c131c8a112262472069c3cb07ae3b14069897d1d7a19bc3ef86811d823aec720850f09ea301416e8e9304c61f6275dc247009a0bd413347d98d9e090c05284f50fb11f7e1eb8ec512fa3af4337846f048e09a413682dd05ea0bdc01680511d26098c7208ec11cb2090c05286cf09ea1584152848310b624a444d43d7848e1a143ef8eab07ae0b74134489f80d20a0a3fec92b10d51f9634282470fc91f7e34282470fbe1f961e982688fbf1a141328247232a1f7c181804d07a609b23efce93232a3b04367826304860f5c17a897d1c823af405284f50cd61f6675d82a484c73a4c1328e9b22b20c3c13180691c99098e74982651d36091c184915906220a0c3528ec281a71ff416082631d8a46540694263875e091c131826d00a239640268e41005a1ff4160897d1d7a11bc8cc82650cde0ed47518eab05ba0bdc8d08e931d821f9405284f5054a45f43fb42638ffa46bc3fe82c10d02466c74982651d821a1476287e504c6197c32383af12fa3af42379199048e00ec05284f50dde241448387d90fbe216c44f82a509060c248ac855f0ac20a0c72c801d034d1ff61d782651d36091c13482670d02013476091b10ff946de2558496a36b1fa448551b3925221328ccc2431d260ebc123919923361a041708268a333091475182431d26091c160919904cd466e8cd87fca3630b4c72051af9c820bd47554a23814a13d475d82a692fb091c02a868704d91ff60698ec51d820ebc1328e9b048e459c13482671d7a19ec02680511d7e39042878e5909ea0ed44be83e11d451f9676083af04ca3a6c12386cb0d9a1b3c7618e932336459c1338ebd0026013415d8e410a1e0d4c27a8a2281a73b041d782470d0a09a4136802d009a01540288e411d7a396406986cf235d034e760866b09ea11bc377890712121f7c3f2889f0ffa120c0c480d3014a46be8cd8e92a35b1e6439e51ab8fbe214247cc6450fd223e28d4c1dd1cd5469e23a806b0a5a1a8c25451a58d9e0a8a8d1c6d70db217da8d0ce931d36456418683f11d6d467e1be919d909a24a4434519b85ba3aaa8ccc04d1c82004c1328e9b048e0b4c7558ec122ff10548bf519790d20dfa8cac2f71d5545de05282c5054109968bb8264a327213c8c8c92b10b914561238335231e09ac32386490a29463e00880130506194415d518d866a0ae28c5c75910e624a448c518982e20e4a8c3c0a505521b443678ec3230b1cb476047e18fc221e28c1c47300aa1a1c24a518188e601543438496a2ff1b6c15e481d8fca20728bec92910b545ee4279179925621d228ac28300360aea287c5150bbe143a8bbc2e91d5545d6484917391ca1ff28b8c7fb22df248c44f51698e8e0eb2132c24722ce3af48b4826522bf457c134516d866e0ada132c0511cb20134720802d002611bc12386490cbe19ec340868504ca3afc7608ec509ea1584241889b0fb2213442d916d1d26090c36780a5059a0a9c201843988723aaa8b6c2bb06120cec19c83351d863934744868d00be45ae120827aa2d3091c8af8266a2cf091c02a868704d545964839163924621128b0c66d007a09724c0c6e501760af24bfc4151d5525f64bf8e890d5a0d9c146915f180a1a4c184897d130200b4026805500a239045118ebd1cb219948b08e9306a61cea8b0c0a50fee1f6442682748fef1fdc44d80d30312120a8afc3cb1d552ff63ef88f50c8925fe744897f06ce2ff48ac8315062e393476180b522bb1b8415d4ebb8dde216c4948904944739041b38e4d02ce04d45114e9f8c0e16ec3134e958486017c19082769d23202c096c931106904ae095801b02593a3602e869304ed3a1e7438e8d1d320c9c74f4e8d86220c3475d4e879d1a3a5418d8e909d033a1c7408e8d06263a42743d15d1d0e0c34741515d863e0c2c74c4e4f8cee1db2725c0b50db60afa722ce4b1c8a393c1928e949c8b0cc41938e449c973a4472583291d75456e30b87c10be214ba456c917115945667448e9b06163a4a8abc6170b86189a8aac6170aae16ec2d14e7f851a0a1473f51538c2e1714314513b8c2e44ea8a8c6192271453e05782d901c9130626384c10b454536216914b8f5a1eac32e514983ee00aa26cc69304f1134e26c858f09a5451e23985710d06126236ec6df0dba17da35cc92d119d1ade35c862f0d6d451630185650406450e468892510594506415892d11d144fe26e84f8a27b170c30b91370bbe189289dc4e10a6144e624f8534a26f127c30b8530a26b1ea43e251338c2e1824312513189c2142a897c7a90e960eb2896c6e1057d44ae30a85b9035e085c894c1cf224f20d4498881ea24b07c4203441b883602e415e5123896611fc2a88427913a24ac4624425884e17d421251218d1a1b443854ef1837a07d411440b183f2088a056c0ad016217da73dc23f04b138fe73d8039006638fa73dcef1005e39ea88fc04b01cd) (ReplayFast.packedGroup 6 0x5c472c83d9242d301618480d31cfa08fc4878e890c72074c75186d11d260ce4726805f04f6213c49588750d9a3b0416d863f23f60e52487c335068246fc74944d989b2243c76183411d121a4c3978ebe921f18ec0778eb70612074c75180d31cfa08fc34b868d1d123afc19a833f1d26393420280a70552217c491887707360e540b883af1cb21e6460244d989b23b048d2890f1d8546960778eb70612074c75180d31cfa08fc19d8341068e3a4c7448e4d230e017c42f91ab04f5243e26c8ec101de3adc18481d31d46034c73e823f121e24ac42e91871d260ce419a8e4d1d12017c8d8827aa30f08fc20282cb2349243e0778eb70612243a26cc0ef1d6e0c240e98ea301a639f411f87311d7e13647498405230e3a241a0833f1d86393405382a910ba24ac487c90f23c9461e0778eb703a63a8c3988ebf09323aac17884d91d26101418480d31cfa08fc1448275109a213c494892b1082217412d918705520ec472080a1014e3964726804b2383055407244d981de3adc18480d31cfa08fc19c8335067639347448ec300be0a2426c91b190a21edc49189110e11099613d8007055103be0698e7d04ca46c474980ef05860b2c74d8ec1067a3a2414491d4a36309940698e7d066e0d2474d82851d1103be13280d31cfa08fc8d8892310be03bc74d82851d120d5c1aa9208a3630c240698e7d047e21448d8833d06860d147448e4d1d86017c34b827aa36309940698e7d1d360a141f38e8892170f3c219426583a63a8c0698e7d047e0994744833d06920d5c1aa8e9b1d263b0c72682c30da2481c42f886512462234422890b04ae0ebc1d883b31cb23b14209865f0ce6199c8a3cebd1d7e15c43cc87768827074c75180d31cfa095c1d98ec50762396411f8259005a010424c8ebd1d8247748a342658612034c73e823f23623a4c1328ec10cda1b3c16584111246217c1528003000e09648f98272882308fc422885104b2000413942659d5646c4749830901a639f411f91cb080609941618e9b06860d147268ec3014e1b4434b91c10551099675591cb0826104420191b11d260c240e98ea301a639f411f91c323be0ec41d989291cb23b144208265093209628e5d1cb238648661d78434a38746c474980d31cfa095c90188411c9a24a41ad91c31d85472e1608436a363034c73e824b066e0d4474d8ec30d2e46c44268929120a21048e582cf05a239047558ec1081e48528e5cec303a63a8c0698e7d047e095c1d78eab081e485c760866d0d9a1bbc12c84ed0082472a90bc2e50865095e0698e7d047e095412b802d008200f401c866d0ce23af472c8e411d823b142839146a42b1b6c05782e705791ff63fe8842a42719f437f426581a639f469a8d3704c9484605c85f6a41f0cdc36d82b8a2db02bc8b640ef868a46fc0698e7d047e0c241a182a5014e3932075c0eb002603ba132c6730cda3af4760805304ca451a906c7490b45482e341876ea3871b448e152099d863934903c6d10652029c1525205867e1a7c44f520380be0c8411f920304ee18bc31c825723f24802901c23f109a213c494892b1082217412b86312401456e2c7859122b5480605383210549470e1918697238547fe11e860901cd47d63038576a3d301bc14151e7816a47d20e9c1d31d55478e31c86eea3a318e413d441588de13d424141d387c20f7c8f1839d0806074c8e884151d2647fc8f48ec123ce3904177843aa3cf034c73e823f1d6e3a2418f91a510ba24ac487885f1246211401c82590512479c75f51ffa3c60e748fec2c1087547ee1d7843b1d5547e68be8840a3ef004409248a391ca228a8fac339057547ce8d98840a3e3192c32a86fea3df140428485f6a3db128426b51eb85123a228f4c2f10875478e8f184351d55479e39787311d863b0434b86cd065a47963db870888730b0421c517f8a0a17da8acc69b0cb925fe251802a83a7034c73e8e9b03a60a141f08e888adb11bc2b0848083a70f840e941ff814e47620e9ce9b049a3a240e98309062a456418b83131c9a3b0c75b80b50dc2107c15f41d39d123a6c12680d31cfa08fc69a8d3712fe24a44208eab077a45fc8e88259005a00040018041007a00e475e8e591c8211cc0ba819f034e078c0e981dd0ada4794325874b0e9202b42d1802b094601ac24a84ff0bee105c0ff83df044d47960ba824d01a639f411f83ad080610541398e93109e464415051d1877a034c73e86711d8a1d1c8e8517f849a034c73e82c1059e0b0c1688e411d263b04057917ea3a3034c73e865f0cce474475f44998cfa034c73e802d008200f401c8ebd1cb239042398571093125fe744897f1d35478e1de8eaaa3c31b3437651d7814604d4065497f90b6213412680d31cfa08fc8eb82730c721a5c003805f1d8639348f082a51d261b841a980b512fe0afa8f0c24d01a639f416082cf058639047558e93015e10541a982b6a3bf216c42682a3054218e40038276a3bb13b437751db81a639f416082c3057a3a4a8ecc23f05860a828ebc0d31cfa08fc1f08e89050a09d28eac7311d7d474e2de85a2a3a31e643b751cf8dea19728e6c5710eed472e75e91c981a639f41d883b31cb23b14490c053228d1fa63f48920a38f248c47f51c583fa07ec01551c38486213442d8277000e0a923fcc92b0ff1470642f91ab1d2946fe3688ec28faf)) (q (ReplayFast.packedGroup 6 0x211610287db906a24c44144641836e02c226cc6171d3d12662d9862088a707dc11142598082096220ec60b090a15d220dc5b9039d1046274913686f702bc1a6915c84f7020c42689290fd9099635486a70b45095e3d482538f161f0a0ffc6630f221aca077c24907de168c35491e88017195c3288065050500260e98ea301a639f411f8d351a6e099474d827b00120b0416182d1059e3a4c7608e411d56092c36d9215015e106c20e91ef0016396401e83b102e203bc0ff825b108224a443983990e82484c76241ff9a6e34d41328e9b01a639f400482d11d820b0c7498eab0582092c36d841b059e390490a841d23de197c37f40ef84ca3a6c0698e7d00120b4476082931d7e0b0469b8d3505863a4c755824b0db6106c1678e41242a10748f786750dfd002e02580ec801309ec1328e9b0612074c75180d31cfa08fc0ff813104a6002474480ef1d7e0a4c3338257108224a442d887311e60dec1cc800d001605c48ec8e591d260d341a58ec31c9a1a3409a86451c821b34057804b1d823aac17280e486f7094c1328e9b01a639f40778ebf0526095c4228923120e2104494887310b609ec0e98ea3047e18fc8c48e5904a6002474481ff026209ec1328e9b0612034c73e823f05463a4c1a58e4d026a390402580af01ca039c17384ed1d8219b437740ef81de3aaa171c2af0cb903be129827b03a63a8c0698e7d047e0b8c76286710e8203bc1e68e59007a05c426c40ef84a6099474d80ef1d6e11ac63542e384a60024744869f04f6099474d830903a63a8c0698e7d047e34d469b83cf0f320fb41f784391d7a19cc020825d06f6210400581711252396442d82e323b21ce41a68e9286fb02bc072425388223a240e98ea301a639f41d98ec5076239641d782651d3603bc75b8309047e094c24c82e31d7e0a4c3338259108624ac435837c85c719f424c827b04ca3a6c0778eb70612034c73e869f0f321b2417187770e5612ac75e855f08d63b0c23786730f6e120422988a5111a222a129c1d31d46034c73e83b31d8a19043cc82531cd519060698e7d1d8219b40e98ea307663b141d88e5904f6099474d823f1d7e0a4c3208923108a21dc47f8259005a0014020839b1d7a18ec23986830ae246dc35a464184ca3a6c75f80d31cfa0a4c0778eb7061221b41bec46b06f910460e98ea301a639f41d98ec504f6099474d8309047e0a143208ebf0cce1a4c2088275124621344278907125224ac420887504b20014020849907363af4760863f23ba4722320c0ef1d6e099474d846b03a63a8c0698e7d07663b143cc8285076239641d7830905c63af43398411124621b41be41ff84ca3a6c0778eb708d607fa139c2ab087500261328e9b01a639f414281d31d4609ec184823f04ae2104494884d10e609cc00483928c6b167c26844d984ba0e64209c82710810dee34f81d31d46034c73e823f1a6a34dc1f683ef072610e443c8ebd122619cc423825c84a7074c75180d31cfa0ebc1d8840103ba39620ffc27b04ca3a6c18481d31d46034c73e823f03fe39341298e8906b20d2c7618e930da20a8c42e892b10d60e02129c28506f621b44918253082107fe1328e9b0612034c73e823f03fe3a24142805f06f6467413942e38d0647320ffc27b04ca3a6c0778eb70612034c73e82e310d224a442d888903fe3a4c1a68ec30f6e114a171c2651d360c241c0427b81de3adc0e98ea3080a3a4c13d834b04ca0b8c0b38e9b01a639f472082cf1c9a04d42098ec10cda00e47558403061208fc26c838110da248c422921904b913660778eb704ca11ac74d44398cf2130436444139d6e074c75184051d26092c7558d370db60b9420d83ed045227fc2208a208723210c495886b06fd0b8e0778eb703a63a8c2028e931d56100c171843684f703bc75b81d31d461014749824b1d56100c1328e9b0612034c73e823f1d120a1413d8e4d06a63b0c34b8275109a24a448288410722390490a84391d821b2c33682d108250e460698e7d050a074c751823f059e00e412b8259075e0ec41d9865f0ce6199c72c91471d8909ee1328e9b01a639f4744828503a63a8c0778eb71d5610147498403061208fc078805f06c609cc370884d109e24a449588410fb609ec12b83910872390401c80a304b218d40074439849602bc17182bc84f7092c0698e7d059e476c0578e4084cb03bc75b830903a63a8c0698e7d047e136476283b30ce21d041328403080a3a4c7558339066a0cec7268e891d86017c34b827b109a213c494892b108221d41cb800502e2097472c83cd087109960e98ea309b23b143a080d31cfa19c41d98309047e190474982651d120d0419f890f1d86393405382a910be248c422887711ea0e64002800d04ba1914165868d10a130163ce85a284cb190474981d31d461364762874101a639f41d98309047e0e5443c891310a621846028e4d068e3b0c368869704c93016053805f23a20aa2320c1d31d461364762874101a639f41d98309047e0ce419a833b1c9a3a24761805f0d2e0e548bd827a89b3034c73e864109b219b43338851a3aa3b02129c6330c5e08fc428887704ea094c1ca46418c72190476191a5230919060e98ea3121e3a2431c86410d960c240698e7d047e1b443668e931d82092c19c82db0932393402f827b109e24ac3ed8c0508060af475580a1001e) (q (ReplayFast.packedGroup 6 0x24ac8dc489d92562272421c92b108522e648b88b89023245c4084859922e21623f3c9250fcd22c649688b0916b24b445a488d9262236a441c9311105137e44684de91c7223448a48e1911a240a465c88d1195229644688a491932394464480791ca201a3f9c8e50fe5206e489881a8c8b24a432247d792521f5a46fc9291219200649488008c8b23cc32248dd91ee19122ecc8e30bb1236e46f85d8916323842ec458991ba16223f3c8db0b11137e45884de801f1f9c00747dd8fba003a13cc24104f1084e30a8212a55716cc310c60f0c4115ce2de860b0ae54aa60db822288a71874229515f807e457a903c243240d479e12591e6913f092444f437b84960dea725c24b1c9545a61269168a26b186c89a512f849a44ba896c24b225909be123826e84db091c136449188e6124224bc473092d1d362ad874c82f315740bc4269848e09a2135c24704d5099e1238266856f092c15b462b8c2e18aa313c6170c4d0a0e12482828af7155c2bd45758aae15d22bcc5570af113ae23b84ea892711cc249449588e61252298c6190a6112a623a84a8857f092c15f42b984960ae215ec24b05790aee12582ba8a671864299452f8c3214ba29ac6190a6914de30c85368f93186c3e447c18c361f023e2c61b0f8939f60698e7c875b09341d642278c3a089a110c61d044102c630e80b08447187411142258c3a08923e1c61b0f851f1e30d87c6a46f115c91b51d18f0a474290ac24b2429481612492049303092c4c0451585ae1452953c5c322653bc630e8ef0a4d3151c93452a583861184114c61d04514a8e25085a2a3bf08442ea8520834b00740d244998b66183c0e791df09314a862708510a3b306bc8ec529f8d8e1e7a94ec04301294a6e2328e88a5331a6c36452978c0e487a94ac619093e168a949c885106d4a463bf91849cb3187472c528f898a168a8f4c61723d118b630b85c90c59233e467892d10420722946c6170c59222e24e913f0976222c45a528b91a212e2944c105021600aa943c1b724354a1604981ed0b3e135a941d1bf03914a061168a208c83185c1168640a4ff18540d78212a4fb180c0c191c2a413091c90448ab924a22aa2b2c5550306470c8a18564a4f716dc0e7525ba4b611b293cc0fd225520f61b68611107920ce44c8832a4ef180c0c18ec5839246dc8e14835906a0db476252758e4244e241ec0fd107921de4918876a4e7485c0c09271905a208c0e4526f845606dc30e8389022205ac110808b012207d48a4526d8c2e08bc315526b8c361c743c587c0a4d31abc03d847b097d094e30e846504a5499e45d88a6a273187489c526581be00aa89cc1232271498e2aa8564a4c30314103525f835e0604301875310e9189630b8624a4bb01ec0a7525b9056224241ec83d08d912f624e84bca4b322ec40552358c0a48d242ec18910b9495e0c482048fc7003c47287e2a4ab19d432e5253835e073212bc61b04ad476e24f91da901b20ac40652478c0a491a46ac8ef11a9205644c88149c83207c45dc93111752a8e03b807b154507461258e40839307442bf81c88c53185c1168628a4a31e7c8e88850a49f208c449524d8a8617fc30784dd2492202c4088931122e22ec47685210afa1882925c5550b5606243a986030acd15ce2ab8572a493031429e814a883b155c20e5247818a082a922c7810d761e7a921c5a30f3e1b1c254506b8c361dfc3e14e999d3241ac1439042a483044411e521d8b5a487291fd08109e63be2433c91710cd48f60c18204a47746dc0e65239833a065c01552378c3a070c0fc8228a42f07c490b5235818a080a919c4e10bed48c61f083dca45f0624301875310b948b63018183035e21d2915c5e10bc610a2510c61d144148a61e68400a44f185c3144e898bc6176c74452258122022c0154885925a2212911c55508f6158a314c5c70c511c8e391922091b324c446c8588a4431e143c4865ca43f185c2e18624926724cc460c917118148760c181cca437187422f80b09a6b452c69a52198ab617da69ac455085210ac1d48d34a42f060410252098cf609a28fdc5af0a9618828fac55723e920fe44c883ea3d3182431351df91d6208e4928822a3bb1e043be865c9237248c48d51db8e3a14ba749ce93106947662d9860f03e646c410951d58f4e1e9432e51d18ab61e943a651cd865243322bbc5570c1615da8e5c5570aed15ce2428572907b225c41e8214a393155c2b951c383e208128dfc205236f20ac410484583de06bc4228212a363449c0e651a5835e23d28c2c61b08ce1c7c3e3409f8382128c2d1409d813a004404f515d8d821972428c6c110a1451e41a8ec592621d9e447846c8e4b1c8c392865c8ec31d843b3865c9d87060c42ec55510b93b0633b87749d470e742124e9f8e223a6e38b865c9d2724c44734e898386088a72cc1f7020a088243ac5ad0aaa21d2726c5550b5a06bc0c381cd103e2084498892d106a233c10985d30acd390636d82ba925f24c44974d378d8e1cf269ac2b50cb9288622b81c3016127fe13f83f6921f1b1c39d425788b2095a47fc49f09ad23d630a844103e6084a468c8cf111724b44544889924a234243cc3cf087521d62b381cd10e7233c496882090bb159c42dc8d1124a20b410248518efe186c35d865d0f4e1c443e0483d91de20f2415c92d1055213641a8931111d) (ReplayFast.packedGroup 6 0x12c0d342098c0a032410442018402174c10554038a4617462e88620a8031f143e3878923a94ffe08f811900554ff602793fb8156039a9fcc0af01cd4fde028857aa7eb014402a8574a7e71c6c39d5309a61220da9f8c74727df19f43b753eda392472c029819ea7d717842f1842aa7d31c7c3e387c50b221e242f0857523961a0c8ea53e789d200aa9f2c5350a66167c2f98228883b16f420e53e385761b8436d8738a5130c547e751498096013c2ba41c1a79e0702112c29d2129070694493cf044e08940e09148a7c348843e34107820e043401553df815604a29eec59d26b91c8e3e187230f894f6e35a93d991c2212a9ebc5f10a154f56341865ca7a707e4112410f894e043c29853d19ff23dac1d88faea79f07d40de8222a57b07d495e53cd8df61cf29e5c6670ff94f2635a8083278f1fcc48053c5830217fc91dd23b242d4f0e02180e6a783137429153bf85561092964c1c125914ef60628ed0a7770c1c72582fc897322ac3c884b8a773182431553b783de49fa9dac4eb0bed4b7e07e8f4890ff127496f43b98ace21fc1dc53afa75e4edc9da9094a76f0b0c1678efca76b0b2478053afa0824ebc81d53b385860b4485453b18596432a9d7c2c51ddd069600881a4a75b01449d5c68504dd46c60d791b124fd4ea6029891ca5bf01e496f53a78c02159a9d2c69d0d36168a9d1c5fb0acd4e8623d9262a73f1d4c520539d814e0c3c150539b85ce07429ccc2ab08552356159865c90ff235443f5397a32221aa9cacec91c8604fc7925375a6ea133a9c9c71f0f8d396e0d793932605221e3db8e5a906320c444341a980ee07220d1c1a9002a068a762c07d1d894e4e9078838a723172436384cea71f121c37b850aa71b0ea41ce8774a717223441452cb8b524b2a9c4c04d01c94e1e05a802aa70b048c29b53838dc20d3415d53818e421cea9bfc5df0c494df605782baa6f71c84299537980ca4a729bbce9f0f814dd6024891ca6e71c7c89a537180f605329b7c0bf26db11e4286536b8bf618829b4c71d0a5d4d9e09688e712494d962c7852ea6c711ec87d53618d3247529afc27d00554d768ea87c0a6b707cc9acc44b04294d5e33e93558daa19729a9c39d0f5210a29a8d17108fd4d3e15a842aa69b03e40a4534b81f20842981c1f326054d2623d81891c994d1e2e39132a6831f043e18701087a4d04292534583de084a9a1c4a90b454d06461883f04294cfe414812d11764c369868210a67b04b410a533b8ca61dba99cc68309214cde05580e4a66b1ea43e45333893e14ba998c1ef04094cbe26e888ca65b1df43a6532b809e124a994c5f30a214c9e3418496a64b127428f5323821e00aa990c4970cfe144298fc229263b045c08e802aa637054c29853199d26188298bc77f0f814c561d4874ca6271a1c48e48ed918223b2988d2630d724c3e4748620a61b1614290530b8b864a32984c82b04054c1e2328222a60b11e427c5303889e49fa980c04f09294b7e0d780f90396208c96f52ff815603a297ec5a104454bee23c817b0ae94b7696e84baa5f3018404b52f788be4bca97ac01d033d4bce3d487c2a5e31f0c3e0843d0e02085c29192ef918220ea43ac18710e94bb602480430a1d4bae285804f092d4ba602580e4a5cf1e1c1d0874ca5cb1974971c4e70e2614ba970c1f904514b16011819e91a3194c3b644bf897e23442b141bf837e4b1296fc839117e3b0a96ec585039d14ae36e852b09d54b6e24f8530a5b3139428652d7893a148296ac0490925448e27185f6838b071489152d38b8a1892968c58f0c494b3e0d781ef04214b36473812d04214b2e23d926309ee22e4469528b8c0211ec9459262a59306f401552c7817a00aa962c39f02f11dde270852e8ee31ddc3258770a587171494647fd9cf61ff41c252c189ba148295fc6671cf54af60de8178a577234425d52858c0a060c94252b98fc6237295bc413072d4ad630385bb0c49205e3eb8816a5670154343826e8a3f137428f52b18bfe4aaa957c0530929477e8ef80cea55b21cc931528588f6498c46b87eb243949a62e29132a41f208c90e52018dd21cd28fdc6790921477e3ee87faa3731b1c8c7c49f099d45162df9144a31b01140248574a31307148bbc0670b4545b62f091c8a2c319f433f879f0b3a133a8a2c6070c49448e0df802a8fef11bc3fb4ec38c22477a511c66b14453a36237912290bb180c42e48458c2a211273fc6031d850f5e33783d69c9b15548a249318b964a12496c5a924d124ae30a8e4c92531a348f247d9859a1f62492c60f23f509663398258813f187404f49238cc2478248bc2d922d92456125920e9227090490044158cd61052486c28b1cfd240e122918891ef0a3c74648f3848645da477c24b231d2396124918c913308fc8b042158c2a08521cdc24507350e5e1228396872b09141ca4399848a0e621c9c245072509de120827684eb090413a42a584860a92150c24305410a9e12182a68547090c15142a984860aa223fc46f08fd12062378480890711bc241425d847e0972290c6110a41159e2aa85668ac715542b142118c2a084210bc615042d1ee630987b88a4f184429345258c22149228fc6110a3d148e308852284b708fc12d4255847e0952440c8991101204e4778812906323bc41847dd92461f7240cc92310311fc649187f091b7)))) (q (q (ReplayFast.packedGroup 6 0x4f4a058c45b016153963909150a8ab070c2308226a88b163c31354398c4e163c2c985310be608829d0c601274138061248e00a3c70a348f152618c0a4982295c5df0a554a2e2d4928aa2c319d48b0542f858a5152a12c04528494f9e2c79444a7630b0c9d8535388b24d4a998c5ff2661137e23884de9ceb186c73a4e838dc23a0a9d6c0af28714c460238266a60f070c98351db8c36476a12cc23f04b1245e1258916922b0b6c48a4415807610522fdc5a70bf64c4273fc5bb1cfd0f6e1ed93aca6d30e948e851d38a6a14cc25393e68f131e243c291d51d3e1f1281bc55723a53a762fb852b816e14aa745c9a90fa2274273ac55908ea17343bf85a2937f16ec30391c88b6b16a42da89be921b39d474e890d206e0a447455363a85e42924eac4210bed26d6a1e82fe935f1e2ca7249ab935614ec2a289ae935726d429f89ac9347268c3e887cf13a9268e4d187cb135541c629c9362a08f11dc23a93689d3b39d474e9047050e41c29c8c47308ea4e42a74c5bf0ae9539e2e6855908ea1e0ca72c1bb0b4545069589141242d255e0c3818112ad538e7b483b31ec1538692d927ca95726e44d9847b138513a608484e90a611cd638086ad0e6939fe303857497ff11749794a258b5a39fa50eca1d17fe03dc5124a1d81fa03e450e5459816a1b84a2c4dfda95637f2a6fc011003603a28d7c04f0cfe46baa6ec5471975536e38d87150cb953660088013025d26264c4898b0cb9535e34f867b04d6004414154d599c21c1c66854cb856e0ae400994caa967186430e80f701f62e626a4d4b31a914e6e057939aa9a70934125842ca9a31d3432e519d8dce19726ebc05f233923de12088f69b7b34c46de82871bad104e2098398a6f3057c9bc54cf80ca0252a66d3d90d6550860269420a997192413554c9815e0adaa63c67b298b013413554c382b60d0c09554c18e820e62a5fcd491b7a0b3c6fe54bd98321f3c60e4bf18f9e2fc2a5dc6770d9152e60f9927ea96f19eca5ac04704d552ce6de82d51c3d52c646f88faa95f020c3f98848a95b05c495bc741256d517e162945e981713d460554998ce25262a55cd31052236f2a54c1dd046d4d7e032806106bd292e156935e940f281c2208a4aa94f0ef41fb54a5a40e217c8b18898a94747e412e47d98cd61f62a50c74102e20e5aa4fc6cf054952763a08171256e0972a44c3fb2911526e43b8906a93300e412e54898c36185ca4c94891a461f3c68e54998c36185c6718cdb0f96337aa4bc7cb18ad326e2288c9aa92b30d407c8a2ea9231b343774e278a3a4482701cdbd1bfa0a146eb4e018d3e52426e9c065050537260328db18d3e0a0a6b2cd651b9236c41498de09b930a341428dc89acb36dc70082891ba5357609a83849aab35946ae831b1aa935766ae8dfe9acb359471383191c05524e1a683f6a9230a0c010865ca8f32c143e78b0aa1630d2c8584dd980ba51e26aac30906620cb46aa90b11ba53576184831d062e35748588dd8a91f1a94141548d864a029c152548b80ba09e2a44c61b0c2e1f34a43c7d11a41521625b86b4a8eb0d34a3a54838da20a92a40c68d0d6915c62b893a8a8ff017c1979478a8fb01940154b718c362dc4a3e947f185e111464d547fa8fa2dc42248451184d51f65b8861b0c3a2dfc5b4947b888e2dda5b8c61b0c3a51ec5b8844d08862daa5b8c61b28f618745b8843f171951ee2278441187b112c61e54798d2e09daa3bc0a7272d2f565ec8bd50a762f4aa3ac6190c361b843528728a8e702d4896536b8b4e4daaa38c39d085951be5e58bc70a762f12a36c7f110d951ae13b911b8d6a438e4708856941f14ec50750d38d4a227a85cc03904a942c630c861d016a01a40975099a162434c84c832721c542c685c911b062242c285cc30d063642e2a34c5c90b9a026aa33c0b506960aeaa32c03b08fe45c40665463806639eaa30c06f00d214c28f3c6db05b6479aa2ec68d28b9517e0529396a8bb199c9ed945b807239ea9cbc6d106220dfc9cb82a4a3c7017c8f1545986a60aea8f1c693233b0c541bf919d04ed18be31791e2a8af22943fa5455814a0c2c1525453824648daa28c5a107e61f0aa27c04302a24feaa26c719094a14baa25c60b09c21bdc246850aa893132c33c8049092d4d3629e934ca88f159c8a19234a88b167c26281ec9f430b047c58f951f420bdc17d8f7d1daa00e414992bea88719d433e879e8afb15f42c286211d26084aa20c5c1012206640f6543f9e02410416a90caa87b0ae415f80af060d50ee024867909961252a1cc2df009a03b2818c2e128093a0e19d82ba9cef005c01280e49ceb39dc149828d052e39d273bce77052a0a247414e77a06239da8fbd1f701cd50de370937ca86b414c78882cf219150ce022809aa863077c0d1542fa0a20b247874beb8f2215845f5541ba85e506c77e82cb1ddd506e166941aa85f3c4c82a82c9215150b61669106a857004400e81a0a8530a241469040816708640598124a84f43d485082cd1e1550960ed8094a847011ca10c68104d5507e0988384a83b1a1413454158ea65052a0dc2d5207550660268266a82f4504103530f90564c3aa0ad24b0312504e46b88810775504619d940f8dc20ae2a06c2cb1ee940c61479030a78b16cc9e2540b8046069aa04c5ff03024a0aa03c5ab245d501634082688417) (ReplayFast.packedGroup 6 0x6dc1168226a6771e6433b933b0d911fde1d780551fda11bc0268edf008e398c0288f67005a09141da81711fee3fa4342960b1fa6029413482c105ee3fcc36787f722fa1f5c153805d080a3f041f38feaac170b7413447f78cd613d43fb5609805e198427a9607896a11fab02c41f2259580e0f8885c8dcb1b9415d4ca983062112362c1f30882085235fc6c50d7e4752649cc93089e110466a4c9399261124654560199b21f3c68d537186f24dc2a1cc22f287114ae2f9852aa2c317248b053a38b4e4e8a98ac78726294e862d493a08113054404450378dca40da921d2452485511e30194468fef00ec3fb44bf8b5212fa942c5ad25094d262d49348911714e44454a238486288a746c0351d1957fe27186e6abfb1d1c3ba421181f2084429155fb8f524c5a2e9c0fd0ba557e63e789d6abef32fc3e78cf8a66b337c3e78d229d871bdc39e45d18a8603e42d78925093a239c2e888bb1d85117622e9334abeb1c7c98b55f3860654d417e4f4d85a63bba509ca1300f22f5a767c67d0ee92f6e767813f1e99285e50b807917b519163228756abd303f4af455f18b7e15daaf7c6c709a557b6010802708ea049429855eb835e085aae3c4552b8e34d20a5c0f70295579636195e4aa4f0134a9355e9888a085aaf3c59307ed579635e865cabc7111461655e18df6144428784e3206e25f418255df8e3a5742aeec6fb0a21576e5268543196d57662a5853f14a1575e08a95d09143206c45055d586ee0de45d255d384fe0d72ae8c4e10a65512e2ab861909c25134a2552338c3248caae7c0f126f553b627094ecab9b1864270944d22621bdc3799218ab9713849bd55c981fa29c2ae3c27f06c523f644e88fca6b307cc9ac557389c24cca2e8c83b025a230447385d10a41500e30c944d2431174e3e087c30e0210f4a0182150ba6175431088ed0a45512ea259572890f1384a268619093e4b8c90c86f7090e44c290cc65d22964862986c4dd01f24c32a01c83b025a23044739402a6b303dc9ac55c589c2476aae1c1610e7957062528534ab7f1af426955bd874e05e275fcebf20be0a1c84555bb894a168aadcd1d11d3d27fe22a89fe8acf060c2b347898f121f0a618c545186156de33f891c97a32f2c3e58bd0ab6b0b2c7eb55b380a2069aad8c34f02a20bf2ad7c753125556b62c78530aa3b238c42b448b88aa54720fdc19303f506662e58199091556ae126824907ed4efe1ce93beab5307bc0c091b0ab4f0a2c6ec55a5849a092c21255a3822a1c8429a55a18df6567e1c583068977127429c84baab3b03f4293483f80960682108c8c3107e0842acdd1b724a556660e7807102d94c1626e9304a25306bc8948210ab2f12142865293a5261022acac0610055564e062847b1c995646253913aab1f2d645a5847b169d504e53a8a6308f629aa0fdc1fb28254c86990850cab1b0db41b98c00ab1701140d046458c8a24628bacc4901f228da3b5c0cf22ea1bba2bdc371029912363b5848d0af55626333825c8c670e64319825cab0f030c10353bf88aa4efa9fac06902494efe21893be8ac711ec2b19324a2934524073448b891646348a493f500ad56168ad871d0bbe1784297859d0f814c9629c9324ab07121426954458c1251143bb55618e3e558299ed33d111d482e2ba920b23954cfe07c84dd267e081aac0d1a70b4555fe2d587532aa707bc42e52c18a764b022b1d5530ac555b626e956c8ac716ac3008562aafb53d4015557b8f1a4a8aa93c2df2a4d55e622c9334aaef19fc24855758dca13aa89fc53d227d052e1b8814aaae7452c2fb5571a1f613d4787556f88f201c4ab3556d8a7a1482ab5c5970f8155a61f185a2a6e711749b951f58b7647d2ab3c5c3093e1342ab2c26105fd25fe23a897eaac7151c0a75375893e170c9ba9504aac31e2c23187c8aabf1e2c2319392a2b71c748ad8624aabb1e2c3e0555b916220da043c4dd010d55663f98082aaaf0db45f9555591461202aa9c8c111a5147e26e88bb111a160428f55518e3a14caaa7c6490df20afc180554d809a548299dc6472675552e32686590edd552600880e8aa8f018409249df953a01ec4ef531380aa4c4aaa2c17d2571550e1e8805104d9102e1218245081555061a78e4aaa530144a94553f8c92192c3d7553d82ea0eb2a9dc257195940de05d82be8947128c81b55398db60af2a9bc24704960bf2a9ac68104d954ce03080948cab192432a876caa631a1417594c4aa5f1a0ca96c04f123954ae3c587c68b1b16342fb53c18e0e03ec9e055298d0209baa93c0af01d14c8e0849322aa4b0ac4215552392fa134aa90c68504d9547e33e876c977f01dc5df551d85560d82a8dc721022a14caa8cc619093e40daa8bc44b297154463c3865b2a21292e1b18a4b06c1545633f93a8aa27019404c5511893e4a5427481c4aa1f1a143b7550d81ee0852a85c29d08115426a7895078022004c09255058b8623faa81c4dd01f20844a80d2ef0a41449e1d683f6883711040d794b9224e106aa7fcc6b0ea63362a7ed0f52152101487254fb88ea15642d154f981ae03740155413874653d29d3d413274d53de32486510d9153d60da8178a9e7431486785611f0d43e67c890ef0ac243e2a78c4d709a253be33c891c811301840218098810f155430088b08003021c0008088a9db1c8499954eb88b6)) (q (ReplayFast.packedGroup 6 0x1f1c1988a278f6e312a493c33d2726405c3db89179a2233543e88d0c8fef48147988da71b4a1e643ce902f07da0f9cb2b80ef202e1f841848335068221847f0902d0da2029c20282a8881f133420787738e623f32207c4cd05323f1434d8fa707620e3c3fb89271fa219dc1e78401038e06ec1fb87732cd222647df82d5081e245c76d4773876200f40b88841108e209c40d8397031e1cfc2af8772924f133434d8fa70e5e3f3c366866d1f8a0ec4513884b236a249c3764a278d363e9c397866d1f8a0ec444c892785820b5476d87411f9e1b340b8843708060e6443e91b50fd21bac3ad84ed0abe15847e486792a591fde33683b102e21e3c3cc8fd10e821d5c48c88272cad1a6e33d87790d363f123bcc2e9079609a234dc69f240a1cc428a872f0d36535c14182eb05d20e2c0328ee11e523f5c8078e6702660f9ca959005064a1edc51c469b8cf60c241c3826922ce531c1e59007201a3f5c3ec8ee0899b0a647b38fc10d360f847f3867b0fee1a7c3bc86c90956365c6ca83ed0872249c266928e8fef0ebc3fb826c924f3fb401f8171124e0f4c7fb96570cde1584aaa887a924f398c7f78fed04da09a40268edf02da05042788a3d12171bec28747798f1e1e647fb83e107f63f9c4be83b502e21d047f696570cde15848c5469b9f823d9c7d5803d0d361e647fb8671076e0f841fd8fe702e2595c413884104ba0b0421d8fe88d373d9c7d58fc105321a7c6cb8d9507da0f9c1f084391fd63f9c7f683b10d363fdc33b86c909563fbc3bc8ff30e563fd43e3930b0f6e21641e78fe890b3322c63687d1190d1de633983b1007a13bc23f889b1146209c424890304ba100c160890b1fd11a6e3398171076215843a0965710fa1fa43ad429987de1e542d085911ec63f043988fcd053207b472f80310e5e3f3c366869b1f921de442c8fa70cda10041f283af1f8609740b88fc510820f3c41396571fa121664be83cb1f891e4e1db88988ef30b048b38fa70cda0b541658edb1f7e3f1402780af08020f941d783cf1f863f44076817109da595ca4d86ea8d373f2c72f866b095f12cc277847f1146242437542999f823d8c78d94bb0e5e1a6c3ca8fc10e623f347e786cd07d63f1c18492891f9200fc78d866b00e21de435683871f9652dc27787b71f4e596ca488ba5120a241c14c88df22de2164386847f22be249c2a084af0f26289ab2dc2d505963b6cb2d8fbe9e371e5434d92891f921cc47e686ad026205640af8edb0e5e0e2c78d94b705aa3e9aa5dcf6329761cbc7e754bb8f2a1a6c9448fc90e623f34335803f297545968b2825ca9770e3439882c11f9a3f2c36684ef0dde241c8b7847f22be12aca5d8fd0acd73a2c4e3528989965402799cc5718a61f4461d4a33827a14745194f219e423fd49448f329e433c8418e832f1f813c8679283171e41466e335919aacd30b2c44c54dd807e3f54b248fe494a7537452956678036004c04c56659f5e439e7f482851f89412e7c78f7b20b20ed48254f8fa1ce3e3c1d98f9aa1cf0edc1d890e6acc7006c0098094acc34314827828520f5228601f88a0acbf597c01e80411f25597e7bd803f209d59763a1874907b9596e021914eacb307ac266809c831f05c40c756578e820e5ab2ac671076e00f412d56538d3e1e641f78438aca3029c9038101100e218ab27c01b00260a0c156826aac9b09dc00382a4a7fb4ff4a2784d0ac9717d411453e588ce1c9c09193e4aa0319e4364497f8462489a047c5cb12fe00ac04784d0a55717f42a492aaa61b1c8439c52d980c24f7a0fac1f50441233e46793a08afb22ec09681ef2619066607e8445042a15f4a8041958126172c3058485083a0664268819512fe036496c519b82e215843a0818f23361d6a450c18f1142120ab24c5610e820f5a0c5c1710315591e25084d4ac8b00740118128ac87004c05a95f2ac831814681563f816a0afa987c5b10bfe4c3c998563d845e455ab1dc45f03f24bcc89a85a128b208a2a2bc665096a0004a2b847ea3270a848c98274ac7354d41818266ac6f011cb1ac67b04d958ce9d285c10ee558c605a82b6ac5f15742ab81a6ac5b016c01781330105521633086932909227633288f708fe2274427562b83ca0252b14d24b0312235cb13c833040150fe0308097002604a27a6d43f1e99589603d854701a5588e117930aac43054405580950056551c0fa94f4ac3f1b8c15e5431822248da7a0c6db0dae10aa79fc52f0a66129c0924f3780360a0a78dc66b1e7e3c6c023867b2a4209b41e583d12c3e421278dc66b09ea00ec7a086cd0dde241c484916322de45cc20a80cf01aa157c0518f3704ba0ebc0c494311e353d0633584f51e821ffc8da86f0ac3f19ac27a803b2c3e241c484916f22e6457c06780a31e35587e37786cd210554861e99520ac3b0f2c13350898526516a7a0d0891e8200ec27a90918146033a79fd0911e7e421c36680a3007613d43b5561b80be0c5413b561980ca026aa1fd619287e0b3c789561985aa0b447804f4da0aa3d34a1f56179f7a3d842b08fb2ac2b09949a156138dc60ae240bc1811089063640b818cac23137429e80fb0a46583e92c9248ac1b155c2ad8774a873095c3c582bf0dc61f02499c113287208bc2ef85e30a62167c11045d78cea1b2210bc217042a16142c385d50bae149c49987b8ac17) (q (ReplayFast.packedGroup 6 0x3f2e222950c909b11b442691a49f93061c8d84fc78dbe13aa44bc11129d5204e40988969f8719e43cf4fb9a41e20b27bbc59d09a13dd62e484d69ee31994b034f6f83f21ea422f842a9edb1a5c36883232c99244e8d9917d1d2a18e44894f69a14e41fc1908f589ec73d8c81a828f1d7d3d8e12782951d7d3d0e13b90e30d653cd626e960f0a4138fe01a8e3e9e6321643994f2da75e0bf460448cf830601f44674f2b93021b6c90882bc9e4f007c01281289e37156c1d64f19816e04a2739cb9f0ea62e6a734cedf0266398a4d7c61b135d06e60dc91769ccb29e49cf8a749c8b53fc66f4dad8492092c1af4da986463d0a6d3c71d262d36862fc86248b13155493e88330b11367e12b9613281e1f026cdc46b200923b699285af0bfa23b26cccd9927664ec484a4d99a0824154163903a9b2f16b40f781892361363e397885883ef07dc1104d8d80564714a9244bf8a8e11ec25f4d6b8e264cca6b4c6c72a462432686c60324ad322e296812a990f17343bf81b70c3a08b491385dd0bc2178c2d19317234e0882625c22d0dd5309610f94c2958f07a40eb85a2947b077c51e4a5d85d24c4251ec04502b254ca077c3ed01dd284e33682d528b5277e02281a691db23b43104927845a171c94d8626922f01bc141485990a21e9498b47f786860d6c39d4773830248ea3aec5c50efe1e7a34dc6f70cb9190e0c388ce899b070c263c223248208a221cc77f0f8d104e318863f08260972207c34b0d3e227a1ccc5590ab617ac2f6919c84c719bc13143938726284c03e807714b90e4e4ef8ac6853f19e424b429989de12cc23f40a18532133434d80a1053e0e4c321843907321e6420783b707c2400a1ccc439081e0ebc1cc869f076e10040dd83e11b36400c33b84c70d9110e63b98399240a1a7c1f083ed1b363eb47938439007a19b47fe8ffb09de1d74141801b00ca3994259813b08fe228c8b78849118e2264b3486cb05823f549c190008ebb0cd41a0875c8ee74814625833506820f847d68f270ebb3f5480082cb2949190e14f8fc30c860ef47e246438c861e647e8869b1f4e0edc1ef872f1f8e3f3c3e387b71919190e34d8fa71b1a363c3978fcf1f8a0ef4321840103760f7ca958fc70f6e1bac42c83b71fa219dc3a396330d911bae2e3928c8c870ef420081bb098f172c9f385a287270e4c3b942638ac215b4131875c894715842b682630eb1103e1f08fac87330f846cc43938e620f847ff429f9ed20f847b140a18532133434d80a11ec23d8c14f87311ee90a7e9028f191ad235ac34f83ed0cda0a7c141806500de39442d180330f3a10e47b88f6f096604ec277847f22de231c365872f1eed0a7e1f38f6d0cda1a7c1f68309066a0d047b28f770596461c42f8865123646d414f878f0f323de43a083b30ead0a7e6b48d6b08723dc47b784ef2921028614c84cd0d36103c3fb80a1190e1a7c33b86c926161cbc902915107ce1f1c1cc829f06120e4c78f8fb11f763ed43db851d122d0e4e1d884a31fb23f8c3db8859079e3f5a14fc28300b2019426380310dd6249c513829f1e463f641988fe2853f0ec40b882452cd221044138393072e0a7c32187d6944f3c7c7d883251f51249e51384a31e3e3ec44938fba944f3c8c7ec89271fc5131e72e8e611c8a128e1d88d0c8733321c34f86770e5e0f9c3e392050d92454419a828300ca0e647348e711cd6289c72143998d3e0a0c037801b07ce1f1c1f686770d92454425586eb0732131c2518a3d1a9a289c6d444a387da1a7c33b86c90946594c2ad876c8dd73ed480a8f2f204e0ec419887b7184a0f3c80443998f8e0e64809901f144e3cb21ccc0310cd613bc23f916f118e0e6478f8fbb02761b2e28e854c8733228c424889b104e05c41d8889907260b0420182b681431fdc64392050d3e05c41228c6d073236ac7de8f351b5a0fb421c803d0cda4084237902909de1b2c739805b096611fc44d88a3104e1f5c42480a1014e22647f282c1066a0adc20189028d971a7c03283e705060c2419a8c8a873331b43fb8c87240a1a7c0b887410cd2365c14183e707da004400d80652cae21ec43e8827114646d43f488410732367c01e889905820b5415d86490d9653dc255856d0eb61bac2af84ed123a03b47724d9f9b16361c72e84390062585c7d98483082a13b476c82d901d90e663a08c6d02e20e3c6cf96691e3e3ec419283989b3f364c6c884391b3e3f6a6cbc741190e48140b88309067a0cd41cc8d0d1b22364c34f83ed08723f6c01e8d972c91367ea6e8d9789de3f72686d6690d9e0b2c420917d230e0a940538f2a87333c7c7d88fa90d9e0e62643c78f0f3231b46258309067a0cd46438c8b98da3ef480c8fe52cd247e48c34c8782e21d04b2b866910fa1fa43ab4c4b8f3a1a7c14183e707da0fec0378c4a98db0ec41da8fbc989728f463685a30c36312a636c5ed0f86312e6468c6b088e308a51ecda11b3e168a513c331124f147451347f7924e1fda319c85f22c621dc3194927a40a1a7c0b8865f0cf219dc33a901d205e3ee479883b70e82249c184833d066a0d0480b8fe1205a1b441ccc0a7080a0aa48cc8398924f0edc2b0803f02e20a0c03296571cde21ec41388a3103a2104240818f00fa59523fbd2050d3e05c43988fb91e620ec43fb86c90e5e4c2c8a8902d204a147449383e7202e) (ReplayFast.packedGroup 6 0x3eb47d88a270b4610142d282a910be218c43b91c70fe2201c08080ff0a36083c1b2863b0d1e0e6c46c800502e2207c0e6808086cb537452e42718d260a3c35a90e31d290286367827117663eac76c8fb71f6a10ec1d783cf079a0ef47de8f6101423eb402e83650262055478f80a706421cbc7dd86b18d2e1474080870b095f238c404436582e21b3c1c6872f1f761a5c1b2891110ee595a1b2c3090e161c2428e87b729d5063e13782cd1b260b040c786b106ca12bc5d9c3cb24123aec77444af806a19ac36784af1f69297643c8fbc91bf090c053805b0fad0d96358818f04de0b341638d93058209c652e8d871b163eac76c8e5d1f6e010c0af946b2cb20e3448f8271013a02640328365037109c63638271079a53fa358c18f04de0b341638d9305821ac425584b50962237c52ec3cb1d76099c0238e3891bf3eac76c8e5d11be57c2494c5c12391237e0af8e6a8d63063c13782cd058e364c3588fab23523b7a358c18f176646a4137818f17661ac4184866b059a1b3c16083cb2a4a099c52e8eed00a238e4768856d113646cc46f88f71db60cf41a08ee312523baa358c2cd05821ac48d483cb04ce297413480111c72191c1418edb09470a3c25146b1859a0b048d4838d187e3b6c34983211d9205643588e38987f30fc1f38ee2987f0c7c19383251db63bac8698ec897671ab413782cd1b261ba41608ed917663e9c6388edd187e0f9c5134c3f9b4a1ab423c838d02be3ed426984ef187d36967918309067a0d047d88fbb1b4a13bc7da4da58cd6369423f4f23806a39740af80ea9dbb364c13782cd1db22ecc7d3866b09da3b74184833d06823ec47dd8da508fe00d401f8e5d1ec2077c9bc4da58d9e369444d4edd89da09bc6c982c10dd2063c35682cd1db22ecc7d38c711e3e029c3678e6102be397401a8f71113645f41f38437144e100c1544e6185820e326d2c8df125131c619f90d30e652ece6c9869317663974358c28f0d612ece5d986931b2609bc1668ed90cd60b040af838d0612247c78f80eb09da017c23f889b18df46cc8b54bb5a66e3c7a5d9cd9304de0b3476c82c1005a00d401f8e5d1ec2057c07281df2cc5247e021815f266d1ac635888fb2366522a358c66b0d69128e34984b50cd6446c47b418f8dd2364c7d793f7009a09bc1638fe90cd60b0413394c72a620ebc805901117663dac01f83bf1ff21d040c784ab0f22128a0c7c7910e8200fc2b0866b0d621d6425a891f1cce20740af818f038e0272358c03f0cd615b425188a30c7624043584bb385820134791426f9fae09bc7ed8c6f1b263ea416083cb2a4a3f941e5866b0956099c75d826900a2011c76e867b1eca398427a8fdf0ac215b444d91b3104e31c47f28bb3051e3efc1f094a11fa92ece5d98573176915b601f856c84df364c7d4805505821a1c817826e98df364c7d486e9058231bc7ef9209298e3692637cd931f520b046378fd380a23c8e1e8826698df3c8c7308d931f520b048b38fdb096a1ba47b28fd327ee3b7427a9609113646ccb0e83cb283a3f942b08c6f18e30ed47ea83e11f7e0174349828f04f131be6388c6f0c164cfa817c3cb1fad3f4e026961d1fad3c8e6c98fa91fae0b04023961c9b4b0f2c9fb4d938dd20b046d282d10cda0b2c16a8d931fa63b748178e610086057c1c6830928d63c8c04c809d01120164033806503be07ac2d18fbf281a00f41b2952305121a4c13b884f1086096c1d883e51fa90d9639783649e47010c7e9815f05823c8c072546b80c6076404a4f2389563f4c0af82c1071a364c6d280ab2cc63c8c0ec81df03d609c4a35952284e31cbc26280a10b4609c41b2c3eb06c951ae18486ad2c1e3efc144869300be51aab07c3410e65581e00d80e4abe3010caaad66701c954b605680e4a3fb1e64200502f85821ba4a8682d1059654b4aaa940d10f240bc1db96551082209c8fe83bd1faa5304adac403086d47f637491fd2a1953060b894c0aaab0b0437495552a1954b6a969555879a10eaa96c295050e02847ef51c181564702a92c2c128394fde9fb8ee0a05f3f94165902e9b4b36441658da4a81b50347b255239fbe0b2c815550dab6a40327a1c6931e8553fe0ef8400a9d73ec41a18f1ea9bb198c3c886b0a98716743cf54bb89e2050452d54a58f061e7aa4dcfd705923ebaa23c3d328092b3e27a8561159d4fde80682cd1fad4f9e3e0871f07194ece16080eaa76308bc510539f833647d27e4c44103e63f229c5c33f27e94d362e1937f26652fc65f88bf8a47348e49d0533f80aa4fda979d3070bea094a964c11128a94a1611e8239036e4b82422c60303061104422527180f215040a4525da592168a92bc49d0a821492928c77f24a1493e03080432c41490622d8640a477060c9315239919a22ec992520f8efe4bca8fcc1af2509159e3018566a33b493c0e4518ba4e208028c3c1830b5a511a816c0c50afa202c9a650298ed257c2813c45b25c140860218097203f006c07342038c06060c10150198a824b5a80bc605018a44fa80ac77f25ed404e30986030aaa07c493e87a32715400691c91ca9fff04b49a24ffd84621baa7fdc37524b93fde07b8ff588a208527f9c36d08d93fb62ee85a29fcf496c1034e91912211b20a5cfcb1d22052a7f0c1ef018a14f499f4fd98afa20a27e8c29d1fad3f369ac85492631))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc00c84750042170c8a0496d88e6006423a80211386170c4b6914093871f344e4496d88e611d42e184d1129a01c43e692770836270c4b686072c7948d62ac84750b9646c64d791b0a2d7172c4d748e991d227422dac9a911d226f48b589b112be48d495a8ffd0b6a25344e08845136e44844b545b5a56a16d47fe894d256a2704302925388f6159291ad235256a07c44a09261105e22e44e0847b202d48d688d89b6a39f01e494151b18f9a27628c8c43f2a15242e070890aa2d723a4b35515b8716083a8a0c09509a14486304926c87b739fc1ed89bea23711cc00c8477004e182489992a70b764c8428586fb01c9261e23282530386592a2e9c5d3130d438e4a68079136112be47384aea15f506c107502fa6324d127f0c9c70bfe257a73ac22d1fc123a64d488e9129a39d430b94e69fcb49a44db4e759cea271a7f0c609244d3f7e41591c29ceb39d43e789d908ea15642e689ae9ceb23a44a64c07836e39d2474cc071fc2271c6038fdf12be06ac3e78fe524fa20ac474936b205b26f429f8ff9a72226c27f2c61d13b21dfca7d85bf13813f7e7ef8c07138216fc7d94fe18b8a3eca456c8ad0975303e2398019005216fc3058c0f2391301e0e3896b1fc2301c4af884513813f868d2812d11ce11040d789bd138e16cc25789b712be21142ff82131382205c0bd9029131d12be29d84ae9fbf305c4af4c0788e600640148e7f180e26fa7edc1ef237e494a7dec7831f793f662df878329f53f562e085789f93030c7704fbd8c2e1714a7d4fbbaa1a3eba7d9c7831f6318740e194fa8e1f17b42f385a28e1b1c3431c870e9ee317fc8a04d1f9ee24cd468f4f71a90e338a7b2c6f9239d3d7e19f889e9e9f238c43246b18d9a1ac27a5c663096a15b27a3c21f069e551a79dc1351c713c8ea90879e9e3f2c5458b847b16353bb6055954927bd148624e847b09ba12ec93385209dd722e427c4ee983e216dc23d80c51dcb060c7264ee398a6525c62d48f984821a5c47c4edf9cf20a2c8194edd808e026a76dc1232b9519162b3923b0cde1912764c5f30a153b0e23281c3098e17d4ab0419b833640a2458c53d205902c60db80b08f67180c2db92bb247516060c39252842318140f7861309ba14f4a81934b0422160441b87b311613a660f78fd924693a562248c1a9d03111460d4da988ca54aa6d2c0c523150c666d2830f063242ba6d2cf5f061a3d1a6c9c6032479362e10f812a9b1316743be92e48fbf51443edc7df2c29084e0f793310fb6084a6c3c5e10dcd361639e93570e7532a68db81ca983b02ac88f44b9897222fa60bcfb924f9304e3618ec2981f15d4603c769033d2d9e03c849d01f615040a692590a492c363bf843926c21f0a219c07d24f5083e107955f08652a9611792c291f741a47a48321212918ee0f281d9037218b49a14433841e1ec431d8ba507f60ff412b843318122a94ac68c01180e10fc236888f025a545c5b388fb04a6070c86190050bea0e340ad822894bb07cc551482188f6222a029c0530925083e410863b14ba17145d28b0d181e44cc60983fd154a233c1074c1584624b0a409c81308d920864108c08945306049de482194ba208460e482580ee462a410d6230c7617149538ba518262c34514930b243e1b1c30295d5018a08b43038aa5182e16b40c180770392208441286b91022498c0a784790a7a463c60a4c1d94ba18ec60e8b670892487c3038b0d182e306c1fe8aa498e3182ca254c6f8cee1db461fc6530d9112fe03d8601097d306603b928295474cf42364a1f906a085250ec451144d249e2ff92728c77302431d8c190f16557c6cf8257174a30041b6892707ce11945b38a1f15460e34aae85e122b604ac50e8f3b1b523d3a551cc1904ae249c2328b67143e2e94aaf8c0106da1e2c3de871d182a03f49f3812b15460fe42198f48954708cc7924a1fa56a3ff45528c07161a211460b4927974a3064aaf8c0106da095c3c5952b0f861c742f0892716ce111450f862b182a03f4551815b02ae434c74c897f080218942c983bf07ed2a8e21b84451ea5287e095838d143a3d2a493c78b0f86178490f85f52a561c745d2955f18020db46cf8257038649b4114838d124e50fc869840107ee3a041df8aa31d3210fc50f4c199832307260dc603195130663e68c1a97fb18147f04bb58b5a3f22321c0790c852ece6cd8fe894bb52f46044a2783de46c247dcc1d08ca2d9a40fc707247118ee60c87d11835146e8ad871d0bc24c5a257c5fd0c410e6e1b883658e0e5842137c4ab2aee41c2107d2b5182d003612182a910be21dc5fe800d0735063e79f812a814314c439440818682523a002c18f04de0b341638d93058200147d79167200d001600291a922ce3b92002c0a11f563b647d98fb50102013c6c58d87000a3974a35820f1f4e01949bc809903d6130c138c3ef0b45083e1c6891f1e3e013c367820f11f609c4255955484e3017c34980a7061211cc8b5884f10ae464447182a91c4e3eec1a28fb129ba10147de8fad0d0609343a394da841f3c7c02f8693061231ba002c081009e19843678bb500e203c4053805b02760012040c6610d9e04c40af81551cba3c7c7da80a700b600160028fbb0652147489084af0201001672e8f1f096e09c47d3805b014e36146c48d8b1b0e0d04352828307de0f841f683e700de) (ReplayFast.packedGroup 6 0x124a2c6c0430ab2157405595948a9b162c2c6442788fe109c2a64f4782763d1a358c1370d613d1e2778f469fc754743854fe1845605a27d2c855100e04027cfd0cb1e020b3484a4f09859e0b4c6e54ef58d1a00cc14a84b727b639ea76bc67d2c193a4e2798e2c9a3f1e3c68f89990f96336a739c061165532862d49222984b266466f41a782b6087c119821f02b630940d38238984b087c0ad8c250c3208e47f085c70c4a177c2f08bb70f8214b45634c7b9d264d62639c64319412ede2ce87bf0a5d2ec62ef852e947f12cca5d45298c32165429485f69333347c3e787cd1a39265605a8124897f151c75e43eb976232220d3d2b5043e0d0c1f5846902b626540d38c250c320ff40f483f90c4a0e343b885dd0bbe258c563944d00d614b40928733004a3d920d3cc2502b60d9c10f843d01e21cbc4cc81a7046608e4ac292b5269a0ff41fc84bf08da22544088bb1176e31cc63d8a3f0a8e4dc25d8c7cd191912fe35683f9176231946318e45147612fc63049998eee163c8998238902732fc23d8cd88af7204c2bd41a7875e087c0ad8343184a1cbc3988ef51e12541cb1a8fe306ce10f407882330472069c2e39585269a189423484930bbe100ca268f3f1dae02ac05a86c107be26647228e73154607bc7c2cb5d0f9a2d7a784c7990ee13bd695a82389daf265477a81251e7e007c2738ed69deb009405a80b722961b9c76bc9630cb9266677a8ed7076243a484f90ed13323c2276bced71f0a3e7c4cc8fa49deb40fc82e906113323bd27f1c01d004604927f0c5dd02b6087c7e7c23304723f0e2e386249f7f557423449d588462752358c05f0d613d1e14c84b322de231c36546b1865e028c3584e8b8f0e4562728c175034138fe8ba80f72b9136b624893391f85367e25a848084c700fc1314d6b86525942519c31d1465227601a889c9a9b00d4a2b4c178156590a607c0b51e8d17462db85d0980f16b491d4bff8f16367a14cc66b05312cae0b1962a95630b3c8444999859a2662241c6730905292e1da94c0944701c471f45678b5a159a4ffc4e71ad515b6337856c93b3011cb0c49d186a258124e4c5ff2c81265623b89948a5717ac29549c3808e54824e0c2eb298d26f617c9420817702ecaba46e581761b924dcd047003126de1b8836b181126ce1a5889f0ca2519a4d8c019248526b66d695c6935736b452549a18ab654424cec1592b61147e308851e9337180496549998d9e288a4cbc0e12b412656af6801893271e344ff49918c16565a241c041090525ee2ff902e92f306dca2081c092cf010c99b49659562060c59549638f564c524abcf4d12ab0c1c107495388d646f2040c065010125461ac90d2878f00e42798137019d05de1e3841702ee45a24a7c2cf041d2536168820e929325244a69045051a417a4a6c289050a436a4a4d08b20de0a4c81a49438db6484a4a0c26904ce192400982bc92770d4ca3946418c823f3c1888fbe8c830c5c1858fe2812f3f147f48317201d006604b878f1d1600621eac0fd088a085200cc09707aa257c0f78641138e25340d78019138221fe3018183237e487200cc78f08e60062320c9c7012e171c2ac8475236226a22e8c54110fd16d62e3823287ab16d42e889c712d6190404b878f08e62884117893b003316ec73f89bf07aa006249dc9bd223627244a6894112be27044db89b121c614f424e847b0f6523b62d092f68c8325ac2da92810c82174404b89c3134119064b585b50ba2117c32089c6803311cc00c8029033e552c2bc45d3a50a4f4a0a4c0710291174604b878f1d15025e4e880970c2e539c9c88fe5256a257c4a689b112f2233c4e0449983de085204bc097138d106e304822f22a5025e4e889bd08e6006401480970932187420d853b0ba216d49c890151f660feca7385bf1322067c4a794ab12ae3e722e8c7b112d9106e20d89950ba640544dc449992d6106c4e88097272226ac2e889992bf64e44476893b035e1f3c4dc89b312f617f424c493b835e266c4ce85fd12e2126603e849891db23b41fe894891db57ec3e783fd129d17469c889ab083626f4380893b0ba2259447689628ba34e444a189ad0b5e26ac20d89bd0ba2174e3e7899c8ba326e42e8877f0f52174a4a1d391135626f438088ed1ff124ee4ca89930b5e4c94257c8bb095d17464ca8bff137116d620d8998812f27444ec894113a2276430f8097180e08e42da8c17127516d601089d9004e301c09389bd0b6a3534a7345b581f216d204bc94d13a2276449d80970c3e08d611e8a20812f276430f89bd1fc2303c9c885b30a861884473812d003200a40d0861f046a008404b8943035e4d2c2e881ef12a9250e4b1895112ce01e4728493b93b2106c9c8899312a624ec30f80190052008425583fd1286303c04b823d00f206844cb8e51830639424ecc9d908360ff44a189bd003200a44a98c0f0342265c0c184732722242c4c984370a7e3e52603cc0712d93fd607e8ff49f63182ca7449d993b2305e4b68bff8efe2ffa4ecc96d182e276430f855908ea186c3bf8ac7046d305e01389d9004204bc4de902d12d63cbc07e898a93b340544b6c9a90f9e27624b0c5611f3123a67dd820e8b6b03ec4b0441b91d216d44d492350fa211cc23a895f12da186c3c589c70b86487ca7d8fb109a2181c0d58071129a305c20d89669393)) (q (ReplayFast.packedGroup 6 0x96c6f38df3052e20746a2884705820bdc6fa866110f237bc25a960909ea228c48489010c5e1ad243cc0011b6602f62f585570bba02f2423cdf3103a00046d98deb079634b42ca858b256637bc26a84b510f23b5ca948df9108e35c243ccdef1a8a096c6f385eb0bba37d428982d31815211e69680011b6637ac1e592b31bde12d412d8de7052e155c2b08bd6903b00046d991a91bd51de60ab95328d230144af98fd2853312ac8c0425b800236cc12d80011b661f946fc829900023f4c6d94299800236cc14c8df30cf61de46f542999ae200046d991671bde158414c8d2d006216542c586ad096a135434881c7103a351402689bd04ce37d41d783bf233637a240ec557181a17ac2ee80bf103a1434673481d81922d22348c5950b160a6435684d51a5a37bc25a85eb0aae17741c98d9102c235146f8850d09e2339a14cc0011b660a6498883cb1bd50a660008db304b70ba46f541919bde02f628893128003000414c8d708003364401e881d1be6199c00081e50322058c04e84ab017a3744144869327b6422205ec00102c6079404e881d0b2a162c05e81ff8092133a0c8c00103ca1a446a981911bf200f440e8df304b6093c6f381ff0526010c0ae9089108246cc40d94cf1ba1206e349961a8d2306446fc803d103a37cc000825b049e206c3488d9103ca211c6f382932112212c47081ff0086163497c824909561f9c6e8484780020794127825b1036018440e8df30582162cb31809d208e12ac6a28847068e0cfc6fb8dd105125172423d18f02511a4600081911bf2018401e855700924c9c2558879103a37cc3338de705264224425884711c23744a408690903705640a881ff85fa3b5c1804191800206440ff81571b21154e02495b683ff064412d82c1007a20746f98667076e097442488a303fe154c6f7856d096237c22a9c00104b617bc2f585590aba01244238dd104920194a7c92c683ff06442a980008323096c160803d103a37cc33383b704ba212c47081911bde206c0ff8dd0908f20746f9869305120004024884b11c221048d9825b049e155c6f3961b1aa6211c24b84ab0fcd211e327867f0b1a0c020ffc81d1be61a4c14481fe903700040248065129a02523f3c66705121f9a0c8c25b058200f440e8df30cce0edc12e88491146211c40d80010ac2457c2b684ab09da155c0c88a74903b000412d82c10aae51246f780410ce6347c14c8d711bd634946fc856114ea0edc12e8849114620748af856d09da12ac0c8c09d2cce071c0c880c527863512692c3cf1d810a6614c80009a3f000468f8557289237bc6c8824f04b600046928d711a8a04c402082c102c6055c6f8830105fa354c2788ed7014637e4067917122bd34962ab855d03be562a68fcff90001154e0b18d90853327146f540018bd616542ee858b1a5a154c6f882991aa604ec68f80010cea19e46fa850b1bde134427784b314b500062a98d2d1a4a0a1c6e8869f049200046f387310e5e0e62692cd1f1be234b414c8d530276016c2ca85eb0a624174019908914222854424853f2ab1347e12d80010716379a14cc0011bce438c69685530002379c9028dd1050e00cc84488412366347c42591b51092228c6f8825b058217b42f5855b0ab2155c2ca87310e5e37d46fb852f0dce19b414c94911e4e57946f784ed23f5154e6968df3207e37cc6f88d251a5a00cc14a90891096238433380011bce096c0a0813b1a8a354c1798df5290a154a692cd2d00660a54844884b11c221243f986670002379c6f884b70106016c02e8d530aa737447af868b0d690006696803304b60b0414890891082210c8d9886b1be205140008df70d1e0dfc6e8831b07ce37b2000cd2d1be2051401982912112210c435884b11c2212446487f304b60b046928553205e37cc25b80010d6e1f441c2502f9a5a37c40a280330522422442487f30aae1a64817905f0492005c6e8805d010612ac259829f1bdd40be6968df100660a4484488490fe6228c1b3905d04b6093c2ab85950b1637d418082991bde19e4027902f092e53c40e380e1047a36423f3c6930d691a464a88df68d1f0c5cad34001828a0a440198667096e40d435a86b70a9e020c00085510d1a1a4434785b909ba06c43f388bf0a4d422612d82c11cf609543388667075e37e47608df29a3f0c241a3833f1bee37646e84c118d32417a4efc56109ea304205ec5590aba0924032802b0bde17ac9bc809502b202f24e2c5570aba0f344ef48799656364212dc87904b64174844874f0b16165c612879f248a1cc4360872f07322694afc89c4984b347c61250e382b6364284fc4031495422612d88790bda165c3e187c10e9e162c3978df30f3e0f9c3c88bf70512374244ec4b51139418639687c0a0bb17742c586249daf0f3c76b48799bf221e46f54ec18ab6155c760494d83ca364212dcde71bd6096c6fc83cf1dae25346fa425b9bce083c16782d11a8a37d412d8293050a0a446f98dd11a5a092434f8dd30b1a417c816c3e706c1096e12d83af076e40b46b8425ba0ba19c46f5825b1082209c21d83bd079a37a46b895b51495417e2ad85590cea4d5282ec557008200e46f791af1a89411e02185950b16133c04d503f896e37c281ac05b0272020a817c557009e0a7c2558df1028a0002816c04b2c5d3fe60ae8d909fcb17ac2ab85dd2642) (q (ReplayFast.packedGroup 6 0x1a7ca248d4b1af6028c09a867304ba21248b980cf07920c4e36d9254853306440008299062635b41e38285052235bc69386a50c7b0d346e943c78322000414c825b062635b416783c71a96092c1b380bf075e156c2ac8255108621ac3c98d6f0d4a218443c84311eca0c1a1e3c31303220004a2c893b086235da189c29904b60644000824b06ce02fc1d783c728b224ec160840308620c1c60889511baa36ec1ca82551082210c413886b062611ac70a841f883e240c702431384960d9ca2c80bf127610c41838c111baa0e546ce9459127610c41a9863d1c2a0c4c5d3463da8b20b04a0f87e0872b0a141ca4639851a206a1e3c29904b6064400085570c720b041e382410de2353c6dd83bd1b72028c09a805f05ca05c46e5863d05160a346948dc72892370c23784f523bd18f618a81350146465c02f824123661f5c31e961a8de30b041d7828504aa212c42191b510d61e4c6ac82e51ac219b437884f31abd1e4e09a831506fd0f1e31c82c1053206440008367017e211c1728431079e21e46d78de51aa2378c0518793109245cc1e38ddc90f31a941a68f372259211e1258dd5060e1a9442392308c730a640c880010c7221844a78dae90c31a941a688539e6e4e0a31cc29904b60644000824b017e17ac2ab85dd0c720a14145828d1b76371c69483cf182251246e78f0910a6372a31cc6e1049618e4430894f1b75218605f85eb0ab615642ab85dd079e253c6e78dc70d32304432e8f091b9619e4429c51313be370a31cc3af0d2618e41de83cf10a6353c6ab8d67059e52b412a4853861a1a4cb0d884f10862ac46dc88531b9d18e66dd8d59059e09548f9961a8533064400086e1049618e41df83d3079621841a883e71c0a388c6bb8e1b1baa09140b88037051a1a4c14c8d5901460c5402f961b109e25bc46d4299806e092c37086391c3615642ab855d016a516449d825f080600ac525805900c221ec3ff88a30fe604fc7a580830532385a43bd17310f521861e583d3077e0644000824b0dc218e41d785ef0bda10a449d88611c0a388c6bb8e1b1ab2214c6ea48618dc2092c2ad85590d4a0d3432e8261281d214e0b8828d103645ecb2b46398ab6156434c867b0cb90f266bf84f51af50f161678dba8787562412e86711c61096e01c80371ad906460c883bd04b50c3633386631b9d0a862788e9284b7064416280bf041e0a6c1b383bf05f906460c8825b1aea38141628037014a09d442491730aae16542c582a11c12050c06784ed09e6383cadb9577002e012460884d685430b141e58db9006e0ebc703867304ba212445182a1079e384a150d15f09e238220c8c2a104b60b1405283af006e0c341df83c3077a38846dd8e23032219c4a51435b87920f14711430d858a02947088e050322217c8b18275875e0f2c1e78db904ea384a150c25b058a02941d78d751b0206441df83c310be35b46c19163293109d6338825c84b70b1405283af05421014186803904b635dc6bc83cf1b0619c412e884122fa06446c083e71ade0a1418592031a960d6c5d6425b861a21841d78853049e0a6c1b380bf04ea0bf412d4275858a0ebc85c884122fa46cc1e788771bca0c2ca17863904e921de16283af295a42e2429c17100720b1414982851bbe375469288531bc921860b8830d00720a8420282c5075e0f9c70a83cf1c52214e33892b704b9211e2ad855926ad1f8610f85dd0b16189411c430d861a1f841508405108d1f8618682a1080a0f9c6df46338da20644346886511c61c22209c5ed2ad50c361868daf1b7635b41e781711b9e0c2c16280a5075e595c3f0885310c2527c0c8942f1b96373431c872b04ea0e561468dc6861b0b1405283af07960f4c6bb8dd51c4605c418596570fc2214c430949f032250bc70e8e210c721cac13a828d1c350a9e130820e85430b14052830d054e0e541e583d31aee3754711830b1496466415043959b5e36ec6b6830b079e0a846e7885f10ee292a153c2c5014a0ebc1278039054e05c41ca430d861a0b1405283af072a00dc0b882a7082636ec42f83cf10ee292c6e7441385424e741848d4f21a606446e642a7882618cc1534395858a02941d78d771ada0f3c01c8d830ce209741ca8840861b0c3440ec3cb1aed0c3616280a5103a1f8443082a1061a211e1e583e71c2920761d789028fff0f2c697463f84be083a17bc2f7041d0e568be8827054e18fc1ca42f5817e177423c85eb0a26155c69d89df1a4d096e162820e83230c44a414001800236cc6f5819104b60f2cb1b425b800236cc0c880471bd6096c6f385eb0aae17746f982f51bde20746a289c31bf227141e58d712a6a15846fa851309ea2f8c63c828d10f113f6023962a85eb00046d98deb0d0e1ffc17a84fc8fff155c0008db3262637ac2f585dd0a220bdc1e592b2832337ac12d8de7000236cc2f585570bba34b43ff81c7114a37cc4238297103a0bdc6a28df5027e064427a8d4c914b00046d98deb079634b412d8de70bd6155c2ee867b1a4a37e475d920912fa550c6a282f71bde144c6b88df509ea15845f18c79051621e61da8dd107c237a23ffc0011b6637ac1e58d2d04b6379c2f585570bba21e433d8d252c6a37e475d920912fa550c0168d4505820bdc6f785131ae204fc6fa84f50ac22b3c8af8c79114a06043ff80d490f300046d98deb1a5a) (ReplayFast.packedGroup 6 0xff454882372a2e3ca4807812d063a1d9a1e5c7a9166610fc2fa85f1079655445aa45598f522cccaaf8b21087e119421a87a70bea070c114963f21420a741079307082a2d744ad895f0f4a54ac2ac88511d3e0ff437c823d2b86056c1814559845a4ad454881a316b2107e0c38f90882b1ea4599955f164210fc21a85f50bc21f445ad921f2b0a2d2c5aa8415083e1194983822d24da2a444fc943f00f23a9a20fcaf5025625fc54892b52b5e2d6220ac7a9166610fc2fa87a1079611943de8af503e603f47ae83e71e7a4d6c191929287973d4c07e8af50793070c11443c79d2e0a3c86443c58f4a4104a1483b72192433c99d86bf0cee1dba1c2c3472a550c6e14a9032861b070c088822885bb41e48618285051a0a2c82690f32c6e3a9a156c78b27250a662ae8f1a84eb138497592a084b7116c98f41918cda4594377410384ea0ab41b380bf061a25541868299075e040c13a825b055a0b7412a884310d62104413819100020e142358d771c4238541e2831b1ab10f161a78e4b0806107a1c2c3af020609d412d82ad05ba0954421886b053206440008d5d1c4235644a983851c2a04c409f8d2f181e36721e1c1e501390c36156819100020e54186435b8d76309218dc135063a0dfa16ec2dd061b0a641b3873885bb09d41e382ad84ea096c08182990322000416082cf1e120f146b68dcd055a0c3416e8dc2861b0c4c34f8daf0aae5124694813f0d1e0174427885522f21fcc04184ab053e0ef400983cf1b7254e484f8dce85bb0c4c05f8479078617ac2ca85dd0b161af4312852f1b8a14345f28be10a7e2f4a156c191000209d47848299059e35b41608103017e17ac2ee82ad1b8614346e385570b2e162c4a18dcf0f3e2faa156c6db1b9a092c2f5855b0ab216542cb867f0cba1aac4d985371a9e0c7413f89b31a9e0c345d44275879609d40818299032200042f785ed0aae16542cb858b05ba0b0415691671aee386c34087931c2e09ac3558013008e23bca9c8d2f2c8e0d2425a842917ae15841ad42dd832200040818ba505c209d41e442ad85a6387213ac3cb017e177415685eb017a144c081855704ea38746bb8e1709ea2bfc5f181831b3a079454d4275817e0ab405e8103053238746978d771c42385c169813f005e19ac27a8275120e24248b787f122e6105406780d5000e060c03f42ad8cf6064400080bf0bd6177436d82e122ce0ab2081c19100020b7418d82a106360b740818285078f06440008dbb072b0b94107431b85ba040c14582850532155c18d8d6d072a37346948dcb2892370c33584f504ea241c8b7915f1b9e0f3c6dd431b8206090414c80bf079635dc70e8e21077e0f4c3668697017a38147118e170e8219a42b0846f11ba228c20a42dd85a60b7478483cb1c390b76160810305160a140c880010aae09741ca8d29289219d436d80bf0bd61774156c50d0dfd0976a1187fe8207040c12e83cb1ba90a86170820e84bb040c2ab8daf059e0a4c1488ddf1a5651246ed825d09e2377212ec3af1b5e35bc01b867304ba2124451855708fe457c2558de50f3231ba13ac6cd09ea1bba081c299032200041d78557078e00dc15682dd0206103c34f83131e1209d4148831b2892166444c82a11092358c7179173014604d427a80ce8b330ebc71683bd079e19cc707949d1c690a862ab9449075e19b444c86cd109646d437784f5054238aa18dc3af1a7a34ec33688990d9a212c8da86ec84eb1a7c1898f09081e00dc1d78dcd1a9e0c6c424887b077a0f3c13a94a11b9d0c4e125855b0ab20c4a18dc135014600dc125855b0ab245cc451831b1b860f0c8af80cf1b9e3c2433e86db0cb90f0e2788dc48637201c18e81350146155ca248d2900b60404186c51d1b89040e16e82ad078e0a640c88001075e0bd408182c1059e3c241ba89b31b9a371c6a783bd079e36e46e7830d02e21d04b2b887b10fa228c46487e90786370c33f831a878715b42b086af0eb10c6e2ab8049092e56dc25584ed0d963712081c2ad05ea0b741e3803705320644000824b075e156c2ac831b1ba60c241a583490786197432f85991b9a353c6df80a3026a0ef41e78db91b9e05c4b2b887b10fa209c40388e310d20e046e2851d020611243864599875e0a4c12e8841077a0f3c4138e0b294238c21e1c2ad05ea0c6c6e982dd0322000415a82af086d0c6e15682dd078e00dc14c819100020ebc18d8293077a0f3c70583c3295a38c218dc6511b9a09fc1f38dbf0636166405a89b308620afa2cccdbf0b2e17b43e48dcd0bde17ac2ca85990a6e353c1148dc5180214742188c9316d91bc66dd82931c350bd617a8293052234e217acd29052e371a16ec2ad24620fec2ad85571b760a4c7278e1a855b0f1c0c88001049602fc2f585570bba1bc43c982dd1ba61f84156964f22ce1a1428983cb1c3a388c70b82d313bd0b760c880010de21e4c1e987d71a5e34ec69f82dd05a6459c17a8d328faf0f4c0c880010de21e4c1e38297079600dc05f8e1d1c46386c1df840f017a38146ac8e17048a05c4051805b08de15843eb889b08291f862ac855d008e51f23c9c24b0ab6156436d86810cb91bc634f86f1052e0f2c70d46f18ffe06440008647008e09ac170869f07930a641b38736878f0ebc0c88001103a092c2ad85590aae096c6b682cf05260a446be8d27081e)))) (q (q (ReplayFast.packedGroup 6 0x88e0ee841519b2062411147d79c8207220e6c76f039a06040e380290f52178466d92d3256a068c111c771086a39147cd41cd80521dbc0e687bd0bea088c0d581af04522e2a0e6c1cd0356088e9e287a9193107363d4871d039a3dc464c41cd803207343d285f10bc2088c49f8a711d3e14fc29d8a63271e29aa111c7a9193217fc90b8829025a1c7c00c87bb0f7a1e942fa95ab1d3e30ec66995170a7e14ec5c58cbf1992088c0ad8c12839b03c438e87010f4a17c42f08019039a152c2a1854919de26ec67f938f1d3d07362d981810f524ac47b888e711d6329c45d88230a4a16140e6476f805231aa2ccc01501310f262ff892480531ea421a802916521664520876f190a0f243eb87bd0f52317c5ba844103e226344c787a50f421f44644885107fa557c5578c2324fe20dc442873b2a16456a3ebc0290f52317c21a859914821dbc64283c916ea110480287d7046d0f263e88c8908ca1ea462f9291184610fc4c787a5131a21443d385f5200a10e474f83c902b6054cb1f873d0d021afa3b7c0290b3229042f0926d0052166452087a918be2dd42208b7516523ff455792b51836320a2ccc76f08c600a409887a918be10d42f0859916ea11047e790048f273f0c11945998ede00a49488c890b321f4464245998bc2487c01487a916521dbc94885e10c522abc62f87a518ea01e493b8c830b2e16623b7c02902621ea462f8435184610fc3b78c850f26401411e87d78fa20ff4644479380522ca461183710f52317c21f81f108ca2dd407b8aa28edf00a461183710f52317c21f8131165210d42f09585243e320463a80fb0a82127479a8c7d22664ee42e390f108ca08ca3b3c36724011d6674d93e086370c6c83f46cba44a07b2348c43d2a5516662dd920a8aeb1a8c25444158b82482a1e5c1b7045a088a1c2c5e1243d00a6aaf802885bb1ab414782890f3e399c4e18fae855b4ad45cd4097888a10fc5be402987961ea404b8367070a0b740148c2d156a11148a393b680530b743c583cb070a07bc04b836700521ea421a87a10bda186c2208aa308da223c0968883234a23d48928409155606ac1c782ad0f7a0f9c1e242dd87fa0f2c1c281ef012e0d9c3d485e105ba30b465784450fa22a8c65680f712fe292216ec1bb0f160f2c1c281ef012e0d9c01487a9086a1e943d085ed0bc2186c2208aa308da223c4488883105644942048d0d071e0ab43de83e7078a315c62687d105ba17043138c52878b0c841949082855b0fdc1569004870b025c1b3802907961ea42f08b7d16de10fc1c283c507fa2e7c3e8922717390f163d48b7d0bc2100454b915303022e7423685ff1fbe22421c2c3cb00521ea45be81f106ce1e942f0846d112220ac6868b9b05ba4ad411b42dd83d207742ba409780520f2c3d484350f4a17b430d8385012e10540f481e503ba0b744b4896b16de2d941b68f8720d21b2c85d83c5076a0ff4a8790ce85bb1a440f887a50bc2110416e83fd17ee55fc9058bec85bb1e942f082dd0f7a0ff42cc8c572afe482c626459986da2a8c2cc90688d231ea46168bc116fa11141b681ef05ba2a8c83487bd0b330cbc8664415812e00a42f08599046d025e30d85ed0f5210d41e58029070a178404b840122a63fa47e2841517822d945508bf3088206048ec441586da0a2c6298c2d124e2aaa04bc4150f4a1ea42f08fe91f8a1a440ef8e6705162f045b28bad0882025c3de90048d233dac0c486910aeb15d48e5868307fa1dba348cbed06da313220ac1eb0b82078c7f48e671ed63f140c4828b17d90e1615683e717650ab607781e90d2208da014c7a9086a1e943d385f5082a1e2c0e18465045200a430f82ad2c7e0e1411e815302b61afcb1c8015075a0fdc4a8952a8d7f0bf42acd3af041d0e1623285f5038608a4156841504561e2c2f6861b03d22b1c07783f7225e5914296952a86b30de45d6430d85fe3664107402988ca17d40e18229082a00a42ac830d08ca070c1ac430d8bea1ea421a8415005215649f2801908ca070c114830d0f1656ac1f086bf098e29dc0f28bf306f20e14365d12f002a1ea43d2953d1f0e3a5c834828f078a58d486446bf882a17841168599a5a610022acc4650bea070c1148c53045a08bc2ac912f2b0a59122acc78b0bda186c2cc4029805211942fa81c304521e2c20a83cb0f5210d43d287a70bda186c184843f2c7e32b41168ab5030215642ccc69107ed165e95a81a28ab354f47c0831f07c23dfa014c4650bea070c114878b2b5610541e587a9086a1e943d385e1055a15642cb8599225e54f40148f910302062456e8ad9045e16ec8aa85752396591425293d48b331ea41e58415055a15642cb87a708ca17d40e182292c7e1e2c2f6861b07ee1664348c0ef0b8a10022ccc43521422b74656823d03020a740a9815b1f22083c34882fc8b2f11940e1878b0bda186c116822b14ee0dc42cb83f703d203ba2cbc7a9195a1e841c79125110a3a42156c46505590d663c583f706b254aa2acc46503861e2c20a83cb0f5210d43d285ed0c36314c1168aab03023e44a9e81a307ee16ec07744158bea4c1a1e5c7a9086a1784aaf8b21082a2d742ac92d30f522ccc21f83cb0f7a40141fe823687971e843d48b33087e2bd40f983cb01e2085441b888508120ff411b900f06222a8a1e5caf50f522ccc21f83cb0f7a) (q (ReplayFast.packedGroup 6 0x473484a45a18f8e1f142d0964a88bf117c0fc842e9103010cb3380e6803f0ff400f485d85fe17ec181451b803a06d49a143bb85fe5534181401f90ba17141fd88dd087a0eec28d86250bba0fa41ef801f0e9e15fc557451b8776328454b43bb87f6237421e855f034617140c18c1b04ae32841f483e707be18942ee84351efe007c3a787990ace28947cb88d703e222045b98b6105120eea00fc51b003217143bf861b1362007c928485d8abe0fec0d188dd087a217410682371836095c55781891aa121761fd88dd0abe068c12b8465046e21746a84a9583e221aa42ec18903062a522bfc1ef0afd1c9ea1e830c8aff34342bf885c85e30bc410747258e4e00643924dbfa3aa4c5a6d9c02904a536762f182209b23329c64f92391945360e3068e9c9acf12dc60c487f835e07bc43f4d0989ba03f49a0858525e133c692d91c29957496c90b408787aa021c41b48f5a28e23d2626c46716f318a42f183ca912b34646c18cd9112a36746c88257189a2de46b395851736342407e8aa306da2fb25bcc43f088a2de244acd19112a33646ce8d831b221ea422f95850f8623b489a8591045e1c048998a751a0231341b896111a11225668c8ad919b236cc6c18d911b7229d465583712b0a07c421f846d11222254415881124c234049538d0919e203ec0a6c0790a8205326dcc22f253649b26d9cc4d1b3b557c6ce8d189b5f20349304d9d99b236463e68d1a9b07347c68a4d8181f6495a6bfc1b7204d225e11788968dcf0a1482844e789ce1b9a6bed3f905fd35e625087289aeb1be4361873c9ae3004480f4d6f927e14ba6b6c5470011147e29e851e9acf07bc0f88b789ac756145fe8d08927f17c42f984288f131cf4285893f0a211d663ac87889a7f08040a7c80d029d33fe69f8cfe9ac317842f8850c9abf1bec48594490e79354e0f8958699ff354c67f4d5d88ca1d641294d539a3e58041fd8d529aaf2ffc7e84d5395b2100c30f81a30052320c1298181046e354621a8f6a9a9f25fc1804d4d845628826a5c029262d35169b38ff68d371bcc34d4d3f87fa347a69ec6e10d461ca269dc90b12fa265a29bc53700311bf632e86fd2ac933fe67f8caa9a731bec9764cff99fe095c68d4d33835e11149a24d2d81b24992695d63b1edd349606182009a3f34643e88cd899ff1ec4b004ce781860dd478048ed91da486a650c46518cf0fec46e43f5a21a414c16a8f1087e70fcc1fa87da83db171c11681b703d925d630492328a5301ac2ca85f70a523c624b9c93912e6152c4ba4ba5a75e0bf45d24c558e3257022fdc04d2c6912665938aad18c6319c6308c65030617ea0e6c499039a2a1a628cbcf17f61f3c5f94bf58f9e32325f8cbf517e12f465e887d10f9e31625e8cc550f9a31424e9c7cf0fa2274a5e6cbd117992fd63e887cd17e9082e4bd820a944f289c1428c93850e3a5a63ec5e3085931ee82c90cf059e3c5a606cc0d20a130fe3258c3e98f312d460c4c5f8022006c0764c1980ba1a4c9e44c13a1560c747a249df88ee277a608c9bb06b9201e403886e981b429416190c698173ebc7eb82c31fd1300623a84770a5e0062163c2c7041d2fae1d191ba97c71c6c35e873a92d302bc4b44be1815e0af25ebcbb30a5d2f4e2c794c29767516439086e50a612db62a984ce959f18046504a9b93761ce2525c7390d321cf2513d063058641a24efc4750a6200624ddc7210032536a4c7c1ef035e3ee410140878c22021a4c6d0cf1e2e0b14856497f82ce24ec39c42c79f3e0b1c4bf82c51e2525fe85482c785a60b1c77e497b80460054076496f862a418a4b5c6530f1a449a1f8c3f507e21d347004969808603b24a9c2b72c6202e4110494fa74a1b224a6c023002a03924a1c0132815076e0ed8045033d17ee23d85450bf524fe027829e924b0d9c0a2813917b52426815901d09624092468c64711a1240e155820e920306bc2d9897a8f931e943a187c891d709946e948dd8efe00a43e148c9874a1d32452c60b0b7e4722451c5e10f8122663d4878890fb030c7fd42b9a55606bc96641fd85761b9415c81fd0bed21ee2e4877f253d21e64df92af23e921ae0c48d0d109f450c9d048478b6e22ac41192dc903b02d4094481b9fde39ac09f8ee68fff01247f244d78e5e135a3f4c2ed22cd1f8633382951cf51eee12589d129a11e9e2df85a28edf1e943d3872527c11d663d287a70eb11a4699b801127bd15fe414857f1ffd183e00892f48b07060460c43c998f60f2228cc6fb01c2144218dc31b1d090b767e282dd201512660c481811579105600992c4842716fc10987650f3d07360c38b3c805300a40e68b40844703ec59041cd8fc21a441fe81cd00521dbc3488cdb0bc2489c3d487a50445073601481cd1715084e33c8677239107360f785ff0c1e1a440e6876f00521e942f887a10bc21eec21e83fd19be16c49178cd9082a05ec998930f042620a42c1812d111a126428c80f10a66334a3ddc1cd2a551a460e6876f00521eec3f087e90bfe2e2c34888168fd31f843b787bb039a00a466d8b8b0bc21fa49698cde8fd306042dc8691144d1f860e68da88f7700a456141cd8ede00a40e68ac30fc2336c1fe87a90f4a1ef464c81bb03e21eec2f685e10c36337c2d8922f19b2170420a953d07ee1c7c07747e1839a1dbc01487a50f521784561922707fa) (ReplayFast.packedGroup 6 0x2b2c56880c5269102a63bd8756801f06242c2830904a2180c2d6882703e21e8c221927d0ee6404c2b2960324ee33c44148587036206b423887550ea200d4441892f081610243dc86d301524ae43f1800f0e0a218c26f82a510d60ddc5304827948e31cc64e477b8abe0ebc0d1818918ee16141288caf086a110c2308f908eaf31dc2c284068d2b11e45ee440784a232bc56f89cb139e101a322c2510b1215fc1108251173d162643f8ade84430444936822f0bc64a342c98220880f404c22187a303e249f4414888308121b4c51284070e8220b4444892f0c0616b42b2866f0c261d5c32289190ef6209c3dc96570d2a06b42c445cf84a2007c6588ae1108a2e822c2c57f0b0a171c8998ffd24822dec1288b9f14f234140f7886b17fa33d46918d0e8b0b2dec1d7855f034606242bf825115be173c44b8a7918063414062820128a648dc414882d1a1e03c445d88232ada161490e4c03912e29e422d8adf1db644cc9538d0f0b2633d42a092e100f200247ca92f91a7210ea5bdcb7b04a20fe46444b7b8afe09446448adf030621fc9df8c0316f62fdc4128a789a471c849a64c7784a2007c69145218b5214e42904c758c125772615c447088630aa601d3b1173d2f9e308932e97bb136c2854b7b841e030c53c48cf888611245bd487383de07c45bd457f803e2664128c3fd04a109ce3c0877d1ec90946139801f04a22b8c54b81ef089237b42e2926915a61e0c1fd8aaf0afe21ac3a7929f15990946139801f17ce3a542d6818304e6157c5ee926907f6068c5ba8b9716ca233c5c9862d0d8e21cc119874f0ace4e9c46b82510fd6083c0e4838b052a0a447c64bdd84e62f725f3c5ad0306180c7ed8ba297bb1f3c5ce4bbb937611dc9c2801894730b54770483183e2354c418950a84e70ff41394a2b94560dc41bb8c02945728ac1b48a389437341c3e78d028b4f242c10742738b4e2a94934801f0c0609cc50d8ae313ca2b4c5508ab5018a07c422183791fcd286e93485c50306286c439874f0ace289446b81f11066328c9238a4894371e0c0c1855f1b5a02741fd843503463e4c72a941300f201dc5ee42738b4e2a9493485c50c3a007c2af82730f06070c1fd84571f7a48dc50d921f0d8e17743cf957b252a2eec7af83f7271a192433e8733068e1ca25ddd5ab0e7636144a883a907ed286e56989e5159a2a8455780c50a8e0de403d81891a7d221e0c4884f909e0802406d10520a20a2483e427383f2169c55292690b8a007c2af81830f06070c1fd8457246e286c406921f0d8e21cc2ee85e10e9e027c94a856711ae1fac13981c8901b157c1fd81a303062a94934809d101a1d3c2b388d70fd620cc4438bbb18ee08040628a62910f2f9c0d48a6a901b48dc078878308ae2a9493485c50f3e221c63a818318ee298c5ee80c506f201dc100880d028d31de4678643143131d61fd8bbb9772233c63a488783062f9c6758a6b06f201ec7298e570e5e221a50dc7830386115c91b83fb030607e455292690b8a157c5dd874f0ace235c3f588331436487c36385dd0bc2072404f929504e701c42698683123a4e340098429085e09cc0944a1b8306341c9238a65119e286a5ddd26910e6341c5dd8a7d0c8633e25ddcc77119e2eea439c1830b8a180c363879f0b3a3dd4267807108f221cc0e44def86da33c26b9c8d7017e589a42dc6c71bdd169e00f885b07f6169c6f6855f0346180c0c187cf086a32b422191c31f2220ac230889117e63fcc62945a795c634842d38603196632340f88f710aca502423c8071096657bcafb4c29888e110c614485b803e0fec42d8ded0abe068c0fc81830f9e133422b92371442314c11e844702b6555c7c4485b8abe068c0fc861d10b634843c184cd038648dc5108c5b047a042c0ad81131a2637c47c38f8b1ae610ec29d8799279a341a6f8c36d17f535ce7c58d730a7e26c42e495f69bdf17248c74ded8f9e2b72294d2370a52168a0a7c14f1aa537ae0e58141040509d630482749bd31384a308283094a1a943bb4de78242564248bc5a304ca245a692cd25041d34360fc845b273125960918d7e90b706244b244cd88c21332263c85b274105360fc845b098d007e6f3814d1ffa37b400f8de90052157c6f58b9f03de34343c5956110521f0c6f7812d087a3f2c732857e9bdf007c62b4ded803e37a46444de79bd200a400f95611bd62e7c6448f3303de34349358829025a379a6f5cde91b65376e107829d1bb537a61fc814c8333137429d81989bcf0f546874de58b52564a6f1c22d250d37762a1854b0a92343c67a95c51a09376e4a98fd6994b127429c928a829b007c0a68ade8b9f16b46448b9f03de16048db8d0c829b007c12b8ddb0b9e557c12b9585003e11940e192f304a636a411785e10bea1c0490f822901e2053493e88291176343c53c925719e905366158a47193a32941b8925724b205326e8c6092541173e00f8adf0b9e37426edcb9f108a32ba2e7c5cf1b871e2c23281c30f8617d49838dc30451173e00f8adf0b9e3746aaf801f173e3a0479945cf88ca007c30d855f0f16070c6d4825325e656acb3587170bda17d48ea823d0452173c0ab86c30e7a19fc26945cf8b9e56026e7c603243a21ce4398c069b970aec6e3c01304d53716030881c9b87056c11e4d519ed6401c2b0901096c3087c0b647c79e92))) (q (ReplayFast.packedGroup 6 0x7c2c486cb0602155c2e08725135e126c3c588730bfe00a4799926b139a343c0cc80fd1a0a4d040ca853f19e91c9600f93348e4717fc6f746d38f9e32c22c4c3010b1255841fc80288d97007c12b8c2489cf1c4c15984e68c9b18643c695ba8a4f126c29342dd89ba0b72293c7010a4d19160db822b1cb21b2a2e7c7010e710c061808589803e266229bc64d0cb22eea180c01f15be14dc2d98645003e0c0412b8873046e17fc5cf85cf012e06bc41b8839025a16244158823111e081c05f846d06ce5662322c01f2abe3cca2e7ccaf234a2e7a180c78b003e11940e18dc32b563b0c799966b1aba4bcc12b8da904a632bc11e85f5005210fc11481531276173c18084372185173e1b68bf68b1314dc00f8b9f15be29e46ee890086031be41804537803e34720cec19d032e4c7223bc47508ee14da2bbc3f91b650ab63b7872281531dfc2bb87690ebe162200fc00f003e0ab405445898efe00a49bb42ad87fa0ab22c3c0292be90ab62e292b51b4216242c392b5055a173c56d8c4f17de111441a8d328b9f171495a86250bc21e0c15685870bba36849348d010c2e561498b87c30e020fec21e81ef07d2168c24d85cf153a2aa441e8ad48b9f4edc40b883b18fe308446084dd2b39161e2e292b51b42161c2c4cb9b08920fec641881715b1161e2e286250bc257d495a8d1a8b0b379c8e289748b0710c4183830304c20ac415987ba8aff03dc794439b8f9e29f2054c01f07360fec1fe80a88aef16fc3b286c10f3d08d62df879e815308d42bb80a90f9e02a457185b317ea0604acd93308153348456e8449276e20e44118c850302205cad481c9139216dc03880a919e515de11a857717390b7629c92d6846b16fc4dc83fb07fa095c21a88dd087a352c38e871f0efe08dc2c185ff046a07bc2bf881707be0f9c550894b24a21e6416e4235952e2dd45b78b65046a2df22c1c435046e0f9c6298bf306da0b743978fe88aff3204611883d177115de3e78ba28a531c9422e439b801e33fc68a430184c20c021acc37106b108d61b68caa803f003c00f839b0469137e091937f26f50e6e8a2839a88e33c543db8f0a88a706046d2439b873629d49348d01018a2b641fd8c8317da0604412439b845a4b0a11ac4df0f9e003c00f84df046a0e6c22983fd07f610d461485bf0aae187411e878303862b746428c53122e2fcc0c082dd23fa11c2229c235001e007c26f839b07fa16fc11e8fb30f06070c2309455279e114c74495ab023a4c748c68529086a40147338443148a2efc55945298b7e1da480044c783f2187426344df87fa137c2ff82351942007c53e8ae307f632cc6468bfb03e2160a26fcca11a41131e3c18528846b007c1fe8234895f0de45fd441b81f649320cdc78123ba452c891401f954a007c0cd83fd1bd9066e007801f08361f3c0cd41ab8f0616fc2ab81aa8337071c1cd83fb086a32b4642819b03e21e8c221818118a62fcc1b6846d19e2223c4e488831a76542c10744718f0616fc3cf8bf30d8e0db4679846d00fa467220dc01f0f9e003c00f83fb073616fc2ab861d0f0650c40e18a2108ae48dc2d181570226056c6298d0b17e6245c223870706da35a48d390d088171aec25444098aee0f444cb439b8f620946b008d14803f2a9400f41ab81de0fda00fcca1003e003c4e48251073634846838cb307fa2b8c2d983fb17ea3dc43b9853b0a8a06ac68995f70f0654621cdcd4d1a42341c2df85570c3a2b8c2d98783038648dc2d180f10226126c68984af25810946b008d168337070c30e8fd90f0616fc088838908c2133477895ab0bc64fb43af876529b61e6439d401f801e106c650801f083609440cd8435073625b45fa8cb313ae102457181b7045649bc69d8ddb18b510264938071015257dc03e8bfa833740a43b4819b02f615cc5718d210bfe57dc6598ec517f509460fc839b12da275c63882508737106c69042518b7e155c30e87830386288491b85a302ae042c0ad80a9234e12a435d873a81531b1cac1401f99fe345a007c57f0152171c89982511ffa007c007855f18ee29e45cf8c571a0a07bc1b880f7073603147e58d0f029620ec2a3881119ea051c89e849f00e25422203c603098d02a600f82510b122e7a00fc57f0152102400f8c4b04a2003c615860314f232bc2038c5703120dc4678401f8afe312c0548251003e29ec0078c5906e21024658843f29c22b82204c57f189631dc20480a9001e15fc1288a791a0a2b7c62b839b06e2343c91b80f1030603143018201109e20b44178cf511122044603956f028d102605481f90afe1824314911b001e094453c8adf18ae0dc40c192a719ea2734899858f0b16182430181b11a1e1ddcae6897509c21c6423c87ab0d36301c6b98510836301e40c1849d0a821ecc69f8479017e030c28781ad8df6083a054c57f04a2588c11793b901523ff494685a5035a101c6578d05152a33d20d6c251003e180c6588ae11a0e494c67b40a9a76215fa007c251015216140d688cf0c2621cc2bf800f0b8e44cc7fe86030aaa2e7c53c8caf1a0a1e8c5fe92611a1e20a4096888d042a136cae741ad84a2161405488730afe003c2e391331ffa007c6588ba114f6341c2208bfd24c23444414812d0c4a08542ef95ce815315fc625800f8b0a15fc1288645015221cc11985cf27724c2c3ab800f13c6) (q (ReplayFast.packedGroup 6 0x8dc107801f07aa204412b955f086e355c629400f8eaa021c5ce83b9038e021c00f800f099a17d41298c24801f147c1dc800f038e021c00f8873041e1f446128f331022370c1b4822490e71f44201881090d712dc8634845a01e0c8c7eb451f8eaa147a418cdd302cd147e28f955f07a9147e1dc81c7010e007c41884030a3e0f547998845087e2e74699812d111e555c23648458f1636a423281c304a6370c979871d2b5617d411e80190eb208a40a98261020a553a2bbc1c308ca1e2ca53451f877220c42bb800f0b72021c00f851f00523ccc1298c85087e56a45ce4831810e007c408d53b18490ee63aa83b88e133a5c86384b32189149e85390f3063e41fa1dcc3b90a4d089621b820f17fe0892293c3d5005255842938709010e555c629470983de00a40438c53088a2a8c07e926b1a15149e0438b9d001e1f3429345e59d2e04cc7a4425b83f2096a13bc2772a3a1c222b2c03f2335158e1de963b08bd0dde1b483771469149e3aa852707730fe41dc43eb80260faa293cdb30a3f021c69044b98ac612e499243d5810e007c4cc43b9810e003c3e88adc871f0e2c070816c842b1384394414b8c0618146804087801e1f340a580870772557c422408787723ff40a5838f146e147c2b283b9108a07bc2e385e52b0a44cc71f8a7114d6085426e808707aa20ec3d08a631182487c2ee955d0a4e45aa28fc3b902963ff46258a0487730ee42f2887f0a3e557c571451f8bca0e3c1dc8565183617941dc851f2b0a0e3c2b281ef15562b5c07e8a1f15410ee61dc955f071e17941dc88111b722a5c5be8b6f24fa10fc415889108da0db45b24811871e052c2f289e5149228dc93e843f10562244236836d14310ee61c7814b0bca29f45d18ae3196608bc0c1927d105a2224b1193b919f24e84683438f87723ff40a583b9071e0fe452043b98bca0ee443f825715c5147e62d8e8115c50ee60a583b904ae4ec45d141b18df6357c0708d4e8297052caaf81b10bca21fc571838f07f232320a5c1b10bca21fc0a5851f06e22aacac285c7189244cc5fe8c468a3f095c301851f0acb1104af1451f83de04c47f38aa3018a03c471f80f72bbe311a0a5c1b10bca21fc0f7820d02624ad462d8ae306e23f2c07b85c7107644cc4088d07018a49240a581471a26151c0388cf9093e542489e43eb89ca4c820d8c5e507d6557c0d88b6f06e2095c5be81f10a3e171c899886b1b5e2e5a28fc1310c062a5c11981832616473c5c941b186b2312c12b86032b0a00640e1878b08ca54ac12995ab0e021c5c2f087a10be21e9490f81b103e220c40c1927d0aca473c414847919de147c2578cea9063006495a8aab15ae21cc566843f0d36150441885110f1243c4177820e83632ad46538c9f030606c46c8487395562b5cb088ad290d756148998b99172e03ec92444af8d36142a1f5cba307d6312c57143eb8bca0fac659927700ee2fea1f5c5e503860e3c00f83eb08ae0e7425788731a0e4a9c435945319f206c468948738bca060c0628201105a208c0d48bfa90d744cc953859119f20fdc0d88de91a25213e0bd807103d9179695a801f112a17947fe8a748bcb4ad400f88950b8e21ac95a801f109e22521c7d2b5071e1794007801f112a3ff453a87cd256a007c1c785e5112a171c435d1331a36358c680438f8aee0e3a3a9cd9d0c510e3e00f92b5071e1d4c44183af0ee221cc116886b086a4042441c3af1ffa3992439c753071e3ff4502486b9bc621167fe8a7c8ea7007c1d784008773095c53e438f801e1f341c783b9001e0ebc95a801f0ee2211421a886b03121d4c7cd81dd202121ae95a884f98962e6a422c00f108a58a40628d071bc62e5a422d2b517364ad46f18d1a87730e3c00792b5003e22542d587532c52580c0628d0704ae328a1c7c00f0f9a4d1c00792b5003e22542d5860303121d4c9259415280e58a41dc88cd11ae175405f838f117620cc69283af034604c43b88f8f1ef210d4119923701e221ac4279019254e2112435c4e118e9213e12b8d12908b095c67c43d587aa03f42c4c589107520f69828e7e906b2354215482f8a7a3a622fec5fd1f99196632c89a0904f30048e94825806a3d1a3f1c153266d15f63328d9e8acb180c2b245378a7a15f223ac4750a6d117e3d4845e8fc300cc3f047b98f5623223bdc15112cd1dce0ab8c0e8edf0bb4a2347658c06301a3abc66715611796abf800e8a57179429547558fa2003a00fc78f003d1d4638b87110e3a006432e426f89da09ba392c7811b111c8e6008f308da70ca471345658b5a1592365c0711ec519169ca8e6902723cea2b9c6070b760c1c17f80af229110763c68644815b02b48a443d9883a0f642b9426584ca3042322c59d0f0e4b922c4c8c105b915fe00b87588aef1f34007430188ce0ab2115c30705fa1bd415f419d88ce1c7c9f4819d0b4106561d192bc801f007c0ca800f1a31065695a819483834c341a195ca83331c1c6c04195803e347400f800f1a3e007c18081950aee4cd20cac01f0d96065411c83010b82155c1fc84350e4a1e2c4d780292ac23ccc5cf87c114f2322c2bf4195803e003c68f8301037606541159441033226e43c584652b5607020ccc01f0d961b4c18085c1032a08ac2c4801f1346274c5e887cf12f210fc5fc83df0e4605ec95e8644832b007c5cf830107f2) (ReplayFast.packedGroup 6 0x32b438f825706a132b665092b50556322493486c10d8e1244655d58f218929f6304913094f3295c53c87cd14f932865e88ca10e79328e11b8fe89943322c39c87bb0e3a00643608b0d18ee1c563dd87170e3a006436091d50efe1c44186871512ad3276afb8cf2960350a47a145e58bca3c024fbc1710fb91f7e09d8f4883cf51e457d41d583ce07542d147bb848e092c1864715815e1e643dd4351861a1b8439342ab8e721f7c39080190e2a1c6c38f89f706a22f4458485c52586189439e85e10d822c0412389bb173a17ecb1b9209058e0aac4bf4b9d848e47743b083bf0e992c061868957069a327257fc01b0026026a57ec4f51df11f7e4fb8351173a49a42e28ffd256a189439e85df0d821b1c24887df16422c241b68b3716722a1c59e807d08f641c47548b3b008e043c04d47df86a22e7493489f7256a1cf436086c70922171431285df14964b0c39c830d12ae092c370815d19421c743ef8aeb15fa2c0457f907116053286584872915d6043c1414b9d86a21ce45e88b9d18ee1cf2633c3e718cd30ae1df95b8973b27dc5e889b90e721c441a8830d12ae1c9c0579437132e1cf43d4c71d0176483c21087a904961c5c388861b0d82214461592190ebe18324fbc3510e7227dc93483590e421c6c38a801916122e7439e82470d821e643ca92d30cba17843a683bf0bf658dc1bc89f8973b0c344ab834d015e4f0c57549f797a21c7c1ac4379980e2e721a8c351048e1ce46458ca10e421c7c38a801916822c241bc89f71ffa1cf460195e5243e17846514ca199422c82651c40107a64b9a650cb41163f0db458443518e720c34370895706a21c7c12b872686b32c7c1ac89f8963f2c4c57d836f13d90d465a08b0706da2c7c1bc8351069a27dc6cd8c9d82ba2baa58fcb1f0f9a2c8a583cb070f9a2c2a646d3b90b6a44ca645cb4116ba1f445ad4c8996ba2d7c3e68b4093ef27dc4fd87cd13d932166428285051a414a642d033052641fa641d07d09de41ea640d0a5061641f2515c23b112d0dde1bb8a57136e30ea1bbc20f14561f3c1bb4c7faa4221ea63bc71d0032091c36087590f320f7cadc4c73a1fa3d548f1907a98b33c3409a8f548737295c1cd8a7698af091c3b0954c989f270c3cf4c498c3a49724e3c897041d25b64b689c6988f061c7b546a18d421ca2615c71d00321c5c38892210f761d625bacb751e6530a600d82ba969b2d3452b47df8e3a006438b87110c361d4491091d50ab61f7a611c12b25ee24ea610cf11051a3be2609d00b051a3f122b6d16f0ad925be4b78f4506163cf24b7c30f12dd3046a598d5a981f39241878e8e980f051409f8f0e98071a6433d86c8814324ec370903701412fee79c8f5107623c725fccadb1d5604f47244b7597f20db45ba4bf994ae0dbc5f94bf7808e533a50dca1b19912fd6573897913d52fce5ba8bce84ef1a5c13b4bef8eee03562c7913281a3034400180d497db4754aae446388c654aa355c58f0b221aac9ae4add816a2b725eec3ff01391d4e11687528207040c6a34bd196822efe5ad87cf16bd2eee3e78d0697733e6476984f51f252e8e842907b0ac23dfa5d0d2b526252e7e71e8eaf09ea3aa25cece3d0286034a5cdcb9b1c7a04d472442c786060b1a5cdc139027e3b325ccc13f1d612e4e2c786aa8373026404e85cd03712df614b828b20fd2dee3c287c096eb2cd45fb4b6f9c46385c2b08d7696cb45f47b64b4d94f21f4453b4b358fa22fca58ccc1306220c3c7ae4b1791fa255a58ad30b25a921c64388380962305747d74aed95da39e414b905295db0a4c1488eac95d73b7c14882851d0923f60ae8fe8808319cc020847f11fa1f9a570c1e520192b761a593f495b7051409c8f5695b31a5c7f18dd895af092c8a5961e95ab04e41bf4ad3a19647848664ad18086057ca354acd85ae0cec3708dca95930cec3708ab09567016c09d810095630b649be4aab82b2018419c881d2ae64bb404c4aa98d3e0cd46e946318c6250ba31ec6990c7914062848501242a27549cd89ad0ef60d8a4d6c67504964e6c032840f008648548e289ac9543077ca194a9d83ca08f254bd3c729012a56b1693c70d6929ee34082ed2969291e0518a4694e300ec0a184f126a20352523c137148d2926051863900be3e92523c4b109e21994a324a458cfe4c0251ccb17169a03f45764a3593d627cc38389fa943f27a4540807915f928162d685808b0757ec38b87110f521d849b48f650b05280658b8b190a722c524f0c4670e3e16824ebc5610725274e0219532939b178c2f084671399273e4e7843f088e2cd24e7cb1108862c8a4e6d2fd0f851d4e0db87528dc71b8cb1f49cbaa36045439085351393177c96849a39346525407b80fd14a1268e5018b8301f62daa4d0c9e100f62b224bcc0f701f22c624b3caed15d611ec578494b8db640dc90882be925f27ec0638b50924f110c5004919844a2772467c44f08923262464c1f32ab51a560078605199117662aa87650d2a176244bc005201922468068a391f5d220e0c48cd890e7318c23d8c609023003c40848358582003c0758f171023030c0648a4e8eab415c78a82c92155147e2288d96815b155c05643d5978a2ff45e343b983e2461a112c225141601f4526422580f201dc5e14087a29620d200fc2ab1039003e3aa851f001e021c1dc81c7041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x389c628421b8dca53240578bf3184a086c6de8d3f0826013c4ea850501d9086ea7b821b1ab6353210dce271799039605680af05b22b249c480e50086086c2b5c31b09ff0e3419b8e10843702b416c80af01d60394021804f25d24e24564838d066e34547088c2517a2385470486c71f62003c3cc8c9d04a2295c87c854b0f6e3372056c0ad05d6083c6c880ad05d601348e0953101d6099c0e0c20f071a07044f08239112d07068b38c25114a0ffc7e98251047a3542056c8e90e2a0704397838d05822c7430d871d1a661e3c3bf80ad01c6086c96c894d175a36bc6cb8f6915a206e42e485a300ce130c94e81df0c5d086e38a838d03822c7439787110e3a1c5c69980ad0f1e186c160831b175a15ac11e823907fe077401488dd034e086c6d78d971ed218bc27f917e8c5f3774b2f8e7b1096238431786b30d2642022b5c31b175a1dfc3c789b9071a0b042b58f271a461e7c2e68d391f5d348e3b08dc311b915ae3c78d231b2d02b638b871d071a0b043978d71015a0ff494e40ad9ae24f7c3bf878f0c360c6c5d68daf18f2365c3de8d390b9a1e7c6918ac70952134ca97856b015934e611e8d229a6726245f94b1d83821cbc4c48c50933f17247ba88ff1af1262618d894d953a320a38ac1c10e5e0e1c38f820f0e2a34e46288d33008603947dd81e52cc5070647481c0923f30dc0078b1c8383247c0e08c010e661aec360894d1a96363c1ff823d108a195e32d86571311253639986c718a62f446288c9d078a003c0448a5700f6347a474c161071623a248fc1c10aff35a479941c1870e0e2473b8733038230043638859041e36244a68bd118a232740078a5700f6152c2a08d9f133e333c021891f104d07061c3820f071203ac6008d89184a070467986c31c6a4cdc1a1857e9c6b278411c8fba838307043bb859d272538b63528e2d050538be1a0833d087138b600d8257225938ae7478eaf059a38f2714c15f0086544a704ce091d55389e7e28e67050e3eba710d07d214a0c8c8844e15a106415c1438eb09c2701a440e4e1198a210e45f94e0f89c25182685ce8f063e3a9a679cb4d19e6152c2a08d0a99e733cc65b85431975347e7478d1f1d6133ce67a87d119e53826828828720f9381e612861b129d37e682b82cb215537ce880907b065e3d526d0ceab1c7a04dc7244ca1994241f2198cd53221e3d6419890f294bf297c7584d9da21a429c1668f109acf37d487e84b71d5133f63e88cfc98f336846ce4afd95fa346a5eacbd521f643f4786907b1d52346c6b34bd589a62bf4628871d17aa4414069907d1e1e19940178c7897ab37d45ea4afd89a62bf46f98cea9bef058c9fb4df39bea37cc8824df5896212cc7564df381a60a3c83e4df18d4a1b8419d828307ce0f8400d912d04ae24fca30872894d7286c6118cf714d537be6f7923f1bce0a2427990549bdf44342798f109bdb2d346e28cf799ee379c09b8de99eb20a2479c4de79dde0a247884de39d9a3cf47ac8d1d1e71359e0178d669bbb198433390549a7334e48864ddba20a414414a8eaa9bab057c04e4c839f5e3f14144900a938f0e2c0b089c68c5f46d447086b30d26320c3174dc38636069c7d78bf30f1e348a6d7c0011ab20c846ea4d23a016399c7e286931a45369672483211d1d36866d08f3d063e3d126d0c32b064a418a6cfce791d5e0b2c7474d9d9ea641e419090a09b2f40ec81983211e7136460b088969b1332b48834d8586620c948554baf974e2ebc3e78baa9b03443c85383291eb12fc6850904d059643d25e6cbf1179935ce78a8efd06523b326aecf151df20c8c77e4afd9a36357457e90809a27344c1e24d69878a0cb61968d13834e2112678ccf1220e344c7894d63a1fe3c3416690a29abb346c5cf828f221a13d47884d5b8b223dda3ecd06321023be43ec907a9aaf1dd49224d539aa60a547588e4906623a9a6a9d0571e720cc48264d19816a346268ec6930cce1acc9ec945a8637347418d4d119a220a24887832f1eb11b8eafd86e3262d353e7ad8ecd05aa3ce2682cd051a220b54889832f1eb535363e095792c2534fe89a96130f89343e68790808e2b1c548404d39a0a60b2c8534d1d9a3a34ce144828f1cf1349679c82cb1e89348e3338295299a1f8252fce8f240e39224d0c9a113ca01f4afb8a5e934301ec03b95f7134134867478eb106523922629cc3b18a61f3c62d4d1f86463a1268ed0531d5a0a1c83f47a78aae1e9a68dd0fd1d520a3c83d4845908a3f12196cd1b065a420c18f90aa9a37428487b832320f134666d4938a865b0cb4193906292471b3437689230cda414a68bc47b04a134569b9961f0f89344e27890fe9a23415c1978f389a1f3be416a90329a0b3c541978ecc860b0c148574cffa20e414416a8f0e99ef3be409b8f3c99e355c427984ef1e1933be902869f1ba63d6c757805b0a3a04ec6b54cb1a0fa3a1409d8f3c878b0f14841906306523cf2622d109214a0ca41918f57240a41f21e2cc45078a0c8c7ae4c45a1560cbc7a24a31988628c42a18c44995b42941659050994344241978f568e2b40cc165906285571cf465082ab21961eec39c8699218e4ad46568711137232c493486c10d8e2144586849123aa1c548628b9d09de58dc5a284b31d2d32c639c82ab19424ad486390cb1962300c9539313218a13bc5a74cb18e72) (ReplayFast.packedGroup 6 0x1f62010c0ad0e7a090423a89c3008e02b43dd867b2c6e550ca4483bf0ffe1b1c3ce879507fe026c010806300ce49443d385a328922dbc12847ff88ea0904b1b83bf0cf6270c05687bb0fb359ac6128715ab721ce223ac0ad0602090423a82851622255a23ac73d1bf61eec155800f162e011cb1b84750d8e1e743ca83ff013626a4651801b00ce312223ac8fd1069090618080ad0c5e0aac00782410e2a0a2c23a828d05163ab41fd96348e2b0aac0078e97051e432433d86c70f3a1e64aa18f87197e01f456183ff12fa31ac2bc8882848304c43dd82ab001e0904146828b1d5e3ab438a8c252cd6269c3ec847580aa013428784748fb33acc334867b2c6a09ac1df82c11d4256e43a08eb1062e1b3447c88708e2b54841e98055009a482469d8475973e3322120c2ab001e432c74b828f21921c54612966b134e090402a804d0a1e11d2120d0cb219e19a433d82410f7658d413583bf058242ecadc8741219a2b4c34b86cd23291c56007952107a6015402692091a7611d686284751e010c063ec83011d0a2a747e24301815a1f6483487150556003c5be88e90cf602b483487bb184a59ac5ba830104723f123ecc715015a1f643ff873d2c6e1b1c5ee47ff8556003c3ff891906f2295a48cc2ab001e3a5c14790c911d31b1c452ca5700f632fa3ffc2ab001e1ffc146828b1d5a17ec1ff823d1ccd1ffe74b828f219217ec36383ff044a2adc03d89188fb31c5405687ff0fb220d6155800f14961cf49448cf10a1e33223ecc0ad0fb21c523ffc7d90ffe0de45a647ff9d2e431c780814116991f6639c873d0bf61f64612871f16e91f667f483f904791c8e2f18ec88e2b02b438a906920662bac54e90e68e2b02b431787150c5e2a747d74715850a2a747f4462f95d6324c820441b9bce3be20e0c5bf0b9246020cdc5e1234103960e68aac815b02b40e0819b01ca0b5c20d85a187122ffa282d07b08eb13d4664441b841e0e3419b83390676168421c8239169a3f2464540e581ca098e5848229801e2f3a072c19b038203941c4821b87162ffa072c19b038202b411480e50e5e0cec38e831b1bda2032072c1c10336086c11480ad0a1e26e412587330cf21d6419b8f3301ca2aac2658ca12bbe33ca072cda901c908a64dc824b1b1e262210dc19b038202b410d8b4d1916003c66480c504c633c477c943b1bcd086e4dc824b0efe363c391880d06761c746f78a6a83370704056819b05ae459c10d419b98a20704056819b07120e2c10d86e518a6083c11485110c1611d420d44f382c6320a20dc38b041e343c3998d052892056c71342299a1e2f4450d841b01921cbc6f3419b815a31445e8800f14ae13cc4b681c104961414114838703361cbc18d880d25da33dc54e9533016a018451e954725522744abe419b815a07046288bd1001e295c279850504520e1c629850f184a25b412587330d821b1c64e862f15565124976809d0ffe304430583ff0372066caf0462f9c12152c66d45058bc64ca2279cbd11436031477c8de70e5e106a23ac72f0636058c448441b8e6633c4a1d82639c1248fc131828720aa13cc77742639d5e13cc71e4229841e0e3419b8339112208f411c81b70451070605681c1060a0e2c8b3850f041e358c0988247043626e438a8d8f1b3a19943918df717a9086e2878cf114350706056830506ce07041c3821b18a22eb45f982630e3a2c240078a0b17962f1c20d8543178a402428784750479098e10d81c1070e2eb46898e10843707041c380ad060a086c131804700c20264317850518fe1f64196462f843602b41828263008e54cc03080990b9630943638f230b3a133c23ac3ff12f9098e10d81c1070e02b4182824711d2098c39787110e2e1c744dc8835114a25f423a87610c5d11d623a8b4c906b2c840078c37145e30d441a854301a60a3c882426391d2086c0e080ad060a0cb41c3824713163ccc6c7826291d3086c0e08387015a314c5e8800f14ae1efc397847588ea20d2452c50f15f920d677c8e85028241f23dfc32d18a5149e6658cc50f96331a23ac475034e342c147852688eb402c1478e66843707041c380ad060a086c23a8505078a36bc63c87bf0ed61f664e1862f0e2b143c67887148ed7186c0238c7f03711c566458661801e3322317c9b9048e1a1c615897c8a0b186c023824713163ccc6c7877f18fe3c8c2c581b888eb02b40e0821b070e0c146298c2517a20f146d7800f0e5e295c0238c110f0606e42e48f2284370e1c1608305048e086c4c58c531e662c846c7800f186e28bc131871d1b4230d42a19105051e32c2131c2471a960efc13083d30d56494210dc3c50e5e3da410d90811df2418c6588e8520fa198401780a50d9e13cc3b5421b851e36920e0c0ad041e0e3410d81c118a21c7c2338e1083830e340568305048e083c10d847503820d0c1a38263008e54cc98e81e5279d098e1828247041e086c23a916706121f646b182630602128e33d873284c730945e8800f14ae030c7898e3d094601ec6ce86c719390706107821b071a0c148b38d6313c21414a5a93110d0a0ebc0e08c2517a2286c3c783ff106a3f4c5dc809d0956098a282c38d041e086c4f08bd1001e295c0618e3d1d9a04ec787421b84724fda072c2391c4d02b605682d91592092c072815502c2057c4ef83890e662ac44e0821b10b2)) (q (ReplayFast.packedGroup 6 0x1e9c74b435183221ce2198c5e514ad0c963608c2483830f1c6d04191804207046f887330042070419a832507162ffc0c88aa906a23aba192c02103820cd41c682d90dda1cca0c8c021038237c4192838b0382008419a819106622b7444f90b1016a194435486a7057e115c51081f9047a2b1c1f085ed08510cc647e807103820b641c586ed0042145419a88e918a20a061f3833083230704192838b00420cd40c88add113e3464328963f144211d411e4191864a0e2c0e082d90dda0b040108515066a06446e982831c7a39e47588ead003650e4377884b236a248a0c8c3250716070416c82c10042145419a86510d520a043d481910132025441a841322d50646009802d0092011415f923704723ebc8078ee1200e1b3427a819107c24f4241ac47501291ea6192838b03820b6437680210a2a0cd475688fd18a631441f38d528ddf07040108515066a284c1f38d5318a51bb601081c1066a09249028aa91b6211dc008801b003a50e441387a91d563ac47248da10a3a28d40078a50864b00840e083350dda0c9439946ed8d4a214a336c6470c9230a414143258382008419a8bff1b620d44192447587fa30921a8cc2518a22f4436383fd001e327403e8ac2864b00840e08aa9041e14541a8887110690ab611b900c83830ab4854802108ea0c14192910d0dde0e1c1c586ed0d4a02044a882831d5e441c00883c7096e2d34336878303823c8a377c2ad004211d418290a9064a44348b386ed01023abc88384b712311bb623a8021060a0ab48548733064b3c4c902872f1eb6444c8838137064a0b041c38cee864b083c8b394d719e2143c1c4881113e10ab619286ed004211d415683410d4a0a0c037895101020e2c39783c7169a319c37743258dda008423a82ad01023a3c04089511c920d041c58da107ae0c9448d46ed804211d418282ad06820204107916729ae36743768d63096a2466678850f09a633aa483d4691e450ab6156802108ea0c141c5838929ae1cca336c4d3078e33c42878a5a855b1ccc010869f240a11dc1568387120e374c33649078042481423b847504921ea61e388828cdb00849028477055a11d469083871b420f5a156c475060a19ec01092050492083ca6b9167296e0cf415686ed19e2143c1e38a6914da1f3c52744758cda11d433690a90f520bac82a82c100420e1c483872f0d4a02044a8910d05063abc8838f5b00b21f840198295096e04eca574907870e0b0401091130e6633bc88347a98cda1ea4010873306820e323d4c0210492481439784771eb61ea48838eaf0276220a404c9191d5519b6010890706821a9444f89c7120e00841a080810d4a2024141838d00de35c416082eb09da383c33686ef130e08e48058f291f5e402409d89a3052a241600789e88ddf2f44612800f07fa3dd4367c225158519b60408e8f1cf23924367866d0dde24148be948d12370f9c75349199c923a3c7568a5f1d623d3c369490790121cca47ec02111f70f9ca9548e987ae2ebc5908ee300ee003c1fe8aa6906b0044b03480980421a7c404820f106a0e1c6e948359012083c41a8021240a1cbc4748f45004248147ae838707ce54ac7a988f9864e314a474c38b0042481423b8249070e220c09d8c4518a6363c7994883969a21641cd48358e5e20d2438c1611ccd20d64e08e790cda3a3c3678809041e00849028a5f10ca46d437784ed071635c41c38db090132704010872f0f5220246cf47a9a40a1cbc23b869f049238a46e986c70d860cf43d44809938200849028d25195a04ec6fc851d106a40ec053832915662024471870d0f621edc5f8833d18a520d61609205106a003c43880eb2ba227ca41ac2c1240a20d4438c1612a1920d607595d114a117965cd85e48fff02bc16f93888fbf17dc4ea80b922591f6606296288f77309438f8f328f530ab461247a78fbe431a3add0a5285a3c3a3a0c31f034e43d238ac4b7220d1bb671e82cd1d1d149e09d83d68a0b069c806447582c240321ebca2f001e27aa1e3c3c71e1e04cc7ab43c7828204ec76643519cf20b5471e4301862a467c31c40adacb251ac9d24021815a1cf405683d7060200841a883c688e725bc47d43518d8e0aac0078bcb06a22f0c505854b153a40221ebc0ad0e7a0c0401080ad078e0f5c1a8c2ab001e25c4628871f18ee255c1868351286e02bc4cb87a887af1b0436387bb0556003c5e5897114162f0c2a5900918a2431c7558239161a087c56d43c7815a008418087bb0556003c4b8885918a10c060108bf284830574806419b8f2a1e74a35928f0371018e1e3828d05163ab2010c0ad0e7a018c056802121020c043dd84750cf658dc1d789c30482550c1df9085058e3be47bf9073006e1d04525873907ae1b84a1d92890a1e066c2398b9d0cb911d64ab903302ba439a031c0ad004241a484083010556003c7428aeb16fa090477c82d3041e018c3638cbf00fa2b0c1ff897d1a7614121ebd08520f62e8c27a83d6848319ecaa1804d298e17ec16f80e12a420b041d783bf20c6421483986cf0cd21d04376890712361d6c2af891d1745018e33d9543015a0aac0078063210a09044be8e451faa1002120cc252cd619ec3dd83bf0e29018e05682ab00c63be4834908105a6083c163800f2a420f4c02a8d3b20f613d4293825712fd018e33d80ad0f7601342fd9521077e) (q (ReplayFast.packedGroup 6 0x58c7e2450183820e6a127c021049e1bec0458c5103720e32127c08b049e1cea20dc12720d2410468e90c886a3049c628424f8042022436d82db0dfe19fc8f3808b184a45841278389143631445588c53101a106c2788df2849f008404482db0116093cb3381d103723142127c08900420b6c045856a8373022401091e706a21792045c089011600846008c2505c219d436d824b0d764774818826b0cba1d8400987b92a7102460a181351ead022e612824f0042022436d824b0d761cc41898c511c060bf40dc808b05ce1beca1d8a1b2cc213c432b408b80421cc470186db049619d460091dd0d760c4c36386ff0a021904048808b0b9a146c01180b5104e05a425481d48a37092c91281d12bae146a320d66502ae08dc57f81d10c8254e20dcc6c7193a19d460091dd0372010c35586fb1436151c2a28a768d573004398820f17a2339c44146579e023be41428eee8c83116c1b143179b7637ec1678d46849f093c0748c50849f1cc401041e983d2093c8638c071d55093e0a081431d2d07a67808c071c79041e0238906811302240f48047020e00843408247049e1dfc60088590d563c8a127c08903d2011c1278107062e018439d86c72c6e0ffc04d457f808e1a04123826b28d209cc791431788e60d7c62941e983d2093c39d41e9849e041c01080890d02091c36386bb180236fc6288c9d2a861e643ce81e90df6286c8c187090af2094468b8ba305163aa20f4c6812a8631444de820f22ce5014384857907fe0dcc1288ac303ae01f418b406380c607a483444f3a18a13c4863424f820e0224010824f0d02091c3bf873118021aac3b7879e849f02240108a7b05da093c398916709a632746288d1b1bea39f425a91048207040c6fd41e980c607a21bccb991e290c5e1628e8e83d32df474241d79da63c342b08f16821b0de43764107984a15fc04486570dde041c79984f3021a055c320410d8afe00840448c25020e3ccc2798681137a2fccb3582470eb2195c37781e90dea1bec68f8b7d16c2075a083c02101123094340857f2cd6091c32b86ef03d21bd491087c10052097c8ea86fb0826186c0868107062e1cec5f1809b036a07ac9d243178dde044439d81d78042091cb35868124421f043d289bd2bca05b48c181d7046d07a6044857f184a00844de820f062e118c79941d7acd626f4209861b0d02091c0b681e903ae381c9d293dd09a11bbe12380210d0259ac3ac8bf3137a2d3438686fb0dea48843e085f10f4a322c0078cc9018a3c0461095e51e1e1bbc679470d937a1a04107826b06ea011c376ce971e020504863431789e6357416283168aff1bb41c4857e8ddf14bc5db84a526b91bb604486ed00421cc417686811802091c1c687f728023092376c021011226f453d81c116991b9e35f80e10d650c5e831831721551b3665d8539199d1ace605820e8caf11cc1af8f328c7b36ec6fd82c30001119e8298f110592429a196d04d21420b247854277a9363b82044c2770112119c5d2832d175a11cc0a98844865b2eb46288bf3065a3882317c20f136e0da45054467811209dc01080e9024e19d4600862f08ce11cc279815106da3cb2317c02104ee049c60086750112119c279836d06de295a279d069212a0c8c866446798a63ccc35d865710b1022613b808918021cec6288bf312ee2162196d3170f4a1cec60086c712e62142044c27706ba0d7c0748089133a05442ac42fda18e1b9c83e4127990a41a4a1490c8811309dc04482fd01d20d7c01086fb289d03a63178aeb20d1022613b835f06ba083c9d7832d01560184044804301d255cc39d81270d8e119c612432d8c5e289c8194277865a003c13b8b08878b0bcc0aa838c84ef00843988277063605644a6432d80421cc41e2832d1c4220345d3432d84ee0f14010873109e60e2c37c86fb065a2f2c505854917890cb60108c010e621efc641832d034e26143ac44f3871a056418d832d174d0f1613b83431c220e240108731131109de1e2827709e62eb22f2cde91e7913ce0108731063613cc4c44277878a0084398838904ee3cf47ae8f391eae3d6434b8667051217940078a19160a1f3c3e885430e1a52c435945e59796179450542778712008439883c506a218f450c82772106443c82b805f0cce2cd47a14277878a1b3483e9051214a441402f86d10cce3d0c3e682768d9b14743668be92b9645445f2854717b11b3628e87cf0fa2152c3868911238e46ac35b947f20fd18f61e28bcb1416179483e9051214a441402f86671e861f2c88486d104ed17962a48543178a57445e3435187120084398831b101a18f428e85e506a233dc64181e5047602744f0913914e61f3c537463da106443c14490568bcb0084398880d06360e241a88cf714a245441e18c8286a30084398831b07120e1c0218c831656079403394df0476027428389e1099e17246124331869a38b2192cb190f8d064657690411d2e0a5486440218322008439e42ab981e3a5a010c35103220aac007802112a20c94163863d02ce0cc2192c02106a22544352819104920c9438f8711137236c46e98e2d002201bc4c3830d2c6a19ec8ea875125ce156c62b8c0322d608dc651816b16e90c961a88021064a17941a680af28ea1b846d8912d1c0201b44b1855b0f0e245c3cb8c248bcb064418685fb08eb0fec61243c797f2) (ReplayFast.packedGroup 6 0x7a46e9819117e6009c35281e91ba605ac1fe8127004209bc01386a503d2374c39589bd032231420f4c3090f76009c1ab834d0e3e008439586a50daa277c13789bd049231440c8806500860574a3492c90f060ff4a21879f0cba1d3c3b087470ebe109412881a327a207a2137c02709e623ec279826f07160e2418b820f00421cc40138c2518a6314416486db0cda23bc0e886e50dfe0ff4140801b15fe26446e9946907f6194c6ab42c99ae614241648f451b0a0f9c19644998602331218bc02122ce1264aae8d61062d12660108475280909be279802704de15fc39d43178d021bfc36b955c84df557c13742fd8ca21bfa137c4f304de1cec10784f3004e008433a816700ca52dc1f786bf062e52fc1f686db184a1bfc3cc879d2ba226c2137c4f3004e008437d8c2514361cec37d87990f3a1b1c0b3816900ca2a84a1d81e507ce0f841fd857905fa09bc4ec904b08d612622bfc69f106115f66c082951a41142682b8f39065240ea170c6db05c21a046e544f3804e0084352872d13be1cac0b380651ba61c7c1a686bf0afe309220fc4f31c79106e0078bbe86031b342a2853b196d09b674782c31cf107a65948aaf245a28940f88b72824f261c11b4089806a15f2031cf59061e429a013c021004e022438f871d04da018c18081270df21bdc77641278112009c38e871f00c60c04010872b04da3c9c39681e9024e4e6c4dc87591b1619045d64301804e0084395872d03d2049c044871f00c64e6c136871d08e628245d58ba90a86431c7ab910520a2303483e80f50cce0c043e88b0083d30224013802100c609b44dc87170c361b541238681009a0be43a891d50dfe156c284952c80c709b404480270e3a1c7c010872d00c607a435f8dc50042009c39681e90d7e1cac093808b0bc907a6031826d0112008401389b90e3a1c7c395872d0daa091c340875124421d642ad81e91b161dac20d41e98112009c010868100c6011c136871f0e5a022c20f826a80c709b40448021004e26e438e871f0e561cb436a81e900c6160c35f89390bca308ca2c86f92441179604480270e3e09b4504871d14222854010872b0e5a1794a078d2b0c5e4b7c4fe45e585821bec50786ec8b070084013872d03d209b404489b90e3a1c7c36a82470d0248843ac85831846362c32083d68b07008434080270e5a1cac03181e904da022438f86d5141211cc1708dca883f0b842398a3684db0224013871f00421cac396858304da26f49cd8151024e195a136c5830112009c38e871f00421cb4136806102ae107c38686be883f00842c18089004e26e4395826d00c215fc39681570837107c5f9426d81120084013871f0e5a09b435f8bff0042009c396826d0d7e092c39581270b0604c404489b90e2e1c7438f86d505821be437d8f650dda2eb45f9922128de1aac3c781bd001e106c6f1855318e61b8c5238ef884db160c0448021004e26e438b872d0daa091c340804704d609b417084730f761d8461545838112009c38e871f00421cac39680630b0626f49cd876f02a62eb42f286b30df651bc0078b088edf0224013871f0042160c9cd872d0e56018c32bc4731759160e01080270e5a1cac031808913721c5c38e871f0daa059c0b6876f0d7e092ca2c893b016a1be437d8f6511323f1c910855b17e606f42c186568edf091c3408759043e536413683fb17e51c3649d80b511da04ba377cc33186230da376d0c71eae44148f1907c8b43156c3d285a10f851b8e18a8de28d57432483f83151eb1195e30d80290c1a1f7c46e46419f8a3fa41858fd68bcb320486345a18c361ef43ef456ba20a3aac280c4b521f513fe04e953303ff17240ff44f39d1e0b2473c40919f2e1584888408b8116024427f441b88363c0221cc04704d9107e6098fe883eb019c26741d5858a3c3a044c021004e1cac0ea8c2512da07d4030857f01110d4652b8a4113ca11ac20f42fd89e63c02137d0f11e1613c4877424f9d5243f425b90fa83ab0084013872b0e5a1b544ef8089048e1a0412782f905c21bec61284731436477462989bb037a4c4c0ea85c9189e134a0eacc9d03aa345c7aa424f8042022434094b5004e00840fac72b0e5a018c62841d584a2327468b826f218a3c3483d90fd18b229220dec5bf0ebe1e7a0dcc1bd03e9022e1278ecc8113009c010872b0e5a0d42013c0890042009c17086810116371c2b540278042009c37c808b0112075423b824b0db648843e081b905ce1bec3d285f12aa2146c5f9812701d2195caf2943b05fa59842788ceb1992340c29f8cfc83ab0754b3586e3069e10e20eac6db04964884a0095792a81009e0108089011606e436d824b0ad6009c05780b50a02075428d8bf283ab009c209861b024e03a433a922102d21f043d291d52bca1a740ea8afe8ad707449b995388a03083c0108089011606e42b593732bf64e6c280456b88ee083c0108089011606e412592150a02146e42c873a8a032fcc5a683750cae13fe7a48137218d06e60458021011213fc34081b889ff479c23b86db04964884a009579122906e60dc80210112022c16d85a08373008404482db071a1cc40dc84fe849f3c0409e8f0e8117022c39d80890042093c17086810db614041c48dca8a03008404491e7049e29ec4de8500849f022c39d8021011602248f3824f07123144629831b1a22)))) (q (q (ReplayFast.packedGroup 6 0x8045f787192236185c30491330b1618ac119858f2276047c09180b30dba25d41ec82c90f56269427095cd28061a6c33c848f25421cf417787e285930f6495a82c9020d08061ec8ce307b24ee41198b4114f24ad408392a71586334c65f81830a820804722877103463e8a1ecc00f1f090f365618b410306462a164c60905922b0a0e5c5ad0306072a0a7c5ad1b26060c65440c38186053a1e3cb85001e2bc21e2ca03001e279a1cdca4d001e27ba1c6cce11cb6325a155c479093612b42688cbc840b155430181830556081417d8829105a223444484db26da1d921bcc1ef16ed0dde227844d16d50d466369003076e3eb21a0ce631fe20a547d543318662338a19eca5904fb09f45014331919e2e2a192ced507623c1a18bc3b121d50bf6561887f17150bce65f83d919910aae155923c85cf112449340db89ca036c63a42019682060c30482c908624ec46048a5701860804416882303522f3a164cb410c06060c309843719321bec3d181f1040a0aae416883311121762140c601104109f62278a4284db04f40a18e36849f050476541ff879a07b20f4c44915cd0706313859f176106ae0078a90820f225459e40eb81fa111489540b7816e14d206fcb3b13da14f459c40b78a66163c2ef862680df535461c406380c601dc03d8aca80c7298403e89e2804f285c54f4021941a4544508400d804e018c034800d240a0cfc01081590102374c354806f016e36a461240d981be43c205bc33f02564e2c05b852e8043009c00680210e5a041c013800d00c63d7c3548021067e0f1439680d923ce48141fe8f7511f6314464e8ddb01d60f9c1f083ed1ace083c1c586fb134255dc69881aa81d7107c127846681bf442419390a481b3009c031800d067e01a4010868105da09aca0289511ebe004c32886a90dfe1ddc0978da908e90036013806300d2254406c800d004e018c1a580df0d7e03acaaf8c2481d705441fe89d281bf0034010955f008e11d4a9a400d804e018c4a88069001a03666d8873a801b009c0318951049200841a58355001a26f42318c251c2225b40c886c7193a03ac06c820f01be01ec44140d98042018c013834b06aa00344de895108c638440758c2503221b1c3c1896d04fe092437d8f65148a0f841fe87990f3a03648b6874c81d730940c886c7193a054c08a83fd0dce286c52287091b360c04561807d1d550036013806312a2118c61283fb0382009c031895108c60d2c35f827f184a1e0c4b683551c220c241248021280a54d44be82c10df63d940288a1b0e7e0f841fe81e9037a0944075909521863c0486690c92176431405286d1080a1a3423e800c81d703ac1a840d99342036475441e9984a1b1c3cc879d193a26842bc8d171d510706013806312a2118c61283fb00c60454013895108c60d2c35f827f184a1e0c4b6806904920084a028f6507c20fb439d86c70f321e74254870f0e9903ae1bc80eb027e0a5c78840eb9d5a38f47478ea7014a1edc31940d984de286a036cd670ad5018e01380d901d6018c032806d0102374c6d886a900de041e47d8c2480df0ff404e81ff012901b603180eb01b2009c6e986a50d5201b47998c25064a104ca1c966322d6599a036c02700c603ac6e986a70d521a940328db101b20ff4083809d253a598c2e486bf28720f9c6288c531aaa09f4138406381d60364010806d0382018a036c3c700c703645a6802100da018c06c80eb00de07060e082f30719049e32382fc80df1cc450c8a37071a0b0416d82ed1012360414a850880db018c013802101b203ac1e384770492286451b83250db60b846fe81910d3e19d46d88e0106263a2c00d806d122e0afc3cb896280c7036401080630e5a07a2031c0210e5a009c07586a5050601bc06c80210e560ff41e38f75024e28dc5318331130e0aac03184b704764022127c4b726c507a61e38b4c824f00844ef872b004e1a9436a80eb01b2267c64e812706ee3a5c43590c8824f3274013824900421bec1398f65143606f468b9577049d018e03190c881d7009c136834101d6118c612812707fa4de2093c26d004e03ac1c3820f004229ec19a80d9153a09da075c02704da0d040f48021050209b44de8127004e0cf41a08e111bb638bc075850709a6359c64e40eb80420a0413682f301b203aa140c02704da0d0419a833d024e03641c381c1041e2d347178a190502459c2698c9d1ace441428080d2850307042339363083e0cb43aa8295096e1edc79c8a650a3a4544539426d824e0c2413687bb0e7509c61f6827084fb1bc46fd426d804e09b406c81270e7601941a683fd253a2fdc35f426f9a2e3272136c1270e76036438f83c70735049e010872b024e07a62318c24824f0364363812707fa0272093c0210e620f1c01382490e5611dc42c80d90735037e1368e9681b30364010872d004e23ec06c80210e5a09bc0af80df0e624e6c4de8c5318a215f428440df87120366093873b024e277c013824900421a7c33a8bed01b20084093826f27360c9462940d9aabe309409389df004e092428d81270e76049c4ef802104de26f40138c5101b226b481640d99bfa09f4363869f04922f4400781e9041e036436d86f30db2303450d951b060103663c186c70cea277c32e86ff0ab6574406c80df0952071460241e985ce40b2093c02104de26f401386a50e56) (q (ReplayFast.packedGroup 6 0x8f451085808227158c6d98112829b044422d83608227187c0e1851b0b06053491b8a2101e2044c0ab815b0c3e003c6128c5319a6127464e86c71a6e1cec36a899e893b003c29f849d2562239c45d85250e0e338a2c1c61f0b0310d4006457f896632d2204c5bf0ed210222bbc157047915961c48f4c8ac7053c30f800c85cf053c32482610df226d20cec539033909f6173827c876b0ed42b24507801e273a273c34b1c2506f63be81bc898f05444e944b9829e3a8a246c14f2cb911de0a7935287bb053c1ee443b829e10ea21ac14f086911d62838a4488a7070c2634409829e1022227c14f28e1112e23b89aa88870a3c60c425d84ba501221fc38b1abd10de3d6934e88634ebca9c8f4c879f151452641f38f464c0c0f98837110a46421e4cce3001e2d7a0a7c14f003211d21dec01918490dde00c8bd085e72bdc0078b8c85df056c39c42c988860dda0ffcb87001e2bca04bc43d012e4e4c616414f87f6053c0ff83fb19bd081e2ab85bf122d07fe3c7814f044a1f441fc955f0f1e30ec0ff820f08623264177848f168207c42ff85b100322b0c11b887f2a2e06bc2318837107220ac4118207017e0b2452b85fd07920bca164c5b107165662112c01919b5053e007814e83ff0b0412b84368363152c2a48cb4829f0064645401f8c16123200cc1ff029e003c00f89a50031007e00f814f05920ef40e3822503610ef600792b5112a21fc56142c9877a123a112d585001e12b45618bfd1ffa295a00cc01f2b0a006411241b1829e003c0d88cc8829f053c0ffc1ff08690aae220884c833b11ec2d4849d0971053e0a7819d003e56140ff8b3316aa2c845a081f3089603f458f8aa283ff095c00f419daabe007a0a7c2ab15ea4c2c00f958509b2053c0d888ed086e06741c582e52b1e2d545a585392035067698581ff033a2d020ffc01f2b0a31343a981ff00c2599c094419d803e23b49859585033a273416442ab855608bc57a43bd85de007a155c2ab003e2bd4116819d071b1784129419d803e053c5a0895f12b6561490f838d059206745ac438d95222d044fc9585243e12b41648b4b13c201e40788520855710c400f8563091d089621f8851079e0ef48e8420991a6175477540778556287c03d8a8880df0ffc119401f803e01dc2c081b1001e01bc2e2809f1ffa189495a85e10bc608241128cd885cb47ecabb873c844b1984072800f091e113c65f420988760b9421a409f87fa0e3200fc58100de2a9403b843b086a06c4940801f0cc2027c8a2800f18ca2af453a839308a5027e22b81c30f0656ac2e28fb3250248dc552800f0c2e157c07281a31b5a027c10485a309be19348d38625122e17841fb83a91eca139c8ae8732813f02746938d7b044a11ec55b401f88ae070c3c195ab246e2a940fc85c50c2e487c36385dd0bc2181c3cf809f252a55ec00f842f07524e3476786490aee1ca4399407796be2d0403b8ffd00de17142c08783036215fc5a792b50b062a42172c38b00de1e0c2e281b10d8e35d439e879f0e761dd49c6937505ca1bd4329842f08aa1ca22c1cb5915ea2ca4224892b080a1d3c94f8b4a8b030fec037457f80de2a9403b42818b520a0203bc07700de13e61fe8a90880f4b0c2e286c703ca23fa202c5b70afd01de4fc806f00ee0fec21a43cd9d6e4b5488b4077838e01bc1c6814f00de171430b83fb16524b4c2ee860716b2061c3218b4b0f06070c91b8b090b464a54078807709362d543eb956c871b08cc96142ab838e01dc50f42098f06168c3ed806b07ee26c425486472719053e0d88b4e80df1014644800f00de4ad466b406f9912003c20283cd14aa06c46638ffd1582157c2d6806f197a588c0a78b891c8a554c634406f8306003c10489330442334403792388413101c0f78b88829f16b42aa84051912003c67086130362331c1e68a552c46170c5c481ef183606bc1c6814f1b261ed421880711052236410782ab0411113e0f7840681cb157c007818301c91016644800f19c6322400783cd14f23ff495a810703621a546648ac30306113c20288132742233427c8c090b0232642188c6b24be4ec45c545818aaa003c0f887a31cb62f9c2c18b8a89f3060c9d088d31172003c06485810baa07bc27c8b8b0a72160e4998cd2889f588c227458188f608260c18765228608222bfc601030e11ec9568580879b0f341ec8cde879b4ad41ec81b10afe0fe41e6457f9682332466c87d918d515f603c9562879b0f641e68ac28af74ad408343cd87b206c45a08cc9018a4ad408383cd00ee2f3a2bbc3871aea2a6a0ccc19925de3fd22b5c1f3165906c69a381b08a37003c5614509a45a28940f88b768a0344cc279c5c507b1139608388951f0908065ae800f19bd06c610093b9045e44cc2e292b508c6113c9538257036112b65aa800f19a5123e5c5847d801e2bd20d8c4370716242c8c081b088c722545ac444f9912003c17e444d95c61f3456f443f879e1d72202ccbf19f21f3467a4201a4d208020a7c1ef035e053a102c49d00f215043d942018402561420282010c124ee48998233256a164497b8107046610dc5a08ac31932334c0f88611040a1e8412944058402561410092a7277244cc119859125ee461416442ef9b52261c4a885768593003c5998b4b152227e45aa8b2100f2150421f837101f615ea100c3d919c6) (ReplayFast.packedGroup 6 0x327a4a6c00f0032095c5e84941801e0dda49cc019133124ae36d86fe92470db4155491ba3b617c46d347e5870e1b8c1ca95d30f0d14660a7851918d51e9e178873a8b5b13744cd86e90b591466007814f165110fe11b8fb4871f2c940078c5c860724945ed81331e050af637082bc832f003c59841958dc20aea00ac19522b6169c4be80150606460200ac19501c2456c2d3801502ce121421f4195a242246a085c67b0e6d005600a86091246042c0ca81530f8e143a0cac10b0f8e042c21d850f02aa1ce43ec88968217041408582470b4e015401587e512f9005608887a7002a249c495915b0a32169c07085f109c625f40a782c72c7e16c40ca821f032e10fc1c7492b8f4e005449387c704d6143c33d81550e79249e340826b03591e9e082810b048e00ac3d380550b4e143c3e6814f24da0032491c1ad123710ec00649198be2178402680550a191f961e883bf257912d633284b508851f2e98687ca8313006420d814f17a2336c635811303122e2c9d1914326610b0616087e4922b0b045f046f185821bc2488c2c123e11ace16086b28cc30b04a0c4431858210c2107c661041d0df6160837c921757741074087810e083a012c025041d08ae115820e92134eec10745d98bb2083a10ac215041d146628c820e86070c0c10745638ac6083a1c5c38b041d1026204820e824f0b04093490785824bfa173c2e7041d036e06d820e90c30b04430466d858219b247ec2c112d123ee1608d4c91eb0b04a6248ef85824ba23d4c2c10f510e3e1c7820e8ae715cc107427384e6083a476cd0d041d074616081d091d331d4107485d90ba083a1ddc3bb041d23966ba820e91b30b04988420b8582082a46ac2c112f5233e1608c5e887f10fc10748c985822eca44fc2c117ad0f6e16083da91330b049c441fd858207f2446c2c112a51dee160877a91130b04795425d85820972348c2c10d21221616089b291070b04a9c487785822502438c2c11fa51e1e3c3820e90d70b04904485985824702429c2c1296921461608bfe909b0b04b094845982e083a372c2c10dc920d64cb820e90670b049d5448b8916083a225c44b041d1d863b0820e90630b04a5b48218582531a406c2c12995202616094368fef0b04a0847e38582503a3efcfa1041d1f6616094588faf0b0499b47cd858250123e5c2c127c50dee160837a8f8f0b048b347bf858226023dec2c111dd1e8e16088e485f30be410742ed85da083a174c2e9041d0bee17d820e85bf0b7c10742eb85d6083a071c0e3041d0b5e16b820e85b70b6c10742d985b2083a157c2af041d0ace159820e84d30b04134426b858209aa133c2c104cd0ade16082b68deb1bd41074387870e083a37fc2c10dfd03b616080ec857b0b0415e42bb85820aea37cc6f9041d10ee160843a81af035c10740dd81ba083a158c2b1041d11067f6862485ff1e8c17f40e181c2083a130c261041d07de22088f480c707dc015402780c6009a3ddc98d29e6075c1628f810ac2428a3dad1b316c90b4ea7981d705a63e6487f85612229183e30794328d9b1b8432e46618d9a1982043c6cd010d098636682608bb31b342ec47b38d9a4ffa204c6cd08111eb63668b9c8f531b3456b441d8d9a1072257c6cd095d02a636680a88b0b1b342c242738d9a09ca3d3c6cd1a591e8636695b88d371b3434d47978d9a477212dc6cd04b51d6636687588f131b3474547878d9a3d92392c6cd0e491e0636693228efb1b3442c47758d9a493a047c6cd011d1dbe36695e48ed71b34ae644878d9a121a3b4c6cd24311d963668c708ec31b34a7c41c58d9a07123afc6cd23891d4636687608e6b1b3469a471d8d9a4882387c6cd23a91c36366914a8e131b348a6465d8d9a1972015c6cd00551bf66b38eaa8df74d94946434986920a0a2b2c3052b3e083c2b282ba8de3083c1828e831e990b261648c3d17191bb633e95fc8dcf0bac8b346e3934a003c4ad45598496091ca9b85588dbf17849eb46d98d9a092c9c346d7961e003c60f46cd9352003c4af46cb89623ae2195cf2506563faa359c15301564ba49c483dc8d573254647847b19211a9e3538b69185e112461346a78d4e111464d46a7a8f62dfa113c23d044d130e26184c90b45198612588d48caf2d8c0078ae48c832e9c0078af88b071b2c75f91eb1cf912662c184988c67194432684ea800b0014484437d9e9a0df46cc462f83de4c249db46158ebe258a0e5c1cb276d10465fa897901f62bba0c2c5490a962e3a0bec18502fa1f7217fc615119252e2043d14b238a00ac21483ab010d072e0d788391046072a12fc411278508ae0a7801304be03741154025804a005c123824b2a6e039c37d82fe8bfb02948c94341868217f472e82971f6d184e2e194f0842b4a9c37d86090f121ce452586df0429184631585df2899182ea35917701290cae1958fc08bfb0d0414982911cd9179624f8d6e881356946c643978a164e6c2864307a12221dc1cb43038df6242c204873d14961214a8042e385a6431a130c307060609841714599803a16622ecc14f0df917560c18837107220ac4118dea8b6f114460d45b1829e2faa089c5b104ae044a2d8c5b1001e3262089c61f184a0ff408945b18c3e100c2c045ada4721cd4652438b871634da2c1d5d92bb5158e6be83068a4b1e04951449d893e13fa089c61f0226))) (q (ReplayFast.packedGroup 6 0x9963cd85690ee1096e2f385e907ce10bc5b88e24839f1be4371801907ce1d64628408f8b22166c077401d83f206b400486e30d3e1e1c34f814f0506004400d801d039e248437187992676023c20041cf92c610d2067c14d019d06c686c83b32179053639581f90dea0bc4371814d08ba09940a78019184a175c20084130d3a078c4d7414d829e117499d40cf836207e40d682fb05e2146406790c11e0a0ecc870892121ae13c40d6801901a3286c12b8580819f06c40fc81ad072a0bdc17d82f10dc614640a68ddf1bc241dc77d9067076600e40a180a521262484843867309e20344067890d0ff6077c8b7922908fe09cc3cd918909562a820a6c1b103f21be40d683950a320a1412d814301a2073c185837f10da21a48b1917d0299073e84e83b3039d03460a180390ce613c412c87fd1092003c8b980d084b70a141ca82fb1dfe0c2c1a841b1864a00241ca82f10a32006439581b104b641d4832908d07660c441af908e84b70a1412d41b18a3200640d8906f212e4374191835f8f323cca192c2f121b60e548458285064a0d460048bac864b0c2c85a42518962199453841f9864a07e41288434864b07e41ca8019086a117c61241f983f210d218bc13d026e38ea181c13b0605093e5ed8145049d065e0cb89fc83f307e412b83bc83f30064192823703f21e6412b8181835a0bdc17d82f10a3200645e8841b14362b0c51481811ec23d9c7b98ed100720c5a192c1f900120ff40dd8ed7029e00649f787710e861704192891707ee116461243258032186c6124301803208e40de800f134651bc797418580321bbc04b818483f310d437186f90dea07e41de82c98e3a1e84abc41f983f2173421a86e304e6491416441f9886a07e4128d01504a10b2637c87870e1a1d32128c01917a2106c0898cda83f30bdc28c8019046e07e211dc2c90d4d07e61a894e31ef106f6572809715f5065e04b8a0a829b18c4a2d411d8c9a15744b54009835a053417b86e30df200240cb872b0e3e26ec3a38749023a146400c8c25143606f43cf85c92aee09bc7ce905b076e447208ec0090df2053c371819713761d1c38f872b00323094a5281bd0239065e178839500120f841ef835c82db065c1b040cb921a3142058c2391db2286c20d8bd1018a295a004c0b1029a0bc40fc80cb0476248421a840301620534184839505ee0bec0a78019295200240ef843f03463f74773901b0abe23cc01c867310be458c8b787570902408c255933a801302c40a682f705f60bc4004816d14463ed480d881b052219cc1e280970ff908ee00c94a91fdd032e0a682f705e21464065835f2089032e17b814d086a100c0fc80b106120e5417d801904a23bcc81e8f7d014a23cc01b886322fa45cc4348fb50476032c007838084a3053428c84030df21bd4184839505f61b8c00c8325079e0ec484d88f310be458c1288300879f100c37c86f5029a0c241ca82f10dc600647c188f310be458c3ef82518e561e641288c2486bf42fc1d88f8a862f0a4c9e5423b826204fc11d81e500110c0617885190eae0c5c3ef425b8e561b8c00c8bf30efa31420fcc6e3003207e412d8c2504cb09cc35d87870e9a1eac21a425b83f21be4371825b0f0e10d437180190e1a4cb4612425b85e24fca0fcc6f90dea1b8c8e8871d0a5210d20d8c1b121bd073e8598571216d06262df811d8b9a068a08bc3a9086904467f78ee7026a3cba058c2fb05e20c0405881111fc102c618081b703120474abb82f705f61b8c00c81cf086a18342e980b112ca045c0ee81f904b6099402b41f983f218742ae92bd234610649da426580320c0421a8a9d0161073e22d843483630ecc85f411d886a155c0c4861d072a0bc4371845b03f2073c6bf81b712ca170408e82650ca61eac254920d085d06260d885bd0aae10d40fc845b0c3a0e5417886e3060206dc0c485e1085e0ea4132c6f904ca1e1a180c435039f07e400c84cc836310d40fc80190c1a13340c4d2750df21bd40fc845b0c3a1b8c6bf811709d61da4329871b0fc90536178801903120c040d8814d035a073c67d85410dea117467441cf839e00649f28a1a829b0c040d8814d003206b453441b1860206240d8835f035a150c2a582f108da33921afc1b1060205340c482f108da06b4533853f14b506c618081b103120d7c9f281232ba22eea1afc3010362025c0d68b9686030bc40c4846d0362025c0a6801906020d7c2a3853d172233b49f28c9c86bf05340d880190602003c4fa43018a92151453141b1829a00640d8853b14a615241e741b1803206240a681ad0dea0bc46628a4f08ba06c20a6c01906be0c040a681ad198905361af8189072a0bc40a6430185e20e540c4835f0602053604b8019086a05340ff430183120e5417880190a760c0408a836108aa10d229dc18905e211b637a845d8dc6006439d86c70ede30943d28b7a86bf062421a835f0a761154178839506c20454256435f835a006437184350dea1be450d82518e3a11720c4c7210e3e06b436a86e30e361be439587870dc60064612841b14361e5c0de830104a217243cf874f0311073e00c8b95198a025e04b84030869065e1f3835e812f10d412b893907fa00644a681970fa21f3c4a6820d156a32cc65785b30f16557c04b8c2d178206bc1b6846d111e224c09688232bd2073c653807d1236) (q (ReplayFast.packedGroup 6 0x1d444198b2b1ace33fa045c1cf001e047459083690dca06f429988092b0a07040ca80b90fc614c42ca91370032185c04590c313f2108c4ea816712ea181c96a8caa839f56140e783d883b70c5c72341c1801e07040f48b22839f073c24f81db256a49a496181bd023a07840f141f9801e2c7c59041e3801e123c5488b5907f62d2c5948405169d078695a9269001e08c41ac89f905ca003c5a78b4b2b1e151c86a41db839e163c8ad81bd2b0a4a3411981d987fa0f620e7c5310bbe4b4c0d241c1888a111c17941bd834a4b4c2ef92b5258608b493485c51266003c08e958516be27e45908a91169e111c0de91370a622d2cac7859d00f2151c6d6809d1d7906f69348b4f258608b4548893313f24ad410f81bd1696563c03c8547079906f6363849f09fe54120d2d58507b1067e1ce893e832f01ec6b6411d8e42047409541818606093a090c39d0801047608a8339024204740c286db0e42060433a9380830b00647a6837d2766013c53e418197de1bfc39c4177a4d21ce439d81758db619d437f411d8246045404f811c829b08cc3b1939e823b240c19c812306960d3c08a872104961ce408e82330df210743088787029a0e84200414d81de07041fb411d8df210742e381bb07ee0fe408e82990f0e4a5461f938082430ce405a872102421ce444182a082431c8419c810b022a048405a8903056a05340ba86ff0e420ce439c410b8d02042a0bac24b0eee18246e884e10b2a1294340850d0f5201542c2414d84960134a93875f0c121d9424391810ed504ae29a89c90a65045e0898afa822302ac034802a820b017413d868e819f033c49280d281df1644af340cf924a09b2065c6990d9902c6054887a812f1f640b4401d84ae2dda004c0b10012053c37186f9022e007404b93f10eb203bc00c83fd046e0602004c6f5003a025c3a3814f0dc61be408b93f10eb205343c386ed0b7e05dc76b80ef035a002417b82f102ea54f42b780cb0c3a48dc0e184530bee041431940cb829e00641fe80cf046e067c0228340812f025c058c6e30df2045c21a875901de007417b82f1003230941fe83e1144248dc2bb80ca812f02c404b848e81630bc407782f7001200741f086e30df2045c3ac80cf121a01c44a480b1035a146400c812b02220bcc6658cdd168607bc2a294091982024c562412b8032314a088c6e30df2045c3ac801917a20bc407782f7003a0f8437186f9022e1d64067890d129202c40d6851900321a5408881ff184a114440b83fd157d044624786950a32114440b8cc9158615140f281df126232fa067c229037902c600e83e5029e03bc0588401046a053c37186f9022e1d6400c823901de068c0c040b1803208e417d82f1029e02c42ab8d411b2a36ac6d183fd02863992058c6e30df2045c3ac8009003a0f8400c823901de06b437a82f705f60bc405885cb019e076494a81110aa604ac18084cf129212843948f2107ae247c2a48a308223077c2e581110bb6472a067c8ff121a033a088c5cb03be0764261857881631b8c37c8117086a1d64004801d07c2006411c8419082e03bc0d6839505ee0bec17880b1022206942ef8197060225240c2849906da0caa0d2c5c112524abc8e541978dc651341d4878682231704004801d07c203bc37c81ad05ee0bc400c9507092a15e40ef80ca8163006405881a50e7502c600c823901620f5c0c281108163006411c8197016106966c186190255065e1958319052631420c2c01907ae061448f41898e961eba08bc01d081a10d2077c6e301de1e1c08b801c81df03bc00c835a829b10643d740ef8e561be437a86e3032d023e258803b0cca062200ec14d003a00241ca82f7011e03bc2f385e907ce10bc5b88dc0811f023c0a6801d03f20e5417b82fb0dc6156c00089c51a52350c3c3813f0d4a1a7c6e682f528bd03be0a680ef0df21b8c00c8c2507ce1d620c4c4f1084d05ce53a8a4d08f6293a077c14d03f200240a7818901dd023e0a68173003a0bdc1788db71b6a07e4004814f01de023ca4783ed03c606941039228832f1c74abc843482e70bc417b80090df200740a6839520724124371801907ce1d6447c9042829b065c00e82f702e605347db41b18e3a55e20b9c1f903ba10d40fc839505f60bc40a78019047a08dc22f81b1039e05cc10e81db02cd06c6371801904e630920cbc6e3003206c413983fd032e08dc21a81c3039f115c1fb41978362053c37183fd0d5a07e417b82f1032e359448689c5008a10d40d184150c1e16fc30a81c50a4a1e1a0cbc01d072a0bdc17d82f1032e10d20d8c6ad03f20bdc17880190362077c4868bf2836348a40fc419788063ea47d58fa71db21a4c18585fc819f065c0958644803b073c0f080cf003a1ab40fc86f9035a0bc4371851900321e846128a1b04e608d43cf95150b9209bc0d841e1803a1ab43d341cf803a0a4c21a80cf0df21bd4371801905923142068c7a11849033e06784350032095c62840cf829e07e40d689211dae00743568009072a0bdc17d82f100320a4c14480cf20da3bdc4a484f101a1033e149826501de179c2f483e7085e2dc46ff401d83f200241ca82f1029e033c00e81cf03c23b5c12d826501dd078628c81e10766383470590c101de0a440f183251d49078671890e11c660a440778ec703c20c96022806528d248a20e7c1cf019d) (ReplayFast.packedGroup 6 0x1f5c3bc8041254e04c43eb932107d6138c048807782621b3c0078076812338f420f8e7905760ce41678e9680831f1c493850e802f07a410e8219043e067c04880170026030c73a81310032185c0de8041023204a4379869b0ab6060421891ef03121d143594181809a011c0864129858e22641864119802e109421583a512321a6c186404183d2067c10c821f023204c4009801102520cfc0c0877b1132013c95384ed003206946cf8731008106960f480c31cea04c428086ce830307a410c821f023204c4009801102520cfc73a81bd043a067c0488017256a00640c0850f060a12248c041818c121a6c31283a101dd024608c81310026004409492b524d2030c0f48e7509da00640d28181067e234418480130ef62264477804f2b7e02443988d9f07b21b3a048c0410d9e0e4c0078ba30122287c143904e834b1c6cae941818e3649a473a860900321e3413f83f706ba06f40c083bf034a1cc45c98624833f07a410c821f023204c400980110252005c10e8609003208d4127819f0a221bdc11e8882849f08d40f48219043e04640988013002204a400b821d0c120064027824e84b7048449f424f833e142c37b9215047b1cd41ce8992833f067c3df423583d239d40de4119a56a07a408c8edb09c2513409880c30c1249a400c8235002e08f444c88ef009e0e5c257876b0ab648cc3a5874507ba412c36b838f053a42b485085071c8908f6270860900324a8428681d1091246049d7872d17dd08d627086090fae4a9c9904229a68e030c9348205889a2b0a06ac0d5227507a60988c8c839f2d2c0078cbe83571404061d1332772171c0e78233226616448c281e90356030c0078609243e56145a584ad16420dc45b381ff8e0236a20f4c0c3001e073c4fc41ab818644cc2e381aa818707a4114820503fe49a489985c7256a225430181cf0b22182490f958501c2461497b8cbf19a6326461d80790a820dac0614205845207fc93491330b8e4ad40f48895039e182490f9585035a038465f8cd3040a11e436f82528453073c52b41ffa266171c56141e9a266171c54381cf2266171c2c88609243e561400c80e113da2cdc59d918500f215044c3943f1d55073e0e78b410c1244cc2e3926d256a073c93482fd020d073e00c8609243e4ad40e7860924da44cc2e3847d001e2a4412b8b3305560da4aaf8b2083b7150475541cf8b4e460441a41c582c602720ded2690801069628887bf2835063e26984cf00ce5092048c89d012101067548ead1d0a1bf40208e788303100422a84b882eb36ec70e82d11bf505ce66585471981039603792b5011600640ba92c30b8a49a411681a30302167424f8dad01ca07347ca818502e63e4a0c2ccc90a8e32fa072c1a3164e28ec6328c6318c221cc07285471f390606037817525864b4c2ef85dd0b8a185c298821d0f06168a0bac06f256a022c00c8c4b03461dc47228c6b039a3e6a05cc52f0a6a087c49f406f991a022c03792b519b101be03780b901160ff466f406f82ea02e4037808b023a56142478b4119c6332452b8c3b03de3fdc41c88ab030232fc4968bce83030794a8241758dd602e6045823300de047405c80e1251a05362ef95ac817308cc26c80b52a0e551ca828493019d027e2c7928c80df0474037872f0256038405a85df031d01be08e801900de027c05c80b52a0e158c39581ce817302e40e28530817301bc04f80190172158c00989552786127c02785730116033e65f8cc91026295c5e788a5097d02e6395812a813f05d40c2406f81160474a93806f0dca20c444f84a7132a02e2037c09f0496033c023963700de049489e8c02824b45442cc8826819f549c04580b98172295a037c06f258502e60c080d3019e076a04fc11d016a049403592e32c7e541caa382a10cf6092cb1a809f0172032c39c40b98cf6194c3d587ad187d027e2e1876f29e2053426c408b837a022c05c809f0349078600789f8839f063c0e2c5df01c318942da862a8117038404580b5023a182427088e903a24a8205cc1e122b607140e792b523f6038408e808b04963ff405c8157034a4b4c36086bb0e4a177c2f181e90db60a84725872b0f0e14bc2cf81ff0346081e3a887b883ff015c3c083ab02f107a696985e10d82092c35d80e1037a003c00c89550e721b8406587ad03c6123c5a58a9116b2101459441e3801e2d3a0f0c08b023a1b9444f858f03c2056c94641e1823a022c05a81d10f95071608e808b016a07143ec81d10e6507168ad81c505421cf20e2d15b03c2038408e808b016a006412589090566078c946915b00322554ac2861702ae08c41ec92d304e61cec2ee879f0e3214b43a885a30b2e015c0e241e3ab0a13ca0f0c1cf01c2022c08e81e1230602d400c82bb03a23d34324815b09b212420f0c1cf2306038400c915b12aa4ad4abb41cf8116038405a811d049627fc15d81cf02ae4c2a0e7d15b13fe170c00c95052ace1dbc32c805512aa1cac9a640e1823a022c0de81cf0c1213841cb804f01c2453c3c9808b016a06f408e84e11e7e24ec30495850382003c30b91e90b1627541ac8fea81c3054c07087d92889073e045811d037a02d48fb81530173561496183d8811704740e786e50a66065400988090dc214c4253859d0b1e44dca26800f2b0a00641258b4b01161cb439792b522664a3424983d90f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f400781a117f502f609889a317f502a600b877f0c0e084c43c86e3015102264ee800f13b500ae030802a80eb01d452b800f0f9e27d203ac0e314ad01560e18226807f24f40078936805b00dc3fc80cd001e05fc4a3894511b5000601691a905d601344de88591c3a00b4175804d04d619248d48661077e01d448a800110e254c44e0855700aa46045b78e231c0a35dc70d8d5902e2385c1da803f038e3754697403f88de00fc04488df113501d62f785ed085a10a419b8ab0805b00b421d82e8805b00b42ab855d017a56cc03a40bd8d0a583203ac02d017a1f34176402d8aae01548c083af029e0f441df83d3017a0bb403a8001005a003c7118e1716de351c7028d7704ba19bc5e480c902e232e403e88a080eb1a04176826b002617bc2f682e111060cdc214402d8d0209ac016855700aa46041218e1716de351c7028d7704ba11bc5a48b03014a05c403a807d031902f62ee855700aa46042f5851304b5015602a81030d0e0f4cb0640558aae040c98982350f8e01543439635077e02f411e91af048e093400b86c701a108f608187c70aae4c4c2f585dd121508d608187c7020601542ab9313046a249c39e42358aae4c4c2f585dd0fd20bac28840bd85be0a8405e4103847a0f4411e83d3049e040c11a85950b16270417584d502be4eca127c23d049e053c6fd424f820608f40a78b6f04c2091c2ae85950b1613442678831049d098611e814f048e155c2ca858b14ea134470c858d027a3562127c08d0ec1040e2ca858b09a208f41278a7b029e040a12dce1d0aae096c5b78d00849f08f411a814f0aae093c6808e1d04b7351c27a8e16849f08f40a78b6e847b08f42c5859509a1093635e8398847b16542c59637099d08d62f585950bba162c285850d09a2133c41882f884572af40078a8e84531b5437f41d5a14a0754863422383560eb4825421987ba412c0d542178f3a55a210ac68100a209aa103c9112a3d07ce36d86810dfd07a6372884d24220ada0d5c1ab18d5076e05a81d0837b005c9d941ab801e2ca20c4c00f031201020d2c65b040d06860988410833f58e435f4187806a12d2094c1531839044612481108197092c065412388aa56943868429086e0ea432e4119849a1d1c32e40f58c961eb2079c7850b4103060918128804b038c09887b1002e0064012921f07b24ad42ef86c7018212b42039505093a44da060c7b107b2078c1fe853d0f620f641fd800f15222d6459481a3030e3e52012d2b5001e2d2c00b81e30f620f640078b590b8a038c2a38131001e005c23d81a1004a12b4961819f25a608cc54885df09be01e45908447079a087c298859d1b5a0f0c75e40258b5211ec07180250e9e2b3c46981191159009626e8517001e038c4ae895912b616a423d86010b8a151c00c9245161201ec25d85210502229c45480f1004a03e407a80f3017e031c06088bb116a1ae424780db264a13dc56793a10ea61cfc38187050cd2551454841a1801e2ca4071800f0c8613e20cfc5c501c6003c00b92c325a6312c2ef848f0892067c2ce8dad161201ec0f28ebc833f04c4007852f0a621c84a838b2109260dc488b81a721a9046646988b9119a22ec23d8601227e04cc16e40e3801e27e400c8017023217145528ffd0c4a4ad407189cb071217e40078b4f12b62a442478b5516b21374224855505fe2ccc0cf8be30d8e34dc39d91610daa26ec3cb86ff040e1e7c48186ed01a9067e0078b59169e0b9483881ce81c73ff408c85c5154a4ad4007801701c62a442478b59164206bc0cf8b33260607cc5da883922b62ca441182e704562c2448e843323722d2a0cfc0e301161714312801927d60f7c06a40e38f622a940e08ffd002e067c0d0800f169e2a445aa81cf164203f407141a1833e1ec455281c11ffa171431285e30bc24ad4007801703422a445aa8b59164207cc07e8707042e0da459988391076208c4338a0506662ca414d844e83431b1c8ad838b0e761bd439486a316da267a0cfcaa5091d062623d8b5283031a042514147aaee4c4c99584910c921592094c721025504663d883d881c71624af540db8f0e0e1c13040d58bc231f2061c4d919b1005e06181ab002e295a061c0c3035608a40e3860924d2006406a85b901b62d0495a81070306396c92f8c9918d628741ce81af187611544c78dcf127e4dba06dc609035649b45c540d58c1206ac93480d524da2e2206ad269035608a40e3857b10fe2cfa061c1ab0452030c304926901aa036c9368b8c81b72d0c0e3887f0af503560d580170186296200bc0172771010665b800f168d005e00b80d5254e07a473a81310032027403b84ad03b6073a012c2230959005e0f4813124d2030c73a8017035a036c02080e3004a453c175838706ce02fc0de821f043203c430480190c2e4ad431292a70b1601dc0a3880b1176046439986dd025248cc13a953f0c9e10941d187b2825304c4b228729034223441ee81d3095a15040e74119a54e4ad4304872f053e2fbc28584db095a40640e74025a4d2030c0f48e75037a005c0d682190262182400c8617004a4ad431292a70e72292c39e82150b161b741a98c3f0bb1036e976877880834a9c00b81e9043e01040d6850f01234ad48c0404191d2138c0d6926903d239d406d801912aa0c141c3825b057d005e0f48e750262182400c92b5002e) (ReplayFast.packedGroup 6 0x258a093c209002e1b8c00c81751222049c105867f0cba1b6c35f91af252e11d2105c01702ea2444104801904261afc10592b51d9d082e11a8017137e082c00c821904460f7c9f592d2846b005c46a4213802e05d42e286db0dfe1e0ca2141a3982a068a0bac20900320c344ab8213009605d2109c0af002e03b20bac209235a006410c801912ae0c340578175002e171430b873d0f96233c3ca83e3136108262e2886b2a4a52920ecc7d90e71075e09386ff0e1e1c443e040c38836030c56141a188362e2a0cfd15b0e79063e38b8786831b24543fb89568303060475a84b72231060625986ca812f025c39b414f829e07c41bc414f8ad62ba207bc00f06e62c1a061ccdb0b662d042ff83c9091e06bc0f780c3187635142288ff701ee30940e789010baa0ae42a18cd9199212b4242885a8187123c0d78b4103de030c0138331029e4ac447388f1025a20549a592cf095a03c4a728721197e122c43e8bce829f15242a585431992073ca7684ac81872d049db88371056030c66d814f1201030e5a081ef03022d0406282030185060600b8cc8811314f404441739796003c5824103804e3982077c0c50c0a37949d0847b0411035e28e832f1885022630280c5105e14dc0bd88b3107901569af809480831cf46018738804f0e1c02080550e6229ec3408215137a1f340818389011209741fc83fb0e9e1f1c269800d07b608d406b823d21fa3aa43c8802681af1f1c126825281130e1c02087c700aa1cc453d84d3137a1f34081838907a600347598f172216440c00b8a3e80ab02241fc8387008209a402a833b0301022602a833506720cdc19d838700820e2406b82b5246e08cc04440d780aa01041c388770712067c00b95270f8e0f6c081955f10e20fec1e983d9020e075c069c81104dd02263e382470e660604418886b0f120e7404480ef0c6a0fda044c7ff0112034c7388e5f1cde390c3588e3880ab040c1c4838701ae0d1c1a2818f02e601545154173831e035c397838700821f1c0818389031a134c0b9418f81ae1c7c1a2834702060e241c383fd033e096cb0580e1284e4fac1ec833081af035c1c380410e660fe443540d7870e01043e3824702060e2406b8173001a063490f85c32bde178c0d0873303021344952886b0ede09842cf8461067e0e841fb418d8f8e20c40fa4173813a02241098e2a811301dc36780890736003c03e8a1e81bf013448340c784fa281c19e4041833e0634020955f03b20e24081819f0082037c08e955f018e05cc119900882e70e1c1c48103033e010406f811d04ca0cdcaaf80c70c2e070c95292e10bc617bc2fa888919fd031e0078017018d037e020800f04ca067c00b810307120e1c182955f0e5a4d8c09580c7804a2d5c4fd853d16a10106132819f002e040c1c48387018e204406f83051d9a1cc43968755256a4d8c095851d14a23334661813b0a8e09dc02085c3083e154c0c780bd03ca060c55d40dfaabe037c19b833b07120e1c0cf8017018e2044081847102e5037e1c48387033e005c063881102063c3a063c265033e005c0818389070e27b459c80c704da047406f8f0e84db005c182872d26c604ac06f4265833e005c1c4838704ca2044136826f93da031c59c426d87120e1c0cf801704ca2044aaf8025125d099619c838702060c149b1873108ce0d1c3aa8343067e067c19687b704ca003c7778ef90512557c5854265802e0e24aaf817394b2332c0b9853d269a33520fac047013a02542e181f484c316442ce84d12531097600b819e84b7005c2e380d08437003c014821a831b005c0c6425391ea214c71e424f844e2bea126c1d7072508f651f84f11d6639542b08d00846b034c87d8f9513ae442a113c00f043700945854213837a00320eec017001906862ef8d86833f040c006418d87124ecc1c34117822e2f2a0a7c54b0a86152464e8cd329da286a03ac07514b1040e21d838681af08cc44b40d1a51a05849d940b18dc21b5418640a982c24c2a014c3fb00521dfc05485c5002e02c46d6825707f6352c38888dd0b0e561400c861b1ffa2a9496186250bba0fcc0688b41029e040c7aa8f1f01ae11cc397872d22b605843ae82c10609035e42882bf22b6035c57f81668207040c87d907b14020c8418a90a3043643120a7c15b02a65364b1f819e81a3003c06840b184ae02a41fd88dd087a06ac2c395850f1e006430f87b1095621ec363921f0e9e17e40588ffd154a068c1f3814f001e07347cb8f7f0fa624d48e386b70fce0a3c7bd89c31ca9053e0c4814f165e2cf41e38b1b12462c0a0c4ca83151a2a0453f8a87150a03f41b68a5c829f21d40d7848e81630fec014cdb307f600a41fe814e81531b8c05880a8829f06ac00c8089256a08cc0d18c4714e9040e0078a3912ce3c7c07e8188817b3e4c7ca84f11da500a6014800f0efe02f42e28017015236b4ac28019169612b45a7907116b100a605e80172b0a1dfc081814f0b0e00a424781851682334c6648c3b03de34220a7c103017a02a4ac283ff091e33645a08cd3039e2b0c0c185d0820702f40548017202a321c5618c9919b22d040e78ee9199103460d58d4b039a1c0466c8cd3039e48e466440bd8262561443d921f0c5a178483593172bea1c5c38880bd04a608ca05ec1310c5a362c363801918960ffc0ee81e50356134c4be86830232)) (q (ReplayFast.packedGroup 6 0x247ad8701005a441cae8813b0a3a294400789f2808b002416c90a9065200b40138527220d0086004905512ae0c14004824b1eb63c4c3809107026e14740108eaf008a4434047805f21fd024e0928a1080bf0024024802d1c3a387ca35812514220a24013908111d61324a89404580120084757802d1eb63c4c8838137007e14741258039014608fc3808aa92102017c1978101100a200c8b787dd0ff2024c87f850f09e2299c24180cd024a05fc0228f9881270374a24402180123d6c883851d1e2604dc3808093221a025c01084ab0319025e0048f5b1e26441c09b802d21fe143c51f84f122a2299a010c009220e387470f8021050e420419a8db107da0fbc00880dd09820a7a010c0091eb61474380802d0041024e333868d052a12dc54a406980124a34006403b90420b7a01ac677023100b600481dd012e00ec757809321fe00b488384b3006a432c0138db109a601a40aa8f1309e232d40078b4480d3002404b802d006a432c013948f22260a0c3288093007636c4269910d1d5e43fc88384b302623d6c62a851d011e31047898329156242a201ac00900763abc04990ff005a00d42378097049204c41b380691eb6059c02d80b11b620c2439c8357069a43d4854830d08d6090c053882107021d84436816f0fb902c60048eaf00b60d9c87f9107096600d488684d30e6e0a5ca47903506120d5c1a6871f0fda43d48548bdf1002029c136844901fd01a600483670076025c4a8873704d202c2016c009012e01a47ad8059002200ec757809321fe00d40ee8131220e12cc01690cb02ce05ac006873d01ba3ff430f822f2856233c7cc80d7052241541f395210bf64eb487a9115077e11ac2b0842529fa325206bc0830cae1fd43f988cb10de153c07e837e816f002414b8291221a208482a402d8012456c01d8eaf012643fc88384b3012e01a47ad805908de0774098800d01ba3ff430f942b119e3e6478984f1014634042a88e8d118e231431b817d0059024e004803b1d5e025c0ee8131012602dc88680d7004e456c373815520aa3d6c8838033052a199c02d84b701061fd447086b50d16233c14140d78e7a02de0ee8093009e19e405b4093801200ec04b81dd0126443433c80b1004e36c400880b781ba2472058c009058e103c0b3409380121ab404b80931eb6254439b915b0f8e22141824093801200ec7579107096e3c4c0178097026203c402d816722b61f1c82a8305052a199c4308083152e444a01dc009012e077409880650076009c0b1815f22b605640408db10506002c7898f5b2226443488386470a3a214c18287bd0f46288404790ff092a2474049825280770024058809700ca09240ee8131220e1cdc34f943b1b6243fc1378f1312ae0b1c278803b008e042c41896370692103c157865d08960ebc1cf8f5b0e7e05bc18390e48163002404b8065291e0d3412082c6812f002484080b11d5e090400481dd210202c4757809721fe50ec05b910d21960a34349813112ae1f1c6eb8274816f00240ee908101623abc04b90ff0012058c00680dd1629025e004908101623abc05b8265001244340588eaf03ba432c14680d71eb605440ab8f13058e025c883825109e2003c5e240d780120a3433286930c72215c47086b50962441a05bc009210202c475781dd026203dc82a80b721960c344ab828502a23d6c47e83150722096205bc009220e02c475781dd004e058c0af81590e5e3c4c0068f5b222613c405b80d681ef002484080b11d5e077407b82411e2503de0049637220e13c406e8d010012270c1e88961222902c6004813101620a2c143828f21964154886915b13820b043e3800d1e26441c88a90ff0c3e13c43378e8c8163002407b80b10956061c87f818d0e2a44320c6c1dd01ba47ea0c3c0090966441a07bc009006a00cc01890ff20aa3e6434395428163002402e813101061fd447080b1221a061c3f3844321fe4154331897d07a64452058c0090262017404187f310de1fd446581dd220e003430f855101622e8433d90ff09e23c4c47a89c1275a432c854830b06fd037600480f68163002406e80b101ef4ad400640dd80121b1c006821b178502c600490550262017404187ef10861fb48d980f70162037432f946281ef002439791130d2e09e206ec00920aa04c402e80830fde210c0ee89570162037412c891d21fd02c6004813100ba020c3f9886f21960c344ab8105222602c40c6880926e60c2407b838284f7002480642759eb6055c806426f80120902136c30f04d9094e26c825284db0e0ca36903484d3054c806426582c6403212ec00905160a5c12dd081081e4432129c0090559093600482c712ae1ce439e87d91062059a0f9c01703e508f60078a5683bb00240ee42358012156c31e824b0db61972112c15f13821f1c2694223801222420d2c1a502060584961821380120032105c0091f75069639c800910420c3405786bb0d821e5405880cb057a06940d0c009024e0032089d6370e79030e07e91288013030c00483bd0187095c21a402b808602ac015401982be040a004c94100120ddc0898224801300645e8800f00320ff411b85190876002410581a1018631440f780750716327403e940919b5082e1fe851a824f049c0818127004e06ac0148aa5256a3054104c48f0792009466c8c3b1682147c56141758f32) (q (ReplayFast.packedGroup 6 0x247ca4095801210aa049c0090851023e0048eb281070024863408180123c3a03ac0091c7901ce004905080d30024755406580123e5a02fc0091efd01760048f0080b7002474b405980123ce202ac0090859011600490a0807f0024852403d8012429a01dc0091d1d00e600482e31e1d00de0b0820a8067002413b402f8a0e08ea016c1e114ad008600480e8803f134c0e7400d94160f5457d400b84664c2c04e400786e22d9a001c007000600b40f04007800600b452b40038012084c00190cb220e050c789813d1eb605147578017289d000e004800322260084757872f221a00240178f5b00c2001c84086930016000c889834700be007c789802d201a069c05990f50066415418280390cce4afc4ca884b11c2002401686b5001a12ac1e5809c8067002416b90a9063e1902005c0090006444c00f8f13000e4204016800b20aa1cbc0ee9107001a03740a093131d5e40340f281f4805f002400f803b1e250086004801f1e260504883401f8012000c889872f0012007c757802d00d2415413d800322262b24854800721024434010802b83ba4eca010c009051e1f8442091b3122623dc3a08f5a803f09ec004800d008600b459581e50786006c8ff921e80170024001911305121cbc88640078012000c88980811d5e1a94883813b1ebe3d6a001c5cf00be0024883800b005a000c7898007003e05040108eae803f007c0168096800f00240018f13220e007c0058701005a3d6c051851d026e001c757805b1ad642a416b90cb063a2b544038ab2800f091c023809280070024883801f00160bac16f90cb2152000c7ad813d28ed000e004800b05d60b7c38080031d5e00ac39b40038012002c17590cb05be42a418886d1220e013400f8145008a4e5c1bf8003000e21b443487f122fa1ed404182a3210212dc1aa8111221a53f41cf85fa80430184019401f8012002c00f802f007a3c4c0108f5b006e00ee09b9106806f0024016801f020600847ad800b05ae00dc854402f8012007c005805f005e0b5c854402f8012002c00f80211eb600bc7578f13026600b401bc329004e0f5a017c02d00d1007e00480211eb6002c01690cb003e00bc757805b02720a5c05b803f221a0b7c42e867b2a8642a41df8f990486029c90390e50062023a017c0090016007c02690cb00423d6c1238701005a00bc5fb9081051a443401d8055220e0494519402f8016007c01687ff001207ac016800b003e0134a3590cb00421c0470e8e1f215200bc886828d210205b4475402f8012077c7cc81eb005a002c00f804d28d6548488a80211eb6387470f867b104202b40cd92072512253c42f90ff095615b200fc009001600bc757804700423d6c8658f13026a00b400f805d0872550c1d783bf1f32439411e8171048a00dc09a803f0146475c3fd88190fba062c02c81c701290176004800b00423d6c8658f13026a00bc757801f005a19ec88691e321020194019c4fd2019007e00489c31e26432c016885310e21f1c1b988d905a629d400f80d2805f00240108f5b21963c4c09a82c7063a002c380802d00b60a5c145802f221a420433d869f07ce593caa1803306e61ea43e28074806700247cc80211eb63c4c051800b048e1c0401683d712060abc32e83e1001243d4016803f21ca09140b888db100603fc10680c70f924742010c009001600cc757805d0042432c12e82c68043002400580331d5e0174789802d004201cc902908102060b5c85486d1014a0c8c152886511c602c48f290f4816300242824073801200cc757800b00ba3c4c017802d221a0a3c840833f0a2a3d7c1f383e12152191c87a90e5084a53f412186d1014a550c1938a2d0552260c7cc8073011f27dc42f405d801200b402e90cb00d3040c175405d80120134055802d1c3a387c14b828b221a420433d85fb02221a7caa183ef07da06fc1fd86c909821c8c073402b8012002c01680472a66091c01581b500c202642e587011c3a387c33d85fb098a132c9d281930b464ff439186df29ea57fc3a4865c807b00641754033801600b402380b12a65008600486970d1a0172005c00900424154380802d220e00cc75780610016023c51e806902063e64886803d0cce1a3495f884b11c21ad425584b10132012487f408f801200840198eaf011e255a058c00915c1023e0048ae1098d002e00490550016432c1868293050a096a005c00920aa00b470e8e1f147a01a488682892102092419f8f5f00161aa41f383e104e21dd40f58305013a139c2f2963e80d3002401680612cb2023c1828043165601a2047c00900c200b405a8339103a551c006934d00ff312c04e405da21a481484040338012415403f80330012441c88686671de900ce004807f011e432c883802120aa48148408287006602c4854403380120a1c01987b500ba21040e3946304aa19c41d791fd222902c60049107005a0b647898141012f2414505407f8012023c02f90ca80bb0c8c6ec88550fe61b4402e808500fe150456c408f8e020d9c39b800900420d9c186808f081e4202047c00906ce255c82a8291220e05140198105095612cc87f8679009e037424b4045805a0f5a010c5cf0012441c004805f1eb6008416c90a9240e219447183290da20114757851d0da64434013870b1b921a5c840405f805a040a022c00900423d6c01680452766) (ReplayFast.packedGroup 6 0x189404981572cb1024e312858f01260304ad180e08127010c39586250b1e14bc2f985f125c6171c00b934d256a55dc095867501ae05ac04a8093273605cc1d380d9008619d4312858f25c605cc95a83a727361cac00b934d2aee04ac49987b301ca0f0402b40d981c21e0402b83c10b2d035e021872b0c4a163c29785f10b16561430b894b01b224cc01780430e564d340e78017256a55dc398958500be035c022831100fd036630b80430c4a162c395858f0a5e17c44a5934d039e005c95a95770e625614016805f00fe03640a28e868087005c0219505039e4ad4abb800882bb4a34315858f176105362c9821d251901962a38064822f0ea402a4113823a4e6a021c1170226010c00b86f9037a057494680ed0b1e13a208bc017029a064437c92b526ea045c04e419384521cea0c8c191002e08a40a68192832305340c8819382061cea0c8c67d0d020642011c6db0576076c0098023104d05360a686810cfa1be40c8812b02b21cea0c8c72d024a04dc0c388c90f222f4c100414dab0a053453d873b0daa064407bc0f707b1064639d871912663ff44e582470cba4ad4038958502964b4c2f080f5087105ce00b86ff0541053695a801712663ff44e580712b0a05340ab8163025631540d381250daa022c37f814b04e617143cf875102a308240d5414d92663ff44e592b52b0a4b0c946862b0b1e177c297872d024a022c0a5c10700fe123c1e484511682072c56141138226048e0a8815d251a053431541138226045e0f286ea82274ad400b9375204101fe61d802518b5012695a80170e7a1ccc024868926ea01fc05b815f110101fe087807f00dd043e013915b1ffa2bfc0ca4049a56a005c96a8049261639cc89e404b8c8e192439492b5002e012c344804f0926127c2e1913d289e53c2025c6470c921ca495a80170e5e1b0436180b104c602bc08781f50096447c7fe942b0506026c010410f815e4ad400b8113021e04847fe93c28227005c025911f1ffa3942087c1211ffa07b4037401f8012007a07bc02500520f22053c2310425025e30f8212800f001c1c6921e80f74c2c109401da56a56145a08007039e00745c584ad005a005c0a580971a0222c403d8262812f00b400b809719910076ac28017168200a400381cf1ffa22540538b81170603dc0f8801c814f3ff400b81ef014e332407bcffd01a6060c56140d388f614e42d48e4d0b5a03248ad40a7ab0a005c66191f91575025e062853708f622cc89f406da51a06742c8862b0e02228a003c2132b0a005c0038029039e337c66484ad256a33640ff819c800f084c0e7800f1b7227e4232800f2b0a557c6d48b79095a2c843808007152101ae087875e80cb060c077405f8106016c25980f6801b03fc27a80748017077400586bb0d821b1c04b80270dc600340b681250e561b6c18987970cba084c30b85c5023a4b4c2f08799265a085c2cf84a90fb601ac1ef8362801b002c04b802700ca084c36392b5022601b400781ab001a0ff40e6400d81a6029c14882850146017c1fe800c8227250c0d1911e80db003c36380bf03562f0c5e2806d256a221c5e4406d8c0a003c0b981170a8a16bc32b862103de505a032c06d00ca079c036824e80cb2d04005811300ca078a089c6c7169501960058b410d8e01944408197005901960368131047a01b420d400d80865862005c1a1042608ec37c86e304e6025c013806d0b8a1e7c3a7800b02622a947fe80ad0e764b4c95a859701a6029c032871b0bc608f4149812317922bec2848a98801708ec37c86e304e617143cf960d004e4e0430b809700da002c95a8ecf0ca618ec0c88c4b0019002e11d86e304e617143cf809700da4ad437c960d0e9e009c9c08617035a1bb4767874502260644305800b0086070c230873b29260492089c02d001a089c12781c717922a645e283b9177902b603681ab02624ad411e81cc812f084c04b80270226025c0d08027015a08fc0c9873c801b005c32b8227001908fe04b81a10dc60abc3cb86c1047502b62e280970342009c0c6890305be25fc056423b804e1cf20c6c18d03261e7a04bc1a10df2037421c821303420be40138097182a02b6086802c812f54d40288213034206b498995ef05f2009c03681ab021a08ec11e81cd012e02f42bf80ac847b038c1e4423b80d203fc0518075039a13c40f1406d8052084a01cc03900050026004806c8437002418d421980121d6a0eac00903a902f600480bc83eb002410c41eb8012367a0f0c0091a9d048e00481228173002405c41478012051a06dc00901b5035600480d483bf00243dd41c7801223b20dfc0090de106d60048cfe834f00242ac40878012021a0cdc0090811036600480d8821b00240864191801206420c9c00910b9063600483ba831700241fa4187801231ea0bfc009058d05f60048c0c82e300247a0416f801221120b6c00912ad05ae00495a4827b0024a69413b801241c209cc0091a9104de0049434826b0024393413380124faa092c0090d7d0466004922a82230024384410b80123c42082c0091e19040600490ee81ff002475440fd8012428a07bc009218903c6004907a81d3002478a40d7801243da069c0091ef503360049056818f002482740b780120c12059c0091cf102c6004830c815b00247c940a780123e1a052c0091f21028e0048e54812f)))) (q (q (ReplayFast.packedGroup 6 0x62c0da8013096e12c424980fe8097002408e8037004600040b68713026a02bc01a852d0b3e01040e78719256a022c12580170c4a17842f185f9009600b4072806f223e07b497089d103ea1d44026404b8046002408e8037000205b44048713026a02fc253859f0116092c49987611ffa012c2d883a3087a05e40bd848f168218bc561404b8b2e56f201ac0010046014c0b680350c4a4a342ef931a806b008c000805302da005c004811d2b0a00dc38c80a111920ac488f806f01ca1c4c30b8625251a1cf42ee85df0a62053410f85a30232123401a804b0195014e02980370012232402092b50116005c8ad80ce80a700dc00488c9023a561438c80a10562010495a808b0002005c99c8053028e07d4016806f189601dc0c281d2808300dc95a80010046005c24f85c32ace53c426b804f02d900de004811d049600dc037804100ae073c4ff849f0b8623fc8a891570ede58fc1d480b880af002402092b525a6022c01b806f0c52041c0168017008501360838043968233240328ac28083177c9998009006e4ad40458023002e1ccc8fd80ce806f008c01b85df0a660bbc01b85df0df500de0118009023a000401b86e522b61ce201bc52f0a66163c313815b02a605b2004d2b50002008c05b801700124cac027849f0c250026ab38001004602dc05880170012033c01b915a8013561407b4001802e00043039313009a073c02b8009005a098cb128b4f001e033a004c057009a010c011800902fe1cf439c804112fe19ec0ba80ca801300042ef8057009a073c00b8607262601ac0ad80090a6501ae02b804d039e005c000860726260574004c72f0011015e00085df00d614c4253805680d7018402bc047009a026c7fe8098809b010c00b80010c0e4c4c2ef8023093e170c96d95672666133c03080470e5e58dc946817f0ef224ec0fd86d88087005c00086072626177c02192db289e559a021c0010bbe005c026804326f6046c08a80e68087010c02b815302aa4b0c011804080af010c0008017275a177c298858f00ae03448ad40578002177c2998ffd0a62167c2c78713126604c4a2686070bc617842ee82470046561430b873d0cf6197408b8469005e015c0d58597047a07340524057848e19ec02b865c8087005c9d6804d2766039c17580ab0085015e07a894e808700042ef85310b3a167c2c785330e2651342f085dd048e008c39e867b0cba010c07a818c808719ec30b894e8003005c0008087008601349fd40438086008c39980870002008c070811f00ae05fc315921f1896025202bc017000214ac38c8713010e015c30b893b00d60392043c0570086008c0cf406b848e0a9c31f875f0ed1015e000801700d6042402b804d01d9015e03580010086008c02b81590f8e541400481ce80d7008c0218001002e037c08180578e6e1f640bf40018086008c39e80870002456c91b80e08003040c043802700ae005c90f9183039e0004021861700d6011c004406b848e09ac133864903fa113c2f9806a80af17c402b40878086005c043921f039e460c05682eb037a057c00440ad802e021c90f9183039e000401380430046561430b80ad03d2086431581031266058c234802f030102b600b8087243e460c021915b039e18942e3809d0011021e02180230e79010e021921f0cf64b4c62a86c880af4b442984043a43e4b4c601862b010e015c90f804325a601bc072811f043e02b42f886e5206e18fc2d8819a815b19eca2686c8810f021c02b921f004605fc31586250b8e02560e2802d039e561400b82632c4a341c0128cc8810f008c4e0873880af008c39c815b0c55010e01180272619008e021872b0256008c08a815d00ae087c07080430e56177c0ae812b00ae087c0118115046651349a686750d920ffc06b405580b602cc161803a8047008c02b80430e560574095821f269a19d430b80551ffa171c0dd80e10bba253a02ac0430e56057402b95850256087c02a92b502a10156011805700861cac0ae812b043e5614234934d256a19d4398839d010e4b8c29785f10be601543b9817318de0fc4049c02104c5021e021872b00464d3433a86170b1e167c2ca894e8047015c021872b02ba04ac10f958508d24b4c2ef85e10bc604f40438023089d021e35d81270f32258c3c3405780861cac9a681cf002e4ad4abb87312b0a024c2ef944d0a5e129c04a80c101b204a40898057010e098c141810d005a24cc056802f0149044e06c80430e56057404986230bbe137ca8d8232810f010c95a81290ee21cac09587312b0a015c72583d900fe391484c40578dc60304049809500861cac2ef852f094e51342f18017269a4ad4abb812b0cea05c409986ff022605cc05a8057010d04a602186750126177ca26872b269a0fec364410d80be00841ba82f90219036604980430e56177ca26934d0cea03641ff86c881b3024c7fe8095018207b42ef80d7a89a010c395934d025619d439886c9024e002c0b78f3e8183024c2ef944d00861cac9a6812b256a19d439886c90182049c0d1859702de002c6258f3e8183010c39880170e5604ac0ae8129034e177c01183d10249008e021872b0a5e1674a26812b0cea047436d87510db658fc01187b9041d0256021872b0256005ca27815d02ae177c29784a7269a1cc404c809d008e312c03781248127010c395815d0256) (q (ReplayFast.packedGroup 6 0x4b540178469008a040414e86aa8007084c131802722b61e2c428800d02c6057c31580130bc25574830872f0076000a002c005045e084a002d15b000a0064006400580220014019915a80274c2c9618049039d0046008802722b6076c9cd81650012084a008c00522b600440aa82228023456c0138011246e070c4464011800a082c8ad4005a2b61f1c00a8011137a27049d68225000a073a008d15b002205640064011802229ec0b24011848e456c0b28853008e20c432480130082012c0088edc8027456c3e3802700360aec0068003011a00ec01e82190962073a008c59f0b261f1c41884ce801b008400680110026270400f401380220084009872f003d004e008801f0042040c011800d0042058401380131562192432881a500f61b22011c013004600340088021000607ac1658213007e073c2e192a701a1008e0068011004202cc06380cd0026000c0138073104a12cc1098059039e02a40008690801b01340098139016e000c0108027001a0044287801f036a1cbc01582130002098c95a81031ffa008c0e786c726161b0c90f85c304c2056c2ee84d111f607842cf807f104a245c19780f0802700440098020809b004401080130022007c109804d0042009c40681030022143c33d826b00a204c4566800d07b600041318ffd0046073c363962304c2123cabc8205009e341c68080e310fe2ce2027c0bd08c60f640c18b40804701f4011822b027612b2026c021001a0044001803d020604c4001866b043213bc109861f1d1900f608282cd01f900ee01e82cd0215004e398801e801b008400687310025003603a800305aa02cc008800d01fe084c1ed80130cf609ac28780511a02028c2b082c1011d004e00f80118042040c10992b5004200440ee803b009a098c11887c7016e009c027821b0cf253bc8fd93a900261b1c15d82b70caa04840fa404f8f7a19b448e404d8f8e02dc0ee816509b202d498581468077013c0b0930b09b2124a015c0e905aa0332008c021004e0774398804d01ba55dcadb80110426170c8f68282804300ec029802101ba46ba010c03b003e20841098053003e005c33a8021039e24ac02f805502fa00fc25982c3018d008601d82130056014c00f92b5002e23547fe883f0e5619d430b8d5b2b7e57bc2e1930b046a134437f820702a6098c2cf86db03ea008448b83df06c100ae015803a80a71ce401d805301620dec049405380761f1c410801e807f03f4259803e807700ec0bf805303b2059a01dc1dd00b6015c092868100a6069c4888213256a3ff45d0803b039e1b1c6ad876d042a075c0ef84e48077075402f805d096601d4162803a80bb041416280fc80b7015c09286810326007c02b81250a06084c02d809080af015c02981670fb21cea02dd21f0425015e33a86db03ba1bfa029c02d00a6015c041814100b9015e0a2813f0101014e02d8069028601d2026c263003e086c10980171741012e0db804080931abc1004037a54e33245a08b8b17fa00da020c1b900c500de00084ac80472a2c0078ab880130004004858f00ce4a340b18041006e008c2ba84c50e79010600080291a7a1cec487840a804700242c786250bc61784946822f1ffa4ad42ce80710496000410080371a7a1f0c21e840107be214423b818f23a21d3c0118041001e12b424780eb16410106007818880470804083814f0b562b0c011856716762ba40618b128047233446b812d0fd649fc0e4818315d1002600480232736057c39c402380120104961930b0dd6008c39c873322b62bfca7b82ba80471bac985802315fe0742011c6db00020b6c0b48061016a008cb1f40418012092c0b1823100824b4c48781770bc21ce439d86db04e61aec3c38aff0f321d341d482be8083002401bc22f0462058c098807104964ad439c873b0db619d401b81b10eb20afc57f83851f7d00de0a580358402000400780e308fa07045ab8a9324f22c8a004c017001200d40b180370052080495a8041049a1cac0f98207026e1e440c34041806e00d411881630012095c38b86e10002005c05d824b057e006c02087590cba1c74079862307d2012a020c6f911ca3b740b64037806a1b84000872900820afc00986990c8e08bc1188071002e4ad448e80370c46133c57f404180021b843508035045e08c4038801701760104024842107d2012c311854c8097185c2204049845e08c40388617006e17743119569023100de95a803680834ad42f08037a5a60f640a5403580120004985810f02d2018405a893b00474ec409740098dc200049cd80af156244b452582570e5100060118001001200d4016803722b6048c0b64037806a00b40118001001200dc08e801711fa1b940b6889f02c6027a01bc0b102be02da01ac035039e04c400480010046005c02080b700de312c01b40418b86127c9fe825e806f00d40e781310012000401180172cc64f0c0b680370e5e4d3201bc0230002005c00492b5006a073c2e1849f099e4dd43418048806b12ac09880090002008c00b8035110202dc625806e806b12ac098809c801301040e792b50012022c0008023002e00d42c785a50b8a171c029810702da02fc026802d1266123c5a08cc91586204c0f78ee4806b010401b92b50012047404580010046005c01a84a700962b24397805722b600b4131948f030a160a02bc1cf037e) (ReplayFast.packedGroup 4 0x7c461d8c99004e071c9d980388027060c009802c803300340078cd9030622dc009c82300250056006800f012e336c00b8cc9000212b429e80c50502010c42780ee80130034007809719b6005c6648001095a00b429e80c50d2a0804314921f1586073c2dc807900ca222c66c84791cfe05ec00484bd115e1fac009c1a904c500262dd80790a7a13743568009117e203c45b932509f615f43808766800f084c006800f000e0072008c00d091e003c56192b5131e3362003c007005a003400786e30006005c7fe9623252e3324561848f19b2263c60d80c9087a23943ac4007801a003c0038037001a003c00e400d9682004c006809716b600a40008017261608042568b4f039e13640368b58801b003401680a7002100365a0800d0792005409880250471005600a8010801b0044006848f002b08b4109400d8022029c106823904ae2ccc0088b410002005c256800d169d004e1e48025042500461098b4101ee557c0038b21091e0834119823715222d0418481f9026206bc5a080e30792095c0fb8b32801b13747fe85c7005a14f407c86c510762304ab6852309361c0420989ae8013208c42392fb039100161b783648007000c1098ffd000a4ad400b802722b604c4006807102c6002498592c30c5600d403f801102660f7c06a4011801a))) (q (ReplayFast.packedGroup 3 0xe00383c9001a003c3718201012e336c0008017095a332400480031ffa2b0c95a8cd90306004c24781ef1cb6497c0698c990356073c008921f017e03242f188e5002a2f8c48180db074a044200ac009001a003c04b8cdb000e000425692b519b20f247fe8ac30306004c24785b71875004e95a8cd9002e332411096231876207c0e74009805a0024006800f012e336c00b8cc9018a00042568201091e07bc29b80891052233466c820324962b0c1fc81aa80130034007809719b6001c00b8cc9000212b4016853d018a137434a83c9001217843038cd9002a073c985822d1586006427d86e9002620b445f82032782) (q (ReplayFast.packedGroup 2 0x22f446188b5102a405c23c8009039e204c303862924e22b0a004c1492bdd00160038213001a003c0088005005a3ff400492b5041231aa002c00d001e004461d848f03de000c3c782130c3e001c3ea89350fe2005c6648001095a0f2441788b1042200140cc8031036606bc04240118006002e005800987f6) (ReplayFast.packedGroup 1 0x3000e0f24006800f0426000425680050012002c61d4009801e005c6648aa5005a14f406280fb2782)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36721 : (runProg 6 (evenMask 217) (s36721,get4 s36721 0) p36721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h91 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7350 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4773,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R Z5429 u62 62) u126 126),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u45 Z2334 45),Z6476,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3570,(R Z7535 u30 30),Z163⟩,⟨(R u91 Z982 91),(R (R Z4905 u78 78) u84 84),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1755,(R (R Z5636 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z323,Z3799,(R Z7779 u30 30),Z323⟩,⟨Z1144,(R (R Z5081 u78 78) u84 84),Z1144,Z1144⟩,⟨Z1979,(R (R Z5826 u62 62) u126 126),Z1979,Z1979⟩,⟨Z2787,(R Z6973 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z471,Z4339,Z471,Z471⟩,⟨(R Z1225 u56 56),(R Z5269 u96 96),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2216 43),Z6222,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3033 107),(R Z7218 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,(R Z7381 u16 16),(R u65 Z27 65)⟩,⟨Z772,(R Z4803 u96 96),Z772,Z772⟩,⟨Z1506,Z5515,Z1506,Z1506⟩,⟨(R Z2457 u16 16),(R Z6590 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3637,(R Z7597 u30 30),Z194⟩,⟨Z1063,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1063,Z1063⟩,⟨(R u107 Z1818 107),Z5729,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),(R Z6830 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z345,Z3849,Z345,Z345⟩,⟨Z1160,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨Z2018,(R (R Z5868 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u120 Z2823 120),(R Z7054 u16 16),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4572 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1284 91),Z5311,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u107 Z2240 107),(R Z6264 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,(R Z7278 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7425 u30 30),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4836 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,Z5552,Z1575,Z1575⟩,⟨(R u49 Z2500 49),(R Z6725 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z260,Z3684,Z7638,Z260⟩,⟨Z1095,(R Z5018 u96 96),Z1095,Z1095⟩,⟨Z1866,(R Z5760 u96 96),Z1866,Z1866⟩,⟨(R u120 Z2665 120),(R Z6870 u104 104),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z366,(R (R Z4044 u62 62) u126 126),Z366,Z366⟩,⟨Z1181,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z1181,Z1181⟩,⟨Z2056,(R Z6038 u16 16),Z2056,Z2056⟩,⟨(R u49 Z2902 49),Z7092,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4688 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1336 92),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2272 107),Z6320,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3258 u128 128),(R Z7308 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,Z7484,(R u65 Z115 65)⟩,⟨Z927,Z4873,Z927,Z927⟩,⟨(R u91 Z1615 91),(R Z5608 u96 96),(R u91 Z1615 91),(R u91 Z1615 91)⟩,⟨(R u49 Z2523 49),(R Z6766 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3735,Z7680,Z289⟩,⟨Z1128,Z5055,Z1128,Z1128⟩,⟨(R u109 Z1918 109),(R Z5787 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z393,Z4200,Z393,Z393⟩,⟨Z1198,(R Z5197 u84 84),Z1198,Z1198⟩,⟨Z2175,Z6154,Z2175,Z2175⟩,⟨Z2976,(R Z7173 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z606,Z4746,Z606,Z606⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z5390 u84 84),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R u109 Z2316 109),Z6384,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3324,(R Z7328 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R (R (R Z7364 u16 16) u30 30) u104 104),(R u1 Z9 1)⟩,⟨(R Z696 u30 30),(R Z4785 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1490 u30 30),(R (R (R Z5471 u62 62) u96 96) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2357 109),(R Z6510 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z167,Z3606,Z7549,Z167⟩,⟨Z993,(R Z4912 u78 78),Z993,Z993⟩,⟨Z1770,(R (R Z5650 u62 62) u126 126),Z1770,Z1770⟩,⟨Z2574,(R Z6800 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z330,Z3816,(R (R Z7784 u30 30) u104 104),Z330⟩,⟨Z1148,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1148,Z1148⟩,⟨Z1989,(R (R Z5841 u62 62) u126 126),Z1989,Z1989⟩,⟨(R Z2809 u56 56),Z6990,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z478,(R (R Z4414 u62 62) u126 126),Z478,Z478⟩,⟨(R u120 Z1237 120),(R Z5274 u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u43 Z2225 43),(R Z6235 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),Z7230,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R (R Z7386 u16 16) u104 104),(R u65 Z32 65)⟩,⟨Z776,(R (R Z4811 u62 62) u126 126),Z776,Z776⟩,⟨Z1515,Z5537,Z1515,Z1515⟩,⟨(R Z2484 u128 128),Z6622,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3653,(R Z7601 u30 30),(R u1 Z213 1)⟩,⟨Z1068,Z4973,Z1068,Z1068⟩,⟨Z1833,Z5737,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z6849 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z349,Z3866,Z349,Z349⟩,⟨Z1164,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1164,Z1164⟩,⟨Z2035,Z5970,Z2035,Z2035⟩,⟨Z2839,(R (R Z7059 u16 16) u30 30),Z2839,Z2839⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4584 u62 62) u96 96) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1293 91),(R Z5333 u84 84),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2244 43),(R Z6284 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3147 109),(R Z7294 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7431,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4857 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R (R Z5570 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z6739 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3694,(R Z7655 u30 30),Z267⟩,⟨Z1101,Z5024,Z1101,Z1101⟩,⟨Z1878,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1878,Z1878⟩,⟨(R Z2678 u84 84),(R Z6885 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4084 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1185,(R Z5159 u78 78),Z1185,Z1185⟩,⟨Z2064,(R Z6068 u30 30),Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z7109 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4708,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1342,(R (R Z5376 u84 84) u96 96),Z1342,Z1342⟩,⟨(R u107 Z2276 107),Z6332,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3263,(R Z7313 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R Z7503 u30 30),(R u65 Z126 65)⟩,⟨(R Z931 u84 84),Z4878,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1622 u96 96),(R Z5614 u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2527 49),(R Z6771 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,Z3759,Z7716,Z296⟩,⟨Z1132,(R (R Z5063 u78 78) u96 96),Z1132,Z1132⟩,⟨(R u109 Z1931 109),Z5791,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z6927 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4246 u62 62) u126 126),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1203,Z5224,Z1203,Z1203⟩,⟨Z2197,(R Z6170 u16 16),Z2197,Z2197⟩,⟨Z2988,(R Z7177 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4752 u78 78) u84 84),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 (R u91 Z1392 91) 92),(R Z5398 u84 84),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R u109 Z2321 109),Z6406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R (R Z7334 u16 16) u30 30),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7368 u16 16) u30 30),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R Z4792 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1495,Z5482,Z1495,Z1495⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6522,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z178,Z3615,Z7558,Z178⟩,⟨Z1001,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨Z1778,(R Z5709 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2578 49),Z6810,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z3821,(R Z7789 u30 30),Z334⟩,⟨Z1152,(R Z5104 u78 78),Z1152,Z1152⟩,⟨(R Z1993 u104 104),Z5851,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2815 120),(R Z7004 u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z485,Z4468,Z485,Z485⟩,⟨Z1260,Z5280,Z1260,Z1260⟩,⟨(R u107 Z2229 107),(R Z6242 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3063 64),(R Z7257 u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z7399,(R u1 Z37 1)⟩,⟨Z821,Z4818,Z821,Z821⟩,⟨Z1550,(R Z5542 u96 96),Z1550,Z1550⟩,⟨(R u49 Z2491 49),Z6682,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,Z7610,(R u65 Z227 65)⟩,⟨Z1076,Z4990,Z1076,Z1076⟩,⟨Z1849,Z5751,Z1849,Z1849⟩,⟨(R Z2649 u56 56),(R Z6853 u30 30),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1168,(R Z5143 u78 78),Z1168,Z1168⟩,⟨(R Z2044 u104 104),(R Z5996 u30 30),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u120 Z2879 120),(R Z7064 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4616 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1315,(R (R Z5342 u84 84) u96 96),Z1315,Z1315⟩,⟨(R u43 Z2248 43),Z6296,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,(R Z7299 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R (R Z7455 u30 30) u104 104),(R u65 Z69 65)⟩,⟨Z894,(R Z4861 u96 96),Z894,Z894⟩,⟨Z1592,Z5578,Z1592,Z1592⟩,⟨(R u113 Z2511 113),(R Z6748 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z271,Z3710,Z7664,Z271⟩,⟨Z1108,Z5033,Z1108,Z1108⟩,⟨(R Z1885 u104 104),(R Z5771 u96 96),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2694 49),(R Z6901 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z380,(R Z4124 u78 78),Z380,Z380⟩,⟨Z1189,(R Z5171 u78 78),Z1189,Z1189⟩,⟨(R Z2075 u56 56),Z6114,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2956,(R Z7119 u30 30),Z2956,Z2956⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4724 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1347 92),(R (R Z5381 u84 84) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2299 45),Z6350,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3283 64),(R Z7318 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z141,Z3551,Z7507,Z141⟩,⟨Z936,(R (R Z4887 u62 62) u126 126),Z936,Z936⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5619,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6776 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3764,(R (R Z7770 u30 30) u104 104),Z300⟩,⟨Z1136,(R Z5067 u78 78),Z1136,Z1136⟩,⟨Z1956,(R (R Z5805 u62 62) u126 126),Z1956,Z1956⟩,⟨(R (R Z2760 u56 56) u62 62),Z6939,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4276 u84 84) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1209,Z5234,Z1209,Z1209⟩,⟨Z2201,Z6182,Z2201,Z2201⟩,⟨(R Z2995 u126 126),(R (R Z7182 u16 16) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4760 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 Z1397 91),(R Z5409 u84 84),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2325 109),(R Z6426 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R Z7338 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z7375 u16 16),(R u65 Z23 65)⟩,⟨Z752,(R (R (R Z4797 u62 62) u84 84) u126 126),Z752,Z752⟩,⟨Z1499,(R (R Z5501 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6578 u30 30) u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3620,Z7576,(R Z190 u84 84)⟩,⟨(R Z1014 u28 28),(R (R Z4942 u84 84) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1782,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6821,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z341,Z3842,Z7798,Z341⟩,⟨Z1156,(R Z5108 u78 78),Z1156,Z1156⟩,⟨Z2000,(R (R Z5860 u62 62) u126 126),Z2000,Z2000⟩,⟨(R u120 Z2819 120),(R Z7037 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z500,(R (R Z4548 u62 62) u126 126),Z500,Z500⟩,⟨Z1279,(R (R Z5296 u62 62) u126 126),Z1279,Z1279⟩,⟨(R u107 Z2234 107),(R Z6250 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u92 Z3093 92),(R Z7261 u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z7411,(R u1 Z41 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4825,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5548 u96 96),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2495 49),(R Z6715 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,Z7630,(R u65 Z237 65)⟩,⟨Z1090,(R Z5013 u96 96),Z1090,Z1090⟩,⟨Z1858,(R Z5755 u96 96),Z1858,Z1858⟩,⟨(R Z2654 u56 56),Z6858,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z359,(R Z3986 u84 84),Z359,Z359⟩,⟨Z1177,(R (R Z5149 u78 78) u96 96),Z1177,Z1177⟩,⟨Z2050,Z6010,Z2050,Z2050⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z7073 u30 30),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4648,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (R Z5350 u62 62) u84 84) u126 126),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2252 43),Z6306,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3237,(R Z7303 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3512,(R Z7459 u30 30),Z88⟩,⟨Z906,(R Z4867 u96 96),Z906,Z906⟩,⟨(R u91 Z1611 91),Z5585,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2518 113),(R Z6758 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3716,Z7671,Z277⟩,⟨Z1124,(R (R Z5045 u62 62) u126 126),Z1124,Z1124⟩,⟨(R Z1889 u104 104),(R (R (R Z5777 u62 62) u96 96) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6917 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,(R (R (R Z4181 u62 62) u78 78) u126 126),Z385,Z385⟩,⟨Z1193,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6134 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2970,(R Z7140 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4732 u62 62) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1352,(R Z5385 u84 84),Z1352,Z1352⟩,⟨(R u45 Z2312 45),Z6372,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z7324 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R Z7531 u30 30),Z159⟩,⟨(R Z960 u27 27),(R (R Z4901 u62 62) u126 126),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1731,Z5626,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6784 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3774,(R Z7774 u30 30),Z309⟩,⟨Z1140,(R (R Z5074 u78 78) u84 84),Z1140,Z1140⟩,⟨Z1965,(R (R Z5816 u62 62) u126 126),Z1965,Z1965⟩,⟨(R u120 Z2773 120),(R Z6950 u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,(R (R (R Z4308 u62 62) u84 84) u126 126),Z455,Z455⟩,⟨Z1218,Z5262,Z1218,Z1218⟩,⟨Z2205,Z6202,Z2205,Z2205⟩,⟨Z2999,(R Z7186 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 (R u91 Z1442 91) 92),(R Z5416 u84 84),(R u92 (R u91 Z1442 91) 92),(R u92 (R u91 Z1442 91) 92)⟩,⟨Z2329,Z6442,Z2329,Z2329⟩,⟨Z3373,(R (R Z7344 u16 16) u30 30),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z7351 u16 16),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R Z4774 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1466,Z5430,Z1466,Z1466⟩,⟨(R u45 Z2336 45),Z6484,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z164,Z3589,(R Z7536 u30 30),Z164⟩,⟨(R Z985 u84 84),(R Z4907 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,(R (R Z5641 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6794,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z324,Z3800,(R Z7780 u30 30),Z324⟩,⟨Z1145,(R (R Z5082 u78 78) u84 84),Z1145,Z1145⟩,⟨Z1986,(R (R Z5830 u62 62) u126 126),Z1986,Z1986⟩,⟨Z2801,(R Z6976 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z472,Z4379,Z472,Z472⟩,⟨(R Z1226 u56 56),(R Z5270 u96 96),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2218 43),Z6226,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7221 u104 104),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z7383 u16 16) u104 104),(R u65 Z28 65)⟩,⟨Z773,Z4805,Z773,Z773⟩,⟨Z1507,(R (R Z5519 u62 62) u126 126),Z1507,Z1507⟩,⟨Z2474,(R Z6594 u30 30),Z2474,Z2474⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7598 u30 30),(R u1 Z195 1)⟩,⟨Z1064,Z4957,Z1064,Z1064⟩,⟨(R u107 Z1819 107),(R (R Z5730 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z6833 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z346,Z3854,Z346,Z346⟩,⟨Z1161,(R Z5114 u78 78),Z1161,Z1161⟩,⟨Z2020,(R (R Z5872 u62 62) u126 126),Z2020,Z2020⟩,⟨Z2828,(R Z7055 u16 16),Z2828,Z2828⟩⟩,⟨⟨(R Z508 u78 78),(R Z4580 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1286,(R (R Z5312 u62 62) u126 126),Z1286,Z1286⟩,⟨(R u107 Z2241 107),(R (R Z6270 u16 16) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R Z7281 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7426,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4849 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,Z5559,Z1576,Z1576⟩,⟨(R u49 Z2502 49),(R Z6732 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z261,Z3688,(R Z7652 u30 30),Z261⟩,⟨Z1096,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1096,Z1096⟩,⟨Z1867,(R Z5761 u96 96),Z1867,Z1867⟩,⟨(R u120 Z2666 120),(R Z6871 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z369,Z4080,Z369,Z369⟩,⟨Z1182,(R (R Z5156 u78 78) u96 96),Z1182,Z1182⟩,⟨Z2058,Z6042,Z2058,Z2058⟩,⟨(R u113 Z2921 113),Z7095,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4692,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u92 Z1337 92),(R (R Z5373 u84 84) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2273 107),Z6322,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3260 u128 128),(R Z7309 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R Z7492 u30 30),(R u65 Z116 65)⟩,⟨Z928,(R (R Z4874 u62 62) u126 126),Z928,Z928⟩,⟨(R u91 Z1616 91),(R Z5609 u96 96),(R u91 Z1616 91),(R u91 Z1616 91)⟩,⟨(R u49 Z2524 49),(R Z6767 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3741,Z7685,Z292⟩,⟨Z1129,(R (R Z5056 u62 62) u126 126),Z1129,Z1129⟩,⟨(R u109 Z1924 109),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),(R Z6924 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z396,Z4220,Z396,Z396⟩,⟨Z1199,(R (R Z5198 u84 84) u96 96),Z1199,Z1199⟩,⟨Z2176,Z6158,Z2176,Z2176⟩,⟨Z2982,(R Z7174 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u92 Z607 92),Z4748,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R Z5391 u84 84),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z7329 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R Z7365 u16 16) u30 30),(R u1 Z12 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4789 u84 84) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1492,Z5473,Z1492,Z1492⟩,⟨(R u109 Z2360 109),Z6514,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3612,(R Z7552 u104 104),Z172⟩,⟨Z995,(R Z4913 u78 78),Z995,Z995⟩,⟨Z1772,Z5651,Z1772,Z1772⟩,⟨Z2575,Z6801,Z2575,Z2575⟩⟩,⟨⟨Z331,Z3817,(R (R Z7785 u30 30) u104 104),Z331⟩,⟨Z1149,(R (R Z5087 u78 78) u84 84),Z1149,Z1149⟩,⟨(R Z1990 u104 104),(R (R Z5845 u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2810 u56 56),(R Z7001 u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z480,(R (R Z4416 u62 62) u126 126),Z480,Z480⟩,⟨(R u120 Z1243 120),(R (R (R Z5275 u62 62) u96 96) u126 126),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u107 Z2226 107),(R Z6236 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7232 u104 104),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z7388 u16 16),(R u65 Z34 65)⟩,⟨Z808,Z4812,Z808,Z808⟩,⟨Z1516,Z5539,Z1516,Z1516⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6630 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R Z7602 u30 30),(R u65 Z221 65)⟩,⟨Z1070,(R (R Z4977 u62 62) u126 126),Z1070,Z1070⟩,⟨Z1837,(R (R Z5741 u62 62) u126 126),Z1837,Z1837⟩,⟨Z2626,(R (R Z6850 u30 30) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z350,Z3868,Z350,Z350⟩,⟨Z1165,(R Z5126 u78 78),Z1165,Z1165⟩,⟨Z2038,Z5974,Z2038,Z2038⟩,⟨(R u120 Z2867 120),(R Z7060 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z512,(R Z4588 u96 96),Z512,Z512⟩,⟨Z1299,(R Z5335 u84 84),Z1299,Z1299⟩,⟨(R u43 Z2245 43),(R Z6286 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3150 109),(R Z7295 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R Z7435 u30 30),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,Z5571,Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z6740,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3696,(R Z7656 u30 30),Z268⟩,⟨Z1102,Z5026,Z1102,Z1102⟩,⟨Z1879,(R Z5767 u96 96),Z1879,Z1879⟩,⟨Z2681,Z6889,Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4114 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1186,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1186,Z1186⟩,⟨Z2067,Z6102,Z2067,Z2067⟩,⟨(R u113 Z2937 113),Z7110,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4721 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1344 92),(R (R Z5377 u84 84) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2277 107),Z6334,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3270 64),(R (R Z7314 u16 16) u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z7504,(R u65 Z127 65)⟩,⟨(R Z932 u84 84),(R (R Z4881 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u64 Z1634 64),(R (R (R Z5615 u62 62) u96 96) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2528 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3760,(R Z7718 u104 104),(R Z297 u78 78)⟩,⟨Z1133,(R Z5064 u78 78),Z1133,Z1133⟩,⟨Z1939,(R (R Z5794 u62 62) u126 126),Z1939,Z1939⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6929 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4248 u62 62) u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1204,(R Z5225 u96 96),Z1204,Z1204⟩,⟨Z2198,(R Z6172 u16 16),Z2198,Z2198⟩,⟨Z2992,(R (R Z7179 u16 16) u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u92 Z611 92),(R Z4754 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 (R u91 Z1393 91) 92),(R Z5405 u84 84),(R u92 (R u91 Z1393 91) 92),(R u92 (R u91 Z1393 91) 92)⟩,⟨(R u109 Z2322 109),(R Z6414 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z7335 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z7370 u16 16),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R Z4793 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1496,(R (R Z5486 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6526,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3616,Z7559,Z185⟩,⟨Z1002,(R Z4920 u78 78),Z1002,Z1002⟩,⟨Z1779,(R Z5710 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z6812 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z3823,(R Z7791 u30 30),Z335⟩,⟨Z1153,(R (R Z5105 u78 78) u96 96),Z1153,Z1153⟩,⟨Z1994,(R (R Z5852 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2816 120),(R Z7005 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨(R Z1275 u27 27),(R (R Z5283 u62 62) u126 126),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2230 107),(R Z6244 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3076 u28 28),(R Z7258 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R Z7402 u30 30),(R u1 Z38 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4819,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5543 u96 96),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u49 Z2492 49),Z6684,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,Z7613,(R u65 Z231 65)⟩,⟨Z1077,Z5007,Z1077,Z1077⟩,⟨Z1850,(R (R Z5752 u62 62) u126 126),Z1850,Z1850⟩,⟨(R Z2650 u56 56),(R Z6854 u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨Z1172,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1172,Z1172⟩,⟨(R Z2046 u104 104),Z6002,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7065 u16 16),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4620,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1316,(R Z5344 u84 84),Z1316,Z1316⟩,⟨(R u43 Z2249 43),Z6298,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3213 64),(R Z7300 u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z7456 u30 30),(R u65 Z70 65)⟩,⟨Z898,(R Z4863 u96 96),Z898,Z898⟩,⟨(R Z1594 u27 27),(R (R Z5579 u62 62) u126 126),(R Z1594 u27 27),(R Z1594 u27 27)⟩,⟨(R u113 Z2512 113),Z6752,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z272,Z3712,Z7665,Z272⟩,⟨Z1111,(R (R Z5034 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z1886 u104 104),(R (R (R Z5772 u62 62) u96 96) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2700 49),(R Z6908 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z381,(R Z4148 u78 78),Z381,Z381⟩,⟨Z1190,(R Z5172 u78 78),Z1190,Z1190⟩,⟨Z2102,Z6118,Z2102,Z2102⟩,⟨Z2962,(R Z7137 u30 30),Z2962,Z2962⟩⟩,⟨⟨(R u92 Z594 92),Z4726,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1348 92),(R Z5382 u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2301 45),Z6356,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R Z3289 u56 56) 64),(R Z7320 u16 16),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨Z147,Z3553,(R Z7513 u30 30),Z147⟩,⟨(R Z957 u27 27),Z4888,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5622,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6777 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z304,Z3765,(R Z7771 u30 30),Z304⟩,⟨Z1137,(R Z5068 u78 78),Z1137,Z1137⟩,⟨Z1959,(R (R Z5809 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u120 Z2763 120),(R Z6940 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4278 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,Z5236,Z1212,Z1212⟩,⟨Z2202,Z6186,Z2202,Z2202⟩,⟨Z2996,(R Z7183 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u45 Z634 45),(R Z4761 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1403 91),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7339 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R Z7377 u16 16) u104 104),(R u65 Z24 65)⟩,⟨Z753,(R Z4798 u84 84),Z753,Z753⟩,⟨Z1500,(R (R Z5506 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6582 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3632,(R Z7582 u104 104),(R Z191 u84 84)⟩,⟨Z1042,(R Z4944 u84 84),Z1042,Z1042⟩,⟨Z1784,(R Z5716 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6823 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z342,Z3845,Z7815,Z342⟩,⟨Z1157,(R Z5109 u78 78),Z1157,Z1157⟩,⟨Z2003,(R (R Z5862 u62 62) u126 126),Z2003,Z2003⟩,⟨(R u120 Z2820 120),Z7039,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z501,(R Z4556 u96 96),Z501,Z501⟩,⟨(R Z1280 u27 27),(R (R Z5301 u62 62) u126 126),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u107 Z2236 107),(R Z6252 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u92 Z3094 92),(R Z7263 u30 30),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R Z7414 u30 30),(R u1 Z42 1)⟩,⟨(R Z828 u96 96),(R Z4828 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z5549 u62 62) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2496 49),Z6719,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z7634 u30 30),(R u65 Z239 65)⟩,⟨Z1091,(R Z5014 u96 96),Z1091,Z1091⟩,⟨Z1859,(R Z5756 u96 96),Z1859,Z1859⟩,⟨(R u120 Z2659 120),Z6860,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z360,Z4008,Z360,Z360⟩,⟨Z1178,(R (R Z5150 u78 78) u96 96),Z1178,Z1178⟩,⟨Z2051,Z6014,Z2051,Z2051⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),Z7083,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4666 u62 62) u126 126),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5351 u84 84),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R Z6314 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3248,(R Z7304 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R Z7468 u104 104),(R u1 Z89 1)⟩,⟨Z907,Z4868,Z907,Z907⟩,⟨Z1612,(R (R Z5586 u62 62) u126 126),Z1612,Z1612⟩,⟨(R u113 Z2519 113),Z6761,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3719,(R Z7673 u104 104),Z283⟩,⟨Z1125,Z5046,Z1125,Z1125⟩,⟨Z1890,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z6918 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z387,(R (R (R Z4182 u62 62) u78 78) u126 126),Z387,Z387⟩,⟨Z1194,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1194,Z1194⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6136 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2971 u62 62),(R Z7141 u30 30),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z602,(R Z4733 u78 78),Z602,Z602⟩,⟨Z1353,(R Z5387 u84 84),Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6374,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R Z7325 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3560,(R Z7532 u30 30),Z160⟩,⟨(R Z962 u27 27),Z4902,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1742,Z5629,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z6786,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3793,(R (R Z7776 u30 30) u104 104),Z310⟩,⟨Z1141,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1141,Z1141⟩,⟨Z1967,Z5818,Z1967,Z1967⟩,⟨(R u120 Z2776 120),Z6954,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,(R Z4312 u84 84),Z459,Z459⟩,⟨Z1222,Z5265,Z1222,Z1222⟩,⟨Z2206,Z6206,Z2206,Z2206⟩,⟨(R u43 Z3016 43),(R Z7193 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4767 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 (R u91 Z1443 91) 92),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u92 (R u91 Z1443 91) 92),(R u92 (R u91 Z1443 91) 92)⟩,⟨(R u45 Z2330 45),(R Z6458 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R Z7346 u16 16),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R (R Z7362 u16 16) u30 30),(R u1 Z5 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4782 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1477,Z5435,Z1477,Z1477⟩,⟨(R u45 Z2338 45),(R Z6498 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3591,(R Z7537 u30 30),Z165⟩,⟨Z990,(R Z4910 u78 78),Z990,Z990⟩,⟨Z1768,(R (R Z5645 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z6797 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3810,(R (R Z7782 u30 30) u104 104),Z328⟩,⟨Z1146,(R (R Z5083 u78 78) u84 84),Z1146,Z1146⟩,⟨Z1987,(R (R Z5835 u62 62) u126 126),Z1987,Z1987⟩,⟨Z2804,Z6977,Z2804,Z2804⟩⟩,⟨⟨Z474,(R Z4382 u96 96),Z474,Z474⟩,⟨(R Z1227 u56 56),(R Z5271 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2223 43),(R Z6233 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z7225,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3436,(R (R Z7384 u16 16) u104 104),(R u65 Z29 65)⟩,⟨Z774,Z4806,Z774,Z774⟩,⟨Z1513,Z5520,Z1513,Z1513⟩,⟨(R (R Z2482 u104 104) u128 128),Z6612,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R (R Z7599 u30 30) u104 104),(R u1 Z200 1)⟩,⟨Z1065,(R (R Z4964 u62 62) u126 126),Z1065,Z1065⟩,⟨(R u107 Z1827 107),Z5735,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z6834,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z3861,Z347,Z347⟩,⟨Z1162,(R Z5116 u78 78),Z1162,Z1162⟩,⟨Z2021,Z5903,Z2021,Z2021⟩,⟨Z2831,(R Z7056 u16 16),Z2831,Z2831⟩⟩,⟨⟨Z509,(R (R (R Z4582 u62 62) u96 96) u126 126),Z509,Z509⟩,⟨Z1287,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1287,Z1287⟩,⟨Z2242,(R Z6278 u16 16),Z2242,Z2242⟩,⟨(R u109 Z3143 109),Z7288,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7428 u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,Z5561,Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3690,(R Z7653 u30 30),Z262⟩,⟨Z1098,(R Z5020 u96 96),Z1098,Z1098⟩,⟨Z1873,(R Z5763 u96 96),Z1873,Z1873⟩,⟨Z2668,(R Z6872 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z372,(R Z4081 u96 96),Z372,Z372⟩,⟨Z1183,(R Z5157 u78 78),Z1183,Z1183⟩,⟨Z2060,Z6050,Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R Z7098 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4702 u62 62) u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1338,(R (R Z5374 u84 84) u96 96),Z1338,Z1338⟩,⟨(R u107 Z2274 107),(R Z6326 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3261 u128 128),(R (R Z7311 u16 16) u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R Z7495 u104 104),(R u65 Z117 65)⟩,⟨Z929,Z4875,Z929,Z929⟩,⟨(R u91 Z1617 91),(R Z5611 u96 96),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2525 49),(R Z6768 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3756,(R Z7701 u30 30),(R Z294 u78 78)⟩,⟨Z1130,(R (R Z5057 u78 78) u84 84),Z1130,Z1130⟩,⟨(R u109 Z1925 109),Z5789,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z6925 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4224,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1200,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1200,Z1200⟩,⟨Z2177,Z6160,Z2177,Z2177⟩,⟨Z2986,(R Z7175 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4749 u62 62) u126 126),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u91 Z1390 91) 92),(R Z5392 u84 84),(R u92 (R u91 Z1390 91) 92),(R u92 (R u91 Z1390 91) 92)⟩,⟨(R u109 Z2319 109),Z6394,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,(R Z7330 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3393,(R (R Z7366 u16 16) u30 30),(R u1 Z16 1)⟩,⟨Z724,(R Z4790 u84 84),Z724,Z724⟩,⟨Z1493,Z5475,Z1493,Z1493⟩,⟨(R (R Z2381 u78 78) u126 126),Z6516,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z174,Z3613,(R Z7554 u104 104),Z174⟩,⟨Z996,(R Z4914 u78 78),Z996,Z996⟩,⟨Z1774,(R (R Z5652 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z332,Z3818,(R Z7787 u30 30),Z332⟩,⟨Z1150,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1150,Z1150⟩,⟨(R Z1991 u104 104),Z5846,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2811 u56 56),(R Z7002 u30 30),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z481,(R (R Z4462 u62 62) u126 126),Z481,Z481⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5276 u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u107 Z2227 107),(R Z6238 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7233,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7392 u16 16),Z35⟩,⟨Z810,Z4815,Z810,Z810⟩,⟨Z1517,(R (R Z5540 u62 62) u126 126),Z1517,Z1517⟩,⟨(R (R Z2486 u104 104) u128 128),Z6638,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,(R Z7603 u30 30),(R u65 Z225 65)⟩,⟨Z1071,(R Z4981 u96 96),Z1071,Z1071⟩,⟨Z1841,(R (R Z5745 u62 62) u126 126),Z1841,Z1841⟩,⟨Z2628,(R Z6851 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z351,Z3875,Z351,Z351⟩,⟨Z1166,(R (R Z5138 u78 78) u96 96),Z1166,Z1166⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨(R u120 Z2870 120),(R Z7061 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4592,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1305,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1305,Z1305⟩,⟨(R u43 Z2246 43),(R Z6288 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3151 109),(R Z7296 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R Z7453 u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4859 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,(R (R Z5575 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u113 Z2509 113),(R Z6742 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3707,(R Z7657 u30 30),Z269⟩,⟨Z1105,(R (R Z5027 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1883,(R Z5768 u96 96),Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R Z6892 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4116 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1187,(R Z5165 u78 78),Z1187,Z1187⟩,⟨(R Z2072 u56 56),(R Z6108 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R Z7112 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4722 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R (R Z5379 u84 84) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2278 107),Z6338,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3271 64),(R Z7316 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z7505,(R u65 Z128 65)⟩,⟨(R Z933 u84 84),Z4882,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5616 u96 96),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2529 49),(R Z6774 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,Z7728,(R Z298 u78 78)⟩,⟨Z1134,(R Z5065 u78 78),Z1134,Z1134⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6930 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z405 u104 104),Z4252,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1206,Z5228,Z1206,Z1206⟩,⟨Z2199,Z6174,Z2199,Z2199⟩,⟨(R Z2993 u126 126),(R Z7180 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z613,(R (R Z4758 u78 78) u96 96),Z613,Z613⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R u109 Z2323 109),Z6418,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7336 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R (R Z7371 u16 16) u104 104),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R Z4794 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1497,(R (R Z5492 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6570 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3617,(R Z7569 u30 30),(R Z188 u84 84)⟩,⟨Z1005,Z4924,Z1005,Z1005⟩,⟨Z1780,(R Z5711 u96 96),Z1780,Z1780⟩,⟨(R u49 Z2587 49),Z6815,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z336,Z3825,(R Z7792 u30 30),Z336⟩,⟨Z1154,(R Z5106 u78 78),Z1154,Z1154⟩,⟨(R Z1995 u104 104),(R (R Z5855 u62 62) u126 126),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2817 120),(R Z7006 u30 30),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z489,Z4524,Z489,Z489⟩,⟨(R Z1276 u27 27),Z5287,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2232 107),(R Z6246 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u92 Z3087 92),(R (R Z7259 u30 30) u104 104),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z7405 u104 104),(R u1 Z39 1)⟩,⟨(R Z825 u78 78),Z4821,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5544 u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2493 49),Z6694,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R Z7618 u104 104),(R u65 Z232 65)⟩,⟨Z1083,(R (R Z5010 u62 62) u126 126),Z1083,Z1083⟩,⟨Z1853,(R Z5753 u96 96),Z1853,Z1853⟩,⟨(R Z2651 u56 56),Z6856,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z356,Z3889,Z356,Z356⟩,⟨Z1175,(R Z5147 u78 78),Z1175,Z1175⟩,⟨(R Z2047 u104 104),(R Z6006 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7066 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4624,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1317,(R Z5346 u84 84),Z1317,Z1317⟩,⟨(R u43 Z2250 43),Z6302,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3218 64),(R (R Z7301 u16 16) u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7457 u30 30),(R u65 Z71 65)⟩,⟨Z904,(R Z4865 u96 96),Z904,Z904⟩,⟨(R u91 Z1609 91),Z5580,(R u91 Z1609 91),(R u91 Z1609 91)⟩,⟨(R u113 Z2515 113),(R Z6755 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z273,Z3713,(R Z7667 u104 104),Z273⟩,⟨Z1114,Z5036,Z1114,Z1114⟩,⟨Z1887,(R Z5773 u96 96),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z6911 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,(R Z4156 u78 78),Z382,Z382⟩,⟨Z1191,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1191,Z1191⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6124,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2966,(R Z7138 u30 30),Z2966,Z2966⟩⟩,⟨⟨Z596,Z4728,Z596,Z596⟩,⟨(R u92 Z1349 92),(R Z5383 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2310 45),(R Z6366 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7321 u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z151,Z3555,(R Z7516 u104 104),Z151⟩,⟨(R Z958 u27 27),(R (R Z4892 u62 62) u126 126),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5623 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6779,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z307,Z3769,(R Z7772 u30 30),Z307⟩,⟨Z1138,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1138,Z1138⟩,⟨Z1962,(R (R Z5814 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z6944,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4294 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1213,(R (R Z5245 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2203,Z6190,Z2203,Z2203⟩,⟨(R Z2997 u126 126),(R Z7184 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4763 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1404 91),(R Z5411 u84 84),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2327 109),Z6434,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,(R Z7340 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7379 u16 16),(R u65 Z25 65)⟩,⟨Z755,Z4799,Z755,Z755⟩,⟨Z1501,(R (R Z5508 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6586 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3633,Z7583,(R Z192 u84 84)⟩,⟨Z1044,(R Z4946 u84 84),Z1044,Z1044⟩,⟨(R u43 Z1789 43),Z5722,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),Z6824,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z3847,(R Z7821 u104 104),Z343⟩,⟨Z1158,(R Z5110 u78 78),Z1158,Z1158⟩,⟨Z2006,(R (R Z5866 u62 62) u126 126),Z2006,Z2006⟩,⟨(R u120 Z2821 120),(R Z7044 u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z505,(R Z4560 u96 96),Z505,Z505⟩,⟨(R u91 Z1281 91),(R (R Z5305 u62 62) u126 126),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u107 Z2238 107),(R (R Z6258 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u92 Z3098 92),(R Z7272 u104 104),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7417 u104 104),(R u1 Z43 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z4830,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1572,(R Z5550 u96 96),Z1572,Z1572⟩,⟨(R u49 Z2497 49),(R Z6722 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3682,Z7636,Z244⟩,⟨Z1093,(R Z5015 u96 96),Z1093,Z1093⟩,⟨Z1862,(R Z5758 u96 96),Z1862,Z1862⟩,⟨(R u120 Z2660 120),(R Z6863 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,(R Z4011 u96 96),Z363,Z363⟩,⟨Z1179,(R (R Z5151 u78 78) u96 96),Z1179,Z1179⟩,⟨Z2053,Z6018,Z2053,Z2053⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z7086 u30 30),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4668 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1334 92),(R (R Z5363 u84 84) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2270 107),(R Z6316 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3252,(R Z7305 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z7472,(R u1 Z91 1)⟩,⟨Z908,Z4870,Z908,Z908⟩,⟨Z1613,(R Z5598 u96 96),Z1613,Z1613⟩,⟨(R u113 Z2521 113),(R Z6764 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3724,(R Z7675 u104 104),Z285⟩,⟨Z1126,(R (R Z5049 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u45 Z1892 45),(R Z5782 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6919 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z390,(R (R (R Z4183 u62 62) u78 78) u126 126),Z390,Z390⟩,⟨Z1196,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1196,Z1196⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6140,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2972 u62 62),(R Z7142 u30 30),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4741 u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1358,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6378 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R (R Z7326 u16 16) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z161,Z3561,(R (R Z7533 u30 30) u104 104),Z161⟩,⟨(R u91 Z979 91),(R (R Z4903 u62 62) u126 126),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1748,(R (R Z5630 u62 62) u126 126),Z1748,Z1748⟩,⟨(R u113 Z2553 113),(R Z6787 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3794,(R Z7777 u30 30),Z320⟩,⟨Z1142,(R (R Z5079 u78 78) u84 84),Z1142,Z1142⟩,⟨Z1975,Z5820,Z1975,Z1975⟩,⟨Z2779,(R Z6962 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z463,Z4337,Z463,Z463⟩,⟨(R Z1223 u56 56),(R (R Z5266 u62 62) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2212 43),Z6214,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3028 107),(R Z7196 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4768 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 (R u91 Z1449 91) 92),Z5423,(R u92 (R u91 Z1449 91) 92),(R u92 (R u91 Z1449 91) 92)⟩,⟨(R u45 Z2331 45),(R Z6460 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3378,(R (R Z7347 u16 16) u104 104),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R (R Z7363 u16 16) u30 30),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4783,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),(R (R Z5462 u62 62) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2356 109),Z6506,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z166,Z3595,Z7547,Z166⟩,⟨Z992,(R (R Z4911 u78 78) u96 96),Z992,Z992⟩,⟨Z1769,Z5646,Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z6798,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z3813,(R (R Z7783 u30 30) u104 104),Z329⟩,⟨Z1147,(R (R Z5085 u78 78) u84 84),Z1147,Z1147⟩,⟨Z1988,(R (R Z5837 u62 62) u126 126),Z1988,Z1988⟩,⟨Z2807,(R Z6986 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z475,Z4392,Z475,Z475⟩,⟨(R u120 Z1231 120),(R Z5272 u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2224 43),(R Z6234 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7229 u30 30),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R (R Z7385 u16 16) u104 104),(R u65 Z30 65)⟩,⟨Z775,Z4810,Z775,Z775⟩,⟨Z1514,(R Z5532 u96 96),Z1514,Z1514⟩,⟨(R Z2483 u104 104),Z6620,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R Z7600 u30 30),(R u1 Z206 1)⟩,⟨Z1067,(R Z4969 u96 96),Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R (R Z5736 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z6848 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,Z3862,Z348,Z348⟩,⟨Z1163,(R (R Z5117 u78 78) u96 96),Z1163,Z1163⟩,⟨Z2022,Z5962,Z2022,Z2022⟩,⟨Z2833,(R Z7057 u16 16),Z2833,Z2833⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4583 u62 62) u96 96) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1292 91),(R (R Z5330 u84 84) u96 96),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2243 43),(R Z6280 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R Z7293 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z7429,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4856,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1581,(R (R Z5564 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z6736,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3691,(R (R Z7654 u30 30) u104 104),Z263⟩,⟨Z1099,Z5023,Z1099,Z1099⟩,⟨Z1877,(R Z5765 u96 96),Z1877,Z1877⟩,⟨(R u120 Z2671 120),Z6876,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4083 u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1184,(R Z5158 u78 78),Z1184,Z1184⟩,⟨Z2062,(R Z6066 u30 30),Z2062,Z2062⟩,⟨(R u113 Z2928 113),Z7102,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R (R Z4704 u62 62) u126 126),Z565,Z565⟩,⟨Z1340,(R (R Z5375 u84 84) u96 96),Z1340,Z1340⟩,⟨(R u107 Z2275 107),Z6330,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3262 u128 128),(R Z7312 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7496,(R u65 Z118 65)⟩,⟨(R Z930 u84 84),Z4876,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1618,(R Z5612 u96 96),Z1618,Z1618⟩,⟨(R u49 Z2526 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3758,(R Z7703 u30 30),(R Z295 u78 78)⟩,⟨Z1131,(R Z5059 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1930 109),Z5790,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R (R Z6926 u16 16) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z402 u104 104),Z4232,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1201,(R (R Z5220 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2178,Z6162,Z2178,Z2178⟩,⟨Z2987,(R Z7176 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z609,(R Z4751 u78 78),Z609,Z609⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R u109 Z2320 109),Z6402,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7332 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R (R Z7367 u16 16) u30 30),(R u1 Z18 1)⟩,⟨Z741,(R Z4791 u84 84),Z741,Z741⟩,⟨Z1494,(R (R Z5479 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6518,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3614,(R Z7555 u104 104),Z176⟩,⟨Z999,(R Z4915 u78 78),Z999,Z999⟩,⟨Z1776,(R Z5708 u96 96),Z1776,Z1776⟩,⟨(R u49 Z2577 49),(R Z6809 u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z333,Z3820,(R Z7788 u30 30),Z333⟩,⟨Z1151,(R Z5102 u78 78),Z1151,Z1151⟩,⟨(R Z1992 u104 104),(R (R Z5850 u62 62) u126 126),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2812 u56 56),(R (R Z7003 u30 30) u104 104),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z483,(R (R Z4464 u62 62) u126 126),Z483,Z483⟩,⟨Z1254,Z5277,Z1254,Z1254⟩,⟨(R u107 Z2228 107),(R Z6240 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R Z7239 u30 30),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z7393 u16 16),(R u1 Z36 1)⟩,⟨Z812,(R Z4816 u96 96),Z812,Z812⟩,⟨Z1518,Z5541,Z1518,Z1518⟩,⟨(R u49 Z2490 49),Z6642,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3660,Z7607,(R u65 Z226 65)⟩,⟨Z1072,(R (R Z4989 u62 62) u126 126),Z1072,Z1072⟩,⟨Z1848,(R (R Z5750 u62 62) u126 126),Z1848,Z1848⟩,⟨Z2648,(R Z6852 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z352,Z3880,Z352,Z352⟩,⟨Z1167,(R Z5142 u78 78),Z1167,Z1167⟩,⟨(R Z2043 u104 104),(R Z5994 u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 Z2873 120),(R (R Z7062 u16 16) u104 104),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4596,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1307,(R Z5339 u84 84),Z1307,Z1307⟩,⟨(R u43 Z2247 43),Z6294,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3153 u126 126),(R (R Z7298 u16 16) u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z7454 u30 30),(R u65 Z68 65)⟩,⟨Z883,(R Z4860 u96 96),Z883,Z883⟩,⟨Z1588,Z5576,Z1588,Z1588⟩,⟨(R u113 Z2510 113),Z6745,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3708,(R Z7658 u30 30),Z270⟩,⟨Z1107,Z5030,Z1107,Z1107⟩,⟨(R Z1884 u104 104),(R Z5769 u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2688 49),(R Z6895 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4120,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1188,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1188,Z1188⟩,⟨(R Z2074 u56 56),Z6110,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2946,Z7115,Z2946,Z2946⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4723 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2294,Z6342,Z2294,Z2294⟩,⟨(R u64 Z3274 64),(R Z7317 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R Z7506 u104 104),(R u65 Z130 65)⟩,⟨Z934,Z4884,Z934,Z934⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5617,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6775 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3763,(R Z7769 u30 30),(R Z299 u78 78)⟩,⟨Z1135,(R Z5066 u78 78),Z1135,Z1135⟩,⟨Z1955,(R (R Z5800 u62 62) u126 126),Z1955,Z1955⟩,⟨(R Z2757 u56 56),(R Z6937 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z406,(R Z4259 u84 84),Z406,Z406⟩,⟨Z1207,(R (R Z5233 u62 62) u126 126),Z1207,Z1207⟩,⟨Z2200,Z6178,Z2200,Z2200⟩,⟨(R Z2994 u126 126),(R Z7181 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4759 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 (R u91 Z1395 91) 92),(R Z5407 u84 84),(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,⟨(R u109 Z2324 109),Z6422,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R Z7337 u16 16) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7373 u16 16),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R Z4796 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1498,(R (R Z5497 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3618,(R Z7572 u104 104),Z189⟩,⟨Z1008,(R (R Z4935 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1781,(R Z5714 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R Z6820 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3830,(R Z7797 u104 104),Z340⟩,⟨Z1155,(R Z5107 u78 78),Z1155,Z1155⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨(R u120 Z2818 120),(R Z7007 u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z495,Z4532,Z495,Z495⟩,⟨(R Z1278 u27 27),(R (R Z5290 u62 62) u126 126),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2233 107),(R Z6248 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3092,(R Z7260 u30 30),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7406,(R u1 Z40 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4824 u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5546 u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2494 49),Z6713,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,Z7625,(R u65 Z233 65)⟩,⟨Z1089,(R Z5012 u96 96),Z1089,Z1089⟩,⟨Z1856,(R Z5754 u96 96),Z1856,Z1856⟩,⟨(R Z2653 u56 56),(R Z6857 u104 104),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z357,(R Z3979 u78 78),Z357,Z357⟩,⟨Z1176,(R (R Z5148 u78 78) u96 96),Z1176,Z1176⟩,⟨Z2048,(R Z6008 u104 104),Z2048,Z2048⟩,⟨(R u120 (R Z2889 u104 104) 120),Z7068,(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4644 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1327,(R Z5349 u84 84),Z1327,Z1327⟩,⟨(R u43 Z2251 43),Z6304,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3220 64),(R Z7302 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z87,Z3506,(R Z7458 u30 30),Z87⟩,⟨Z905,(R (R (R Z4866 u62 62) u96 96) u126 126),Z905,Z905⟩,⟨(R u91 Z1610 91),(R (R Z5584 u62 62) u126 126),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2517 113),Z6756,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3715,Z7668,Z276⟩,⟨Z1122,(R (R Z5040 u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1888 u104 104),(R Z5776 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2712 113),Z6915,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z384,(R Z4168 u78 78),Z384,Z384⟩,⟨Z1192,(R Z5177 u78 78),Z1192,Z1192⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6126,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2968 u62 62),(R (R Z7139 u30 30) u104 104),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4730 u62 62) u126 126),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1351,(R Z5384 u84 84),Z1351,Z1351⟩,⟨(R u45 Z2311 45),(R Z6368 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,(R (R Z7323 u16 16) u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3557,Z7517,Z158⟩,⟨Z959,(R (R Z4896 u62 62) u126 126),Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5624,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3773,(R Z7773 u30 30),Z308⟩,⟨Z1139,(R Z5072 u78 78),Z1139,Z1139⟩,⟨Z1964,Z5815,Z1964,Z1964⟩,⟨(R u120 Z2772 120),Z6947,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1215,(R Z5258 u96 96),Z1215,Z1215⟩,⟨Z2204,(R Z6198 u30 30),Z2204,Z2204⟩,⟨(R Z2998 u126 126),(R Z7185 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4765 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1412 91),(R (R (R Z5415 u62 62) u84 84) u126 126),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2328 109),Z6438,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R Z7341 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7380 u16 16),(R u65 Z26 65)⟩,⟨Z758,Z4802,Z758,Z758⟩,⟨Z1503,(R Z5511 u96 96),Z1503,Z1503⟩,⟨Z2435,(R Z6588 u30 30),Z2435,Z2435⟩⟩,⟨⟨(R Z193 u84 84),Z3635,Z7586,(R Z193 u84 84)⟩,⟨Z1056,(R Z4949 u84 84),Z1056,Z1056⟩,⟨(R u107 Z1815 107),(R (R Z5723 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6826,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z3848,Z344,Z344⟩,⟨Z1159,(R Z5112 u78 78),Z1159,Z1159⟩,⟨Z2017,Z5867,Z2017,Z2017⟩,⟨(R u120 Z2822 120),(R Z7053 u16 16),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4570 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1283 91),(R (R Z5310 u62 62) u126 126),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u107 Z2239 107),(R Z6262 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3099 u128 128),Z7276,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7421,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4835,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,Z5551,Z1574,Z1574⟩,⟨(R u49 Z2499 49),Z6724,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3683,(R Z7637 u104 104),Z247⟩,⟨Z1094,(R Z5016 u96 96),Z1094,Z1094⟩,⟨Z1863,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1863,Z1863⟩,⟨Z2662,(R Z6869 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z365,(R (R Z4042 u62 62) u126 126),Z365,Z365⟩,⟨Z1180,(R (R Z5154 u78 78) u96 96),Z1180,Z1180⟩,⟨Z2054,Z6022,Z2054,Z2054⟩,⟨Z2893,Z7090,Z2893,Z2893⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4684,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u92 Z1335 92),(R Z5368 u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2271 107),Z6318,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3255,(R Z7307 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R Z7474 u104 104),(R u1 Z100 1)⟩,⟨Z926,Z4871,Z926,Z926⟩,⟨Z1614,(R (R Z5606 u62 62) u126 126),Z1614,Z1614⟩,⟨Z2522,(R Z6765 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z286,Z3733,(R Z7676 u104 104),Z286⟩,⟨Z1127,(R (R Z5054 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1913,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2719 113),(R Z6920 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z391,(R (R (R Z4184 u62 62) u78 78) u126 126),Z391,Z391⟩,⟨Z1197,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1197,Z1197⟩,⟨Z2155,(R Z6146 u104 104),Z2155,Z2155⟩,⟨Z2975,Z7147,Z2975,Z2975⟩⟩,⟨⟨(R u92 Z605 92),Z4745,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u91 Z1387 91) 92),(R Z5389 u84 84),(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u109 Z2315 109),Z6382,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,(R Z7327 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z162,Z3569,(R Z7534 u30 30),Z162⟩,⟨(R u91 Z980 91),(R Z4904 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1754,Z5632,Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6788,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,Z3795,(R Z7778 u30 30),Z321⟩,⟨Z1143,(R (R Z5080 u78 78) u84 84),Z1143,Z1143⟩,⟨Z1976,(R (R Z5821 u62 62) u126 126),Z1976,Z1976⟩,⟨(R Z2785 u126 126),Z6966,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z466,Z4338,Z466,Z466⟩,⟨(R Z1224 u56 56),Z5267,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2214 43),Z6218,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3031 107),(R Z7206 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4769,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1455 92),Z5424,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2333 45),Z6464,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3380,(R Z7349 u16 16),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36721 ok36721)
