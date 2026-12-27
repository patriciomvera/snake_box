import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s27356 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1144009971319816208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833759) (lf 6863008545114027376684) (lf 140200551833759) (lf 140200551833759)) (node (lf 16846266603) (lf 9445795892225754628108) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062946280693858444) (lf 9150296712871999160344) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262138234951729288) (lf 7600923348458071916596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846332147) (lf 114360215797796) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957261) (lf 109964249595932) (lf 5435957261) (lf 5435957261)) (node (lf 102816619602099) (lf 819741997224149020) (lf 102816619602099) (lf 102816619602099)) (node (lf 1630359) (lf 138552693194836) (lf 1630359) (lf 1630359)) (node (lf 1153058410315284712) (lf 1062947375842525234) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2080612379) (lf 1135017070347386952) (lf 2080612379) (lf 2080612379)) (node (lf 11511056563710617616408) (lf 6641602572536254922782) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1876163) (lf 7231754255613330292744) (lf 1876163) (lf 1876163)) (lf 8658083905))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1144014369366392848) (lf 1400875) (lf 1400875)) (node (lf 140750441922736) (lf 9372062976718496792620) (lf 140750441922736) (lf 140750441922736)) (node (lf 138554371817700) (lf 8707601874500905631764) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476885643) (lf 94568939094032) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585063) (lf 7600842268271616311320) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967751) (lf 7379562420672666271798) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641320661) (lf 140748629475366) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46731190542357) (lf 1116999920575774750) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 819750793317302300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777817) (lf 14161117196) (lf 1777817) (lf 1777817)) (node (lf 17114816747) (lf 17180917816) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421510402190) (lf 810731499300257808) (lf 87421510402190) (lf 87421510402190)) (node (lf 138001260109995) (lf 6715425577628246376478) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605)) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 13825064976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412670170696942895236) (lf 7600896323561772761134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452463) (lf 1153002877057695764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 1597456) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 7600878297068635340824) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027440328) (lf 105565599039546) (lf 14027440328) (lf 14027440328)) (node (lf 9150688575524852891828) (lf 134151828045866) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 13087653934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566751396) (lf 1144013269854748700) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056403) (lf 950356289538883622) (lf 2056403) (lf 2056403)) (node (lf 139104664527069) (lf 129756331606096) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 113254932381712) (lf 319523) (lf 319523)) (node (lf 69823350956079) (lf 7084387480700872769566) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047274535) (lf 6272631652368769122316) (lf 7047274535) (lf 7047274535)) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 11068532859376786292748) (lf 837753097467166744) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 57729259970569) (lf 139649654702126) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657936489) (lf 6272640672762163413028) (lf 8657936489) (lf 8657936489))) (node (node (lf 927837191354310794) (lf 13087473688) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362477613) (lf 7822284261949826400280) (lf 4362477613) (lf 4362477613)) (node (lf 9002984002601856041108) (lf 113262583201856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 134152230699056) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 855784546461073558) (lf 1135012667535654940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832836817) (lf 15570985064) (lf 14832836817) (lf 14832836817)) (node (lf 141304358953199) (lf 8781695128555888640080) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15369412773) (lf 810742494416699408) (lf 15369412773) (lf 15369412773)) (node (lf 106115691405471) (lf 116558836432926) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032777) (lf 9395699724) (lf 8121032777) (lf 8121032777)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 900818886352863248) (lf 11879637129) (lf 11879637129)) (node (lf 9371810785588751483038) (lf 102266124582956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040943819) (lf 93468018163726) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 6641602569237720039448) (lf 26941189349391) (lf 26941189349391)) (node (lf 12175328513094792527882) (lf 9371810779537410097204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056519836713138) (lf 134151425392676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5436219409) (lf 1597468) (lf 5436219409) (lf 5436219409)) (node (lf 102816619585683) (lf 10603446300) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385289) (lf 139654889193596) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410180968664) (lf 134152364916786) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10671579275) (lf 14228676692) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 7822194193255813709854) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547)) (lf 8658034753))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 927843783054671888) (lf 58827831894059) (lf 58827831894059)) (node (lf 614467) (lf 7822230230848925761582) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 765693304271880212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944059559947) (lf 98966985670672) (lf 15944059559947) (lf 15944059559947)) (node (lf 91277957943850287122137102) (lf 9371729699350954491928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 9298023804341949300790) (lf 131405532684431) (lf 131405532684431)) (node (lf 134706483601589) (lf 801734195918815274) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840616371656237060) (lf 878304193461829676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 927837185984806940) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 14161133582) (lf 1007709) (lf 1007709)) (node (lf 9372081034555501134010) (lf 1099005860212703288) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 855771350710796430) (lf 10200743952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1126004372998013082) (lf 7822230222052832739358) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906709733) (lf 130851011411976) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 17046683664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6912811079) (lf 7379562416274619760686) (lf 6912811079) (lf 6912811079)) (node (lf 1144045712696983726) (lf 127553281785876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43433863667727) (lf 138551552344080) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 9371765728147973521432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 9298023806540972556346) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 97868346441776) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 878304193998700596) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 1116992771199516700) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056347) (lf 14161362986) (lf 2056347) (lf 2056347)) (node (lf 1153060609606910172) (lf 130857453863016) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1368227) (lf 774706000279355408) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 7822257243650597011486) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257863) (lf 8707601870102859120652) (lf 15638257863) (lf 15638257863)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577771) (lf 1116976278524887064) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 9372062977818008420398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8657936433) (lf 8707628904894762926116) (lf 8657936433) (lf 8657936433))) (node (node (lf 26939175854093) (lf 1135014318682636312) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702701) (lf 7822320290746845429784) (lf 11879702701) (lf 11879702701)) (node (lf 729111) (lf 139650862661696) (lf 729111) (lf 729111)) (node (lf 70926621122665) (lf 8560226095687728234544) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3825410069) (lf 1144016570873266234) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974220062870) (lf 1135017065582231580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14765719760) (lf 17181597824) (lf 14765719760) (lf 14765719760)) (node (lf 140204310388927) (lf 9003083092232709718120) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 927836086473162768) (lf 1368103) (lf 1368103)) (node (lf 140200686117047) (lf 9150512888952648220702) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257865) (lf 104463000387596) (lf 15638257865) (lf 15638257865)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 15637815461) (lf 1144013269854748688) (lf 15637815461) (lf 15637815461)) (node (lf 70922862583865) (lf 105564659515436) (lf 70922862583865) (lf 70922862583865)) (node (lf 9224444023324234301610) (lf 114358739402766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 7822194189957278826520) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053955576127045770) (lf 139650057355316) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329415221) (lf 93469628776486) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10403094675) (lf 138551552344092) (lf 10403094675) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 810742494416699420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973286937) (lf 950357387037261832) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 9445795913116475555890) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402512576650) (lf 1135023667417153620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957909018) (lf 6715398556030482104350) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 7231862342004387381256) (lf 1925283) (lf 1925283)) (lf 17249067257))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 12885426192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613893) (lf 6863008546213539004462) (lf 1613893) (lf 1613893)) (node (lf 8523735119) (lf 9002803822876323872788) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887652990688889487364) (lf 102265520603152) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221931) (lf 98966247473176) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071971074416623758) (lf 116560447045686) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905641205941) (lf 1098971775351849002) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516071190661) (lf 1116987276527599660) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530132) (lf 819754091852234780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1007691) (lf 950357387842568212) (lf 1007691) (lf 1007691)) (node (lf 14020102025499227619436) (lf 127556100358206) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 2080579601) (lf 86863432089616) (lf 2080579601) (lf 2080579601)) (node (lf 35738356244535) (lf 6863008537417445982238) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413)) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 1135043453861691408) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503843527) (lf 9298023799943902789678) (lf 15503843527) (lf 15503843527)) (node (lf 7449976937) (lf 9002866873271107174420) (lf 7449976937) (lf 7449976937))) (node (node (lf 113810124955787) (lf 783715955561054232) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 7600896311467144855576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 136351925076026) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 1071953475719856176) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 878304194132918326) (lf 10268893331) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 12482723868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 1062965522348212272) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747998) (lf 134156257230956) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773132750418740527108) (lf 837756396002066448) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 34638307647519) (lf 7379562407478526738462) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 6420178589958019465240) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 100067638165556) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 97867541135396) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898505) (lf 94568939094044) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995961004) (lf 139648178307096) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777875) (lf 9298113881832055013440) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445950943320) (lf 8781695110963702595632) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119307280490633) (lf 927847087293972544) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136309) (lf 16643981340) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 1062977069569114216) (lf 843877) (lf 843877)) (node (lf 1153061708850118846) (lf 9445831973799331790956) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10847144907794593103878) (lf 810743593928343568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 105015911309487) (lf 9372062969021915398174) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117020816129425608) (lf 129751768203276) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 127555161342116) (lf 12214255632) (lf 127555161342116) (lf 127555161342116)) (node (lf 141300197744817) (lf 136350985551916) (lf 141300197744817) (lf 141300197744817)) (node (lf 8389500973) (lf 9003083042754686468110) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 7084387493895012302902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 114360350015526) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 864777994370547742) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 1116987273641295900) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885013) (lf 950350790235832332) (lf 16711885013) (lf 16711885013)) (node (lf 16980599027) (lf 15570108472) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572064459407374) (lf 83564762955792) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276715) (lf 95668115193886) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 97865662087176) (lf 1876069) (lf 1876069)) (lf 141304224751809))) (node (node (node (lf 4630683653) (lf 3440975) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1144019866924613648) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377215173) (lf 9297978763947629002798) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438094895) (lf 9002812830075578630164) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 94567463469188) (lf 109962102112272) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403519221903) (lf 6863008534118911098904) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523123217) (lf 9298276005921082507318) (lf 44535523123217) (lf 44535523123217)) (node (lf 134705544077493) (lf 114360618450986) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810731505810817156) (lf 810743601377476654) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573477) (lf 12080021532) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 14161313828) (lf 1810635) (lf 1810635)) (node (lf 14020102025498824900700) (lf 140750240088126) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 4362313753) (lf 100059182235664) (lf 4362313753) (lf 4362313753)) (node (lf 35738356211759) (lf 7600878300367170224158) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 774702701744455704) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 113261375242286) (lf 1646665) (lf 1646665)) (node (lf 8657952873) (lf 9003074038853966594068) (lf 8657952873) (lf 8657952873))) (node (node (lf 113811198697607) (lf 878304192119652376) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719405) (lf 9371783742546483036184) (lf 3288719405) (lf 3288719405)) (node (lf 134704470204565) (lf 9372080998813587701818) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 114361021104176) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 954870335600754742) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 12885426204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353237) (lf 129756532932664) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 140753863966836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12148121765) (lf 927828389891653648) (lf 12148121765) (lf 12148121765)) (node (lf 96111964126363120197550110) (lf 9150449838557864919070) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1908841) (lf 8560081960708442816524) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 1062946280693907620) (lf 7084261376612771282968) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 7379535397975390371892) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990771) (lf 1062939679261130788) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 107214597963804) (lf 1140957193) (lf 1140957193)) (node (lf 63225610018867) (lf 9372062965723380514840) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728711) (lf 9372081002112122585152) (lf 1728711) (lf 1728711)) (node (lf 113643749955257345633878072) (lf 9003074054247129382960) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972861642219094152) (lf 1135012670153392192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 1117009263874179100) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 1153055659186454644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658083965)) (node (node (lf 15503581351) (lf 900815587817930768) (lf 15503581351) (lf 15503581351)) (node (lf 140200551866543) (lf 98967589650476) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449960491) (lf 8707718963693170966540) (lf 7449960491) (lf 7449960491)) (lf 3162419))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 90119) (lf 90119)) (node (lf 11879637157) (lf 819754091852234768) (lf 11879637157) (lf 11879637157)) (node (lf 140200551768223) (lf 100067101294636) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906726091) (lf 81373390077966) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 9297870665461944008728) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 7822284277342989189172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 127554355527716) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288473609) (lf 286748) (lf 3288473609) (lf 3288473609)) (node (lf 100617462112403) (lf 837756396002066460) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023575) (lf 139652204838996) (lf 2023575) (lf 2023575)) (node (lf 1153058410315284696) (lf 104465550524466) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959660571) (lf 1144024269602144328) (lf 3959660571) (lf 3959660571)) (node (lf 11511308765289750364184) (lf 6862963501421172195358) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1876131) (lf 8707493781512778776584) (lf 1876131) (lf 1876131)) (lf 8658067577))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 864793387331960848) (lf 32438747504683) (lf 32438747504683)) (node (lf 140750441922736) (lf 6715425586424339398702) (lf 140750441922736) (lf 140750441922736)) (node (lf 1135037413930598572) (lf 9445471637450629873684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624500363) (lf 107213926793232) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 105565330604086) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641320629) (lf 9445804913718660546598) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801155093) (lf 1135014319085289502) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 837765192095219740) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 1044951121422778380) (lf 16711885001) (lf 16711885001)) (node (lf 17114816699) (lf 1062953972912341048) (lf 17114816699) (lf 17114816699))) (node (node (lf 104464276209814) (lf 819738698689216528) (lf 104464276209814) (lf 104464276209814)) (node (lf 855786745484361882) (lf 6862999530218191224862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564549) (lf 114358336749576) (lf 7852564549) (lf 7852564549)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 14227767312) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1026937276495052932) (lf 9150422825756193669166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143362735) (lf 104463537258516) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 25840603766799) (lf 138546786885648) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746027) (lf 7822239225953552613400) (lf 131404458746027) (lf 131404458746027)) (node (lf 696403) (lf 7600923351756606799930) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 140748897910826) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813060) (lf 1135014320159031342) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134152566751380) (lf 837769590141796380) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728667) (lf 116009617260582) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 130855843250256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 136347495137296) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 7379535385880762466334) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449927719) (lf 6493992581253686394892) (lf 7449927719) (lf 7449927719)) (lf 3277077))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 11068532859376786243596) (lf 864774695634042904) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99135754527527676485877828) (lf 9150512897748741242926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726417) (lf 91270471270436) (lf 7315726417) (lf 7315726417))) (node (node (lf 927837191354310790) (lf 954852741401444376) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288702993) (lf 9150449835259330035736) (lf 3288702993) (lf 3288702993)) (node (lf 729171) (lf 116561118134336) (lf 729171) (lf 729171)) (node (lf 9372063017957968363702) (lf 140749300564016) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 1144019866924613660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248788689) (lf 15839420524) (lf 17248788689) (lf 17248788689)) (node (lf 141304358887615) (lf 8781713142954398154832) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369281669) (lf 819749693805658128) (lf 15369281669) (lf 15369281669)) (node (lf 140200686117051) (lf 136350046027806) (lf 140200686117051) (lf 140200686117051)) (node (lf 13282196222757368004680) (lf 1044912086343680012) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 15637815463) (lf 12080021520) (lf 15637815463) (lf 15637815463)) (node (lf 9371806279240076607646) (lf 7600896322462261133356) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040943787) (lf 96766553096206) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060971) (lf 6715389545532692463640) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 9298059832039456702516) (lf 15772278987) (lf 15772278987)) (node (lf 2007157) (lf 140748495257636) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 116559171977244) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 954849988058529820) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 9372081032898448162936) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 140749434781746) (lf 2056315) (lf 2056315))) (node (node (lf 12550660251) (lf 16644595832) (lf 12550660251) (lf 12550660251)) (node (lf 67624193450027) (lf 9150359766565317345310) (lf 67624193450027) (lf 67624193450027)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515)) (lf 141304359002361))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1116994970222805008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1614019) (lf 9150395804158429397038) (lf 1614019) (lf 1614019)) (node (lf 138554371768492) (lf 93468420816916) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 24740152582155) (lf 107214463729680) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318524510375) (lf 6715425574329711493144) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416656582) (lf 9371810780636921724982) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104933028069) (lf 97867943788586) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516071190675) (lf 11543085091) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 1116988373152940060) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 1062965520066510862) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 1153049056546455608) (lf 2072701) (lf 2072701))) (node (node (lf 2080612377) (lf 1116976278524854288) (lf 2080612377) (lf 2080612377)) (node (lf 1126002723126591642) (lf 9150395795362336374814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443580645) (lf 134149546344456) (lf 16443580645) (lf 16443580645)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1117005965339246608) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 105564793733166) (lf 13893181639) (lf 13893181639)) (node (lf 1076488969238724782) (lf 129752305074196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81604190059559036492267526) (lf 139648916504592) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 7084387477402337886232) (lf 131404458745999) (lf 131404458745999)) (node (lf 1990867) (lf 9371810782835944980538) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 11811618864) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 864790095440904244) (lf 3691175955) (lf 3691175955)) (node (lf 31339772796951) (lf 1135007169977434140) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867216195738) (lf 950357389721616432) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1139548161054703836) (lf 134155988795496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 783713199668314128) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 9150422816960100646942) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 1134990677302804504) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 9372080992216517935150) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315529777) (lf 96768029491236) (lf 7315529777) (lf 7315529777))) (node (node (lf 44531361898509) (lf 1144003925751349272) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783085) (lf 9371846792941266337816) (lf 106114751783085) (lf 106114751783085)) (node (lf 974919) (lf 9150512907644345892928) (lf 974919) (lf 974919)) (node (lf 70926621122617) (lf 8707800048277673082928) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31337759285257) (lf 1144021520219095098) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 1144024264971190300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181671640) (lf 1044951124778221630) (lf 17181671640) (lf 17181671640)) (node (lf 1153061709118619886) (lf 9445804950002544263272) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 56628540203047) (lf 1116987273641295888) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691307167) (lf 9150539910550412492830) (lf 106115691307167) (lf 106115691307167)) (node (lf 16712016101) (lf 107761535320076) (lf 16712016101) (lf 16712016101)) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 15637717129) (lf 837769590141796368) (lf 15637717129) (lf 15637717129)) (node (lf 4362592305) (lf 109962706092076) (lf 4362592305) (lf 4362592305)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 61027123601455) (lf 9150359763266782461976) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 9298276004821570879540) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 96768163708966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 139651063988252) (lf 12013707411) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 819749693805658140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901657) (lf 116007603994632) (lf 8120901657) (lf 8120901657)) (node (lf 8255332411) (lf 12751192120) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946329101) (lf 1144030866671910996) (lf 1946329101) (lf 1946329101)) (node (lf 11585104751532957843482) (lf 6862972508620426952734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 91268592222216) (lf 1990851) (lf 1990851)) (lf 141304358969537))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 927847081589604368) (lf 102816082665643) (lf 102816082665643)) (node (lf 55531042054213) (lf 7084369475098456277038) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523735087) (lf 801722101290909716) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652997285959254020) (lf 107214866432016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524477583) (lf 9150395792063801491480) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 136351656640566) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641074869) (lf 1153014971685601322) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108257235077) (lf 1116999921515298860) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716796102272647188) (lf 837768490630152220) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1007643) (lf 14161182740) (lf 1007643) (lf 1007643)) (node (lf 14020102025499227619420) (lf 129755123646526) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362330137) (lf 94560953008144) (lf 4362330137) (lf 4362330137)) (node (lf 35738356244527) (lf 7084369466302363254814) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 8559928838321111941132) (lf 15906676933) (lf 15906676933)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 1144050653250650128) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 9371810776238875213870) (lf 13893165191) (lf 13893165191)) (node (lf 8657952877) (lf 9002947938064399990804) (lf 8657952877) (lf 8657952877))) (node (node (lf 113811198697611) (lf 810737553325326360) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 7822257240352062128152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 138550948364346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 1098975073886732336) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671562903) (lf 864791194952532022) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407855654) (lf 1116994970222805020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 14161428530) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 140753327095916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773348927599370608674) (lf 864777994168942608) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 69823216672815) (lf 105563719991326) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 6641539518842936737816) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 9150404814656219037748) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577380159482921353264) (lf 8707664933691781955620) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 3288473615) (lf 107213926793244) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 9150539907251877609496) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 9371900858127027437632) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950943288) (lf 9003056039848619868208) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84122707067016) (lf 954870336271843392) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953558553) (lf 16912449564) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 1071984268823871592) (lf 876645) (lf 876645)) (node (lf 1148555360443678910) (lf 9445831974898843418734) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10847144912192639614982) (lf 819750793317302288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 105015911309471) (lf 9372080983420424912926) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925227) (lf 130851279847436) (lf 1925227) (lf 1925227)) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 127554490237064) (lf 927841584031383568) (lf 127554490237064) (lf 127554490237064)) (node (lf 12953567408) (lf 138550008840236) (lf 12953567408) (lf 12953567408)) (node (lf 13429788191944845590572) (lf 9445831922122285285390) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810471) (lf 6862972505321892069400) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 102266795671606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329300565) (lf 127554489745446) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 1135001672419213340) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368537) (lf 950356287794053132) (lf 14564368537) (lf 14564368537)) (node (lf 16980599019) (lf 15838576696) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421577519247) (lf 711652306021711888) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911211163) (lf 9150368773764572102686) (lf 105015911211163) (lf 105015911211163)) (node (lf 7047258181) (lf 9127264264) (lf 7047258181) (lf 7047258181)) (lf 17249050817))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 13422362640) (lf 102816082649227) (lf 102816082649227)) (node (lf 117111478853765) (lf 9371765740242601426990) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773485263) (lf 9932570644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11543879818) (lf 109964249595920) (lf 11543879818) (lf 11543879818)) (node (lf 105015105904807) (lf 7084369463003828371480) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465169) (lf 9372062982216054931510) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513108) (lf 127554758180906) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954846693886673028) (lf 819750800632234030) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573461) (lf 954862082686615580) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 1044951123033391140) (lf 2056413) (lf 2056413)) (node (lf 141304224768237) (lf 129755526299716) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4362313745) (lf 102258473926672) (lf 4362313745) (lf 4362313745)) (node (lf 35738356211743) (lf 9150404802561591132190) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 81373255860236) (lf 15369543845) (lf 15369543845)) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 783709901133414424) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 116559910174766) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944145) (lf 9445795896623801139220) (lf 7449944145) (lf 7449944145))) (node (node (lf 113811198828687) (lf 864780748853870616) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737416622097) (lf 7379562404179991855128) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406084) (lf 109964048269376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 127555160834096) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 927847081589604380) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 130856044576824) (lf 778319) (lf 778319)) (node (lf 141304358985975) (lf 9445804926912800079934) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 11611185285) (lf 1116979577059786768) (lf 11611185285) (lf 11611185285)) (node (lf 96114251527134608588390430) (lf 9298023791147809767454) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8121032807) (lf 8707655913298387664908) (lf 8121032807) (lf 8121032807)) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 7379409281792660979736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 9297996781644673400884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852679219) (lf 1098968476816965668) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175837705) (lf 107214866432028) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225878470707) (lf 9372080980121890029592) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023635) (lf 113263120072776) (lf 2023635) (lf 2023635)) (node (lf 136905775554793) (lf 9003083061446384140336) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118757524684936) (lf 1135014321366990912) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524816023605) (lf 1135043453861691420) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 5239505895649074839560) (lf 1892581) (lf 1892581)) (lf 70927023841345)) (node (node (lf 12282290311) (lf 11677319184) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866527) (lf 7822230229749414133804) (lf 140200551866527) (lf 140200551866527)) (node (lf 8255266859) (lf 8707908114877520871436) (lf 8255266859) (lf 8255266859)) (lf 3195187))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 11208532105) (lf 837768490630152208) (lf 11208532105) (lf 11208532105)) (node (lf 7084410014100092207262) (lf 9150404810258172526636) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906726059) (lf 90169483231246) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 26941189349415) (lf 9371657641756916432920) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 9150449850652492824628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957257) (lf 1335324) (lf 5435957257) (lf 5435957257)) (node (lf 102816485367955) (lf 864777994168942620) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108004269683425430) (lf 138555109113976) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1121531563521933528) (lf 129754318340146) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959676955) (lf 13826023502) (lf 3959676955) (lf 3959676955)) (node (lf 11511308769138242387992) (lf 7379472335485979164702) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1925351) (lf 9002641686692668473352) (lf 1925351) (lf 1925351)) (lf 70926889590849))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 900822184887795728) (lf 58827831877675) (lf 58827831877675)) (node (lf 17181450416) (lf 6862999539014284247086) (lf 17181450416) (lf 17181450416)) (node (lf 130307833233580) (lf 91269397528596) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7453250302387237781643) (lf 95668450738192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585039) (lf 9150368770466037219352) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 7600923349557583544374) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664576213) (lf 96768432144426) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 1144001175226703902) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 864786790262095900) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564270233) (lf 1062965519932293132) (lf 14564270233) (lf 14564270233)) (node (lf 16846315707) (lf 1153029265336860728) (lf 16846315707) (lf 16846315707))) (node (node (lf 104464276209806) (lf 837753097467133968) (lf 104464276209806) (lf 104464276209806)) (node (lf 1126004372998078634) (lf 7084360459103108497438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564517) (lf 127552476479496) (lf 7852564517) (lf 7852564517)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 16643981328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 140203773255855) (lf 107762072190996) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 43432789811215) (lf 138549404860432) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384971407) (lf 9150404799263056248856) (lf 131403384971407) (lf 131403384971407)) (node (lf 942163) (lf 7822284280641524072506) (lf 942163) (lf 942163)) (node (lf 9298276040562678857908) (lf 9445804915917683802154) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 1144009973803499566) (lf 1237015) (lf 1237015)) (node (lf 134152566636692) (lf 864791188308672540) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056395) (lf 14161330214) (lf 2056395) (lf 2056395)) (node (lf 1153060609606975724) (lf 134154378182736) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 417827) (lf 138546786828304) (lf 417827) (lf 417827)) (node (lf 34638576148527) (lf 102265185058846) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 900803493189877784) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754491495030974873608) (lf 9298086850338686091310) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315726385) (lf 6494019616045590200356) (lf 7315726385) (lf 7315726385))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 9298023787849274884120) (lf 4362477585) (lf 4362477585)) (node (lf 778329) (lf 136352327729216) (lf 778329) (lf 778329)) (node (lf 2039929) (lf 8707718983484380266544) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 954870335869190202) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161174) (lf 13422362652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248755921) (lf 15973638254) (lf 17248755921) (lf 17248755921)) (node (lf 140204578889919) (lf 8781713156148537688168) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 99517413499013) (lf 837764092583575568) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691372719) (lf 138549069316126) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904835915977) (lf 1062926485121597452) (lf 136904835915977) (lf 136904835915977)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 1116991671687872528) (lf 15637733513) (lf 15637733513)) (node (lf 1581121) (lf 9150422824656682041388) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 97866064740366) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 6862963498122637312024) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 136351522422836) (lf 13893197963) (lf 13893197963)) (node (lf 66528306159701) (lf 9003056033251550101540) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 116561319460892) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 1116979577059786780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385241) (lf 950340894362599432) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 9002947954557074407474) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550627475) (lf 16913031292) (lf 12550627475) (lf 12550627475)) (node (lf 11584834533905444192282) (lf 9371720695450234617886) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990891) (lf 8707529810309797806088) (lf 1990891) (lf 1990891)) (lf 17249067261))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1135009369000722448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 9297969756748374245422) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 9002776801278559600660) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 100066497314832) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155307) (lf 6862999526919656341528) (lf 105015240155307) (lf 105015240155307)) (node (lf 936862535504150670) (lf 109963377180726) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028053) (lf 9002812842170206535722) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108257235091) (lf 11544059948) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363446580124630417428) (lf 1135002771930857500) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 680011) (lf 950349691261059092) (lf 680011) (lf 680011)) (node (lf 70926889558125) (lf 1153051255569743928) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2080612369) (lf 1134990677302771728) (lf 2080612369) (lf 2080612369)) (node (lf 9224227823600260169882) (lf 9297969747952281223198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 140746616209416) (lf 15638241477) (lf 15638241477)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1135020364117164048) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 7600923345159537033262) (lf 15503794375) (lf 15503794375)) (node (lf 1144045712696787118) (lf 134150351650836) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 81605370723237347941498886) (lf 139651063988240) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 7379535382582227583000) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 9150485882748046737466) (lf 1728659) (lf 1728659)) (node (lf 8523800691) (lf 1044931877552980016) (lf 8523800691) (lf 8523800691))) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930791) (lf 1144014369366392860) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 116010288349232) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 140753058660456) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1466531) (lf 810734797835190288) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 9297996769550045495326) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577847527) (lf 8707610877302113878028) (lf 16577847527) (lf 16577847527)) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 1143997876691763224) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 6863008549512073887796) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657903697) (lf 8560081973902582349860) (lf 8657903697) (lf 8657903697))) (node (node (lf 1140973577) (lf 1144021517937393688) (lf 1140973577) (lf 1140973577)) (node (lf 12953460911) (lf 116558433779736) (lf 12953460911) (lf 12953460911)) (node (lf 974871) (lf 9371873836529263165504) (lf 974871) (lf 974871)) (node (lf 66528306077753) (lf 8781587024572645507120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825410057) (lf 12886237248) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558581) (lf 13825064988) (lf 35737953558581) (lf 35737953558581)) (node (lf 17181671632) (lf 1071972722542493758) (lf 17181671632) (lf 17181671632)) (node (lf 1153061709118619838) (lf 9445831971600308535400) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10846928735012479320070) (lf 1135001672419213328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 140200686117039) (lf 9298113863140357341214) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638241481) (lf 114358605185036) (lf 15638241481) (lf 15638241481)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 15637815433) (lf 864791188308672528) (lf 15637815433) (lf 15637815433)) (node (lf 4362543153) (lf 113261241024556) (lf 4362543153) (lf 4362543153)) (node (lf 8389501035) (lf 130851414065166) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060943) (lf 9371720692151699734552) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 9372062981116543303732) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867061) (lf 97867675353126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403111059) (lf 810737553727979550) (lf 10403111059) (lf 10403111059)) (node (lf 8929061901273685835922) (lf 11543085084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777877) (lf 14161084424) (lf 1777877) (lf 1777877)) (node (lf 8255266875) (lf 13153894456) (lf 8255266875) (lf 8255266875))) (node (node (lf 10478164980977407000588) (lf 1144052854756982908) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104749883086422042) (lf 7084333437505344225310) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1990819) (lf 93467615510536) (lf 1990819) (lf 1990819)) (lf 17249067201))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664843) (lf 1116998268757737488) (lf 96218878664843) (lf 96218878664843)) (node (lf 11953940559313576148996) (lf 100067235512366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449731119) (lf 97866467393556) (lf 7449731119) (lf 7449731119))) (node (node (lf 94567463469188) (lf 105564055535632) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155279) (lf 9297969744653746339864) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 138550679928886) (lf 1712209) (lf 1712209)) (node (lf 139104664461525) (lf 104465013653546) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 1144008874291871788) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741415444) (lf 864790088797028380) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825608356753915930) (lf 1153037513016737812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020102025499227553884) (lf 130854635290686) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 4362330129) (lf 95660598853648) (lf 4362330129) (lf 4362330129)) (node (lf 35738356244511) (lf 7379517371482252951582) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676901) (lf 8707502790911056789516) (lf 15906676901) (lf 15906676901)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 1144052852273938448) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503777927) (lf 109962840309806) (lf 15503777927) (lf 15503777927)) (node (lf 7449976913) (lf 9003056024455457079316) (lf 7449976913) (lf 7449976913))) (node (node (lf 96217938911367) (lf 819744752580083736) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 9150422813661565763608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 139650460008506) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 104465416306736) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 878307492667850806) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 1135009369000722460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810645) (lf 1071972721737187378) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186097745982) (lf 134156391448686) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10773348923200854310916) (lf 900806791724777488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216672799) (lf 7600923336363444011038) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 9445498654650347634700) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 6715326495137909162008) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9297978767246163886132) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380159482652917808) (lf 11006312484) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 5435957263) (lf 98966985670684) (lf 5435957263) (lf 5435957263)) (node (lf 32439284441139) (lf 9298113859841822457880) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023641) (lf 9298276011418640646208) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445950812216) (lf 9445777897618454413360) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972861642219094152) (lf 1116998271643877440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023607) (lf 17046683676) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 1071986467847127148) (lf 876647) (lf 876647)) (lf 2105473)) (node (node (lf 12282355879) (lf 837765192095219728) (lf 12282355879) (lf 12282355879)) (node (lf 140200551866551) (lf 95669054717996) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315742795) (lf 134149814779916) (lf 7315742795) (lf 7315742795)) (lf 3457327)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 127555161342088) (lf 1116992771199516688) (lf 127555161342088) (lf 127555161342088)) (node (lf 140750441922736) (lf 139649520484396) (lf 140750441922736) (lf 140750441922736)) (node (lf 139104127639725) (lf 90169885884436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 107212584452112) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 7084333434206809341976) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300615) (lf 9297996782744185028662) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 129753513033766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 1144008871808172060) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777865) (lf 950357387305697292) (lf 1777865) (lf 1777865)) (node (lf 16980598971) (lf 15972810808) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 774702701744422928) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 9297942726354516951070) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258149) (lf 1062924286098341896) (lf 7047258149) (lf 7047258149)) (lf 17249018049))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 1135017065582231568) (lf 129205167055019) (lf 129205167055019)) (node (lf 1026937276696404162) (lf 7084387489496965791790) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140203773485231) (lf 1062930883168108564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 94567463469188) (lf 1335312) (lf 94567463469188) (lf 94567463469188)) (node (lf 96218744414351) (lf 7379517368183718068248) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 9372080996614564446262) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513076) (lf 129753781469226) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954862087250813074) (lf 837765199141748782) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 1116991671687872540) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 1062965521542905892) (lf 1810587) (lf 1810587)) (node (lf 139105067245805) (lf 140750642741316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362280977) (lf 105557411463184) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956087) (lf 9297978755151535980574) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 3293455))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 810731499300290584) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 136351119769646) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944113) (lf 9445804903823055896596) (lf 7449944113) (lf 7449944113))) (node (node (lf 783713206178758790) (lf 878307490654584856) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477615) (lf 105563317338136) (lf 4362477615) (lf 4362477615)) (node (lf 8117540287063797563540) (lf 7600959383852160712768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 129754184122416) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 1144021519950659638) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841239) (lf 954868679756480540) (lf 105015642841239) (lf 105015642841239)) (node (lf 1040479) (lf 14161526846) (lf 1040479) (lf 1040479)) (node (lf 141304358985967) (lf 9445831948510564352062) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15369347237) (lf 1134993975837704208) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405495) (lf 9371810767442782191646) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047274569) (lf 8781442889593360089100) (lf 7047274569) (lf 7047274569)) (lf 3162407))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 1062946280693907596) (lf 86871619387416) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7969930299079227113608) (lf 7379562419573154644020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 111830139851395719213236274) (lf 104464611000356) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361882121) (lf 105564055535644) (lf 44531361882121) (lf 44531361882121)) (node (lf 92484965266054652776169490) (lf 774706000279355420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728663) (lf 138551887888456) (lf 1728663) (lf 1728663)) (node (lf 141303956283625) (lf 9445804919216218685488) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118757524668552) (lf 1144019869408149568) (lf 118757524668552) (lf 118757524668552)) (node (lf 66524279119897) (lf 1144050653250650140) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 6493884492663606050824) (lf 1925349) (lf 1925349)) (lf 8658083961)) (node (node (lf 15503646887) (lf 1116988373152940048) (lf 15503646887) (lf 15503646887)) (node (lf 105015642808479) (lf 9150395803058917769260) (lf 105015642808479) (lf 105015642808479)) (node (lf 7181262891) (lf 9003056020057410568204) (lf 7181262891) (lf 7181262891)) (lf 3391797))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 864790088797028368) (lf 15637733541) (lf 15637733541)) (node (lf 9371810785588751548590) (lf 9371765739143089799212) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16846282987) (lf 91268994875406) (lf 16846282987) (lf 16846282987))) (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34637904994347) (lf 6420241640352802766872) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 9298023803242437673012) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 130852890460196) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 548892) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213615283) (lf 900806791724777500) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 139654620758136) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 130853829984306) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10671579283) (lf 14228414548) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 94568603549726) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 6493893499862860808200) (lf 1990887) (lf 1990887)) (lf 8658067521))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 32438747488267) (lf 12482723856) (lf 32438747488267) (lf 32438747488267)) (node (lf 565315) (lf 7084360467899201519662) (lf 565315) (lf 565315)) (node (lf 138554371817644) (lf 6567806583544469602324) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1155085) (lf 107214061027344) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9297942723055982067736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717199) (lf 9150449851752004452406) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 8707655929791062081578) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83417800140907063963435012) (lf 1144001175226966046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 11677319196) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711884953) (lf 1098994316951322636) (lf 16711884953) (lf 16711884953)) (node (lf 16846250171) (lf 1098992666072973368) (lf 16846250171) (lf 16846250171))) (node (node (lf 104464276177038) (lf 864774695634010128) (lf 104464276177038) (lf 104464276177038)) (node (lf 1126004372998078618) (lf 98966650126366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 129751499767816) (lf 6778560549) (lf 6778560549)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 16912449552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 9371783754641110941742) (lf 5302198343) (lf 5302198343)) (node (lf 1144045712696983758) (lf 114359142055956) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43433863553039) (lf 138546787147792) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 9297978751853001097240) (lf 105015105872015) (lf 105015105872015)) (node (lf 1745107) (lf 9150449853951027707962) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 801737494453698608) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 837768497676632116) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 12214255644) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 1071972720931880998) (lf 1663131) (lf 1663131)) (node (lf 1153060609606975708) (lf 129757942218856) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1351843) (lf 139646432673808) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 7600896314765679738910) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577798375) (lf 7231862344203410636812) (lf 16577798375) (lf 16577798375)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292621) (lf 10200776728) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877768) (lf 9298276001523035996206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8657936465) (lf 93469494558756) (lf 8657936465) (lf 8657936465))) (node (node (lf 1140973581) (lf 1116999920173121560) (lf 1140973581) (lf 1140973581)) (node (lf 11215908654132681342992) (lf 9371810764144247308312) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 974937) (lf 138551351017536) (lf 974937) (lf 974937)) (node (lf 66528440295481) (lf 8781505959779352690736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677893641) (lf 1135014320964337722) (lf 1677893641) (lf 1677893641)) (node (lf 1107986125593821334) (lf 1117002666804314140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752254075088) (lf 16376291444) (lf 140752254075088) (lf 140752254075088)) (node (lf 140204578824383) (lf 9003074085033454960744) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526040113556504708) (lf 11543085072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691372703) (lf 139648580960286) (lf 106115691372703) (lf 106115691372703)) (node (lf 16712016103) (lf 1098955282677432332) (lf 16712016103) (lf 16712016103)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 1135006070465789968) (lf 11879620745) (lf 11879620745)) (node (lf 4362592313) (lf 9371783753541599313964) (lf 4362592313) (lf 4362592313)) (node (lf 15772246187) (lf 9529917454) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 94568200896536) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 138550545711156) (lf 15772246155) (lf 15772246155)) (node (lf 66528306159669) (lf 9445795905419894161444) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10134659219) (lf 136352529055772) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273753084066) (lf 1134993975837704220) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901705) (lf 950350789967396872) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 9003056040948131495986) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 6641611579735509680158) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (lf 141304359002305))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 1144016568389681168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 9371756733043346669614) (lf 1663171) (lf 1663171)) (node (lf 8523735143) (lf 96766955749396) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 107214597963792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 7084360455804573614104) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656526) (lf 9298059833138968330294) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104933028021) (lf 11408965674) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741530148) (lf 1144009971319816220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1007699) (lf 950350790772703252) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672658419804) (lf 1153055653616320568) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362330141) (lf 1143997876691730448) (lf 4362330141) (lf 4362330141)) (node (lf 1564735) (lf 9371756724247253647390) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 6493893502061884063756) (lf 15638241445) (lf 15638241445)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1117009263874179088) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 9150449847353957941294) (lf 13490512007) (lf 13490512007)) (node (lf 1144045712428351662) (lf 140747421515796) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 96217938911371) (lf 107212584484888) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 102264782405656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 116560715481146) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 1062946276330897456) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691175943) (lf 1144013272338382900) (lf 3691175943) (lf 3691175943)) (node (lf 34638307680295) (lf 864793387331960860) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 14161412144) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 130857722298476) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 819741997224149008) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 9371783745845017919518) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040911047) (lf 6494019602851450667020) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 6346391613663047041048) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 7084369478396991160372) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657903665) (lf 8707655926492527198244) (lf 8657903665) (lf 8657903665))) (node (node (lf 26939175854089) (lf 107212987154460) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 138548666662936) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038938879508502) (lf 9150539929242110165056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621024313) (lf 8707908134668730171440) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 14227767324) (lf 31339772813337) (lf 31339772813337)) (node (lf 17181638864) (lf 1153037516237963332) (lf 17181638864) (lf 17181638864)) (node (lf 1153061709118554302) (lf 9003083094431732973676) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10847144912193109418018) (lf 1144008871808172048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 140200686117023) (lf 9298275992726942973982) (lf 140200686117023) (lf 140200686117023)) (node (lf 16712016073) (lf 127552744914956) (lf 16712016073) (lf 16712016073)) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 96768164659336) (lf 900819985864507408) (lf 96768164659336) (lf 96768164659336)) (node (lf 11806492703664705568816) (lf 116559775957036) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8389501029) (lf 134149948997646) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743847) (lf 6641611576436974796824) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 9372080995515052818484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306045013) (lf 11140530214) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 864780749256523806) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 954857684640038940) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 1062965519663857672) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 13959299128) (lf 17114833147) (lf 17114833147))) (node (node (lf 4228112399) (lf 1144052856904466556) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124557991190806554) (lf 7379481342685233922078) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8929278100447367282850) (lf 96766150443016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050873))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 1135012667535654928) (lf 102815948431499) (lf 102815948431499)) (node (lf 11953940565910645915652) (lf 9150404811357684154414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438291535) (lf 8707664924895688933396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9463480452) (lf 107215269134352) (lf 9463480452) (lf 9463480452)) (node (lf 131404458762415) (lf 9371756720948718764056) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465225) (lf 139650191573046) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 107763548586026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 1144021519279570988) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 900818886352863260) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 950357388916310052) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 134153170223166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946361873) (lf 98959536390160) (lf 1946361873) (lf 1946361873)) (node (lf 69823350956091) (lf 100066161770526) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547845) (lf 9445372553860781031436) (lf 16443547845) (lf 16443547845)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3228003) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 711652306021744664) (lf 59926403964941) (lf 59926403964941)) (node (lf 8486430125394151096454) (lf 9150485876150976970798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976881) (lf 9445777882225291624468) (lf 7449976881) (lf 7449976881))) (node (node (lf 113810124955783) (lf 878301993096364056) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 9297996766251510611992) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 9298276008120105762874) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 107763951239216) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 954863187500105782) (lf 12282175639) (lf 12282175639)) (node (lf 93696104703966975552176150) (lf 1144016568389681180) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2072797) (lf 1728568) (lf 2072797) (lf 2072797)) (node (lf 115457138711701987074490430) (lf 140753461313646) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10773348927598900822020) (lf 10603446288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 69823216607263) (lf 7822284265248361283614) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 792728653582860428) (lf 6862900447727854010392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107668971721) (lf 7084387492795500675124) (lf 128107668971721) (lf 128107668971721)) (node (lf 13577380158383141290032) (lf 1044925280483213348) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 44533509398543) (lf 100066497314844) (lf 44533509398543) (lf 44533509398543)) (node (lf 30240126951443) (lf 9298275989428408090648) (lf 30240126951443) (lf 30240126951443)) (node (lf 1777815) (lf 9372062987713613070400) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445145505848) (lf 8781713125362212110384) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118757524684948) (lf 1116999922857476160) (lf 118757524684948) (lf 118757524684948)) (node (lf 66524279136281) (lf 1144027563506122780) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 1099008065611399276) (lf 942187) (lf 942187)) (lf 70927023841401)) (node (node (lf 11745419399) (lf 864786790262095888) (lf 11745419399) (lf 11745419399)) (node (lf 105015911243935) (lf 6862999537914772619308) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315742763) (lf 140746884644876) (lf 7315742763) (lf 7315742763)) (lf 3211569)))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 127555161325704) (lf 1135007169977434128) (lf 127555161325704) (lf 127555161325704)) (node (lf 17181450430) (lf 9150539918246993887276) (lf 17181450430) (lf 17181450430)) (node (lf 139104127590573) (lf 7231862348601457147924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 13086457872) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 95667712540696) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 9371783759039157452854) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 130853024677926) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 954870333990141982) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 810743593928343580) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040025) (lf 116007872430092) (lf 2040025) (lf 2040025)) (node (lf 17114816755) (lf 16375513144) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014031999119) (lf 783709901133381648) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 9371729702649489375262) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 104462731952136) (lf 7315693637) (lf 7315693637)) (lf 1157564759124410560))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 1144024264971190288) (lf 129205167022219) (lf 129205167022219)) (node (lf 1026930679425286276) (lf 102266258800686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773452495) (lf 1098959680723943444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11543879812) (lf 548880) (lf 11543879812) (lf 11543879812)) (node (lf 131403384971431) (lf 100065759117336) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448521) (lf 7379562422871689527354) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618382004) (lf 130853293113386) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7822230218758660702340) (lf 878307492130979886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517749035156) (lf 1135006070465789980) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728715) (lf 1071972720797663268) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 127557308317776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 229392) (lf 303139) (lf 303139)) (node (lf 35738356146207) (lf 9371765731446508404766) (lf 35738356146207) (lf 35738356146207)) (node (lf 7449944167) (lf 9445399575458545303564) (lf 7449944167) (lf 7449944167)) (lf 3195157))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 819738698689249304) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 138550143057966) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 9445831925420820168724) (lf 7449747505) (lf 7449747505))) (node (node (lf 927837190347636870) (lf 900827138058944536) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719377) (lf 7600923333064909127704) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 9371846814931498893376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 130853695766576) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322675) (lf 1116998268757737500) (lf 135802505322675) (lf 135802505322675)) (node (lf 778271) (lf 14161576004) (lf 778271) (lf 778271)) (node (lf 141304358985919) (lf 8707908152260916215888) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12148056197) (lf 1144001175226662928) (lf 12148056197) (lf 12148056197)) (node (lf 106115691405487) (lf 9298059819944828796958) (lf 106115691405487) (lf 106115691405487)) (node (lf 8121032805) (lf 97865930522636) (lf 8121032805) (lf 8121032805)) (lf 3211559))) (node (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 7822131139562495524888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 105565196386356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577896691) (lf 107763145932836) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288473613) (lf 107215269134364) (lf 3288473613) (lf 3288473613)) (node (lf 92487031301390908245950482) (lf 810734797835190300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023623) (lf 138552290541646) (lf 2023623) (lf 2023623)) (node (lf 9445854497302812360920) (lf 11945836594) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 1144052852273938460) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (lf 70927023808577)) (node (node (lf 100617059360903) (lf 1135002771930857488) (lf 100617059360903) (lf 100617059360903)) (node (lf 140200551833775) (lf 9371756731943835041836) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p27356 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd2869c4c30242434a09bc137025e0092874c15f031606a2873c5590e9521062a7884086c7221443a436186c2140c1b150e58f92214c44548418e1a1b24261850b0d262102871c70f21c31a5439950df8dbe436286ec15721b7146c0bb50d98f1e42e286bc53b0a7a0e9a86ac4c321a71a4c26b502387ea408a868c4a501c1433e29e90689083135c4208845110a214c43a889311161bc43a886510e5d43367d18874a1971b2482350c98a4a05da863c355218b0e44403c8072187221440850c1807a02e2402c891100918f631e90bca17f418443950bd8db21b742cb4825904e209285dc897107721a441d50b98e2e1db27c2c6cb06e23e1285bc553216b1a4c39950b38a06068a858c79b215142be17a817ca15b0fec7c450ab8f1a42a62ab856a89bf04d426f50a78a1e178437b50a59ef20092851c6d70e0542861f3909f00b6069a84fc3e720d640a484ec1870049426e281909987c23e2284bc55909bd3f362638fcca12b0094849c1890341202643c8808a1231b543688596a11f1c743a35035a06a223a846c3ef0eda15240d1508b8e421c7c2cb508989961c7c3445087853a3b7a842c72307f61dca841c4c709bd420626384daa0ff17fc80d507d82260c3283dc5570e8d41e631e86410b2d41de35186b10b2d41d618083a2a0e71c3c399507185ea3c0a837c52702ed41b61b78354a0d70f9c834c15f0345419e29386aa9017209c4055065a0862102831c60504894186448888ea0bf1b5c0af905d86020d9282dc55d0d9e0ef43a950598f3a107a82bc55d0d9e0f543a9504f8a32155482750558d9e0ef482350538896120a828c8851105412e443904b09ad210e421873310f2221a827c79d0ad54136293903aa09721e4421504987e6057c7c450478aba1c343bd90310ea641164419043910a224a820c7230da61e4c1f1876ca06f147c81b503f8a3e1db481ec53b0ad540ee0a98176a07317143b546ab82ae05da34fc69f0d56165a3e7c8530f9d1f1e44287c6a06f155c3cb856aa06b224440e503382ae1b7c1b250318ef640be3868732a05b054c7c4448f831e123c2a5502b8a321c0a814c1890345075601d81d48fbb1f7443e87aca04f17542e98504a04b182c32450238e46408636f876ca03f011405e501d812e02d280dc5a90c4940661348fd2a02f181404b826f048d40562d4862085430d342e182a0a02716c43144ff98142152a7e4c0971f9102fe0e68ff8817702ec00580be9fa317443058fd1040140460898138a017073480547eb8b6e1af22e7c5cf095915ce2fc829d011e08b22b8c057053206fc2b981f10ae215d40e99003201115ce0df87dd0fbe21f443f87d10fd6074c2b99008a01f018c282500d835a298a805c11306763f2a804c08f053208b2150c1bf054207ba803c0090271400604e9000886f109c21b50059ef202f2801c7e90fa120b6428882ca0030abc1224fff8fc21f427fec04502713fee0e685850b1a080400a83149ff3004c00d82010b0e0c527fbc5170a093fd60898709809a13640a047018e0213d43844ff3831e06340124ff181fe0b9a7f7c58d0c911e863d080069fdb0af403282450b0a08027f5c18d074d3f962e28fe48f471e8c0034fe98b6a188a0cfc19f01b93f9e306854a8ff3109c2d184d1086d1d3643e87f88e8b1d1429d874c815f03fc057406b80d614127f2c7630c91110e21584429f7f071c7df4f73838e3dca3f0c87d0fb91e963d287e090b71fc43d4c5790f52216a7f1c42d00ce12a42e784569fc318847efc6010c06152a7eec7df1fb721fc3f547b58fd21ed27ecc42b009e16ec21f4fd78856013c2dd84409fab10ac02785bb08851fa643e87e89fa7181431247fb90fe1fea7e8c01304893f3e27b83688f7321443dc4fcd8aaa137a415c7b710e220aa7e5c68306253f2615682409f8f09c47e2c04701691f5643887d49f872e1c0d78b149f83183c05182469f7f16e43418313001a079a42bc7a510ae15e27b9c30d061e00342bf81e68c57155428a85688c4f189c2be862a9edb070c02b829903e1038e2e285f081c3038400980e29ed31a0c19c86c099f733ec25e8fbe99f73efc25d8cfa9ecf3d9c7b44a4f941a293c34e8a509ecf3dcc7b386531ed93da67b98f689f7f290425b8a3a9f7b01542e081f09ee73ef433086511ee53ef67b786591ee13eee10e82170b5e17c27dcc6830b561aea7dbc87710f220827dac4c70a2a1412730c1c1037e070c7304fb38c16192a7d8c399062a16341244faf8c1a09127d6c3ab1f571c9c39285969f533e4c0d484858312009223fc48509e611fa304c6090c0e152a7d3c52502f13e96292817a9f472214420483d83120292246c48d09651eae3d5883c9f4304d40bc4f9f8e3a3e7611983a89f3712fc22584b09f331c8c3b74f978aaa155c5f64f958e3a1d2a327c60b0491193632785850c990e96293817a82fb060c1c8417382fa13dc0b943a3874a15241d14f9382b2061c0d44f9183ba17b410c4f8f859208027c6c5ab0be13e2e30e861f0b2d3e260c581a29f0f0db41d88f8585ea0d527c1c08509013e0617a83309eff144c1bb86f49efb196c32a8f469ef73df47bd8ca706de32127becae3158a0db45594f7b86f20dcc6394f79812a02642a54f7782260c426c8c1bf03a936066c88033005a36026c8cdc7005236427bac045016d) (q (ReplayFast.packedGroup 6 0x476e01291d9831203440d051d78c621c34830919d0eaa03041d781a6a3ab22140b951d388ae14128e8c1251c9d473e042817aa39b14840bb51cba19a1bc28dbd11709de119c0a291b6a3931afc8e3c69d024a39328e2c5ab1f1a470e2c386bca38316dc21e48178722205c44651bf8f221e9a8dec6810d7946ee3918772a37313fc24151b780de05ea8dac5c91f1946ce22584aaa363055c0bd5009909e445c80451af858a3eca8d6c1a92357033c06a8024904f019441351a98da61daa8d3c49b01de19d2344c30b0d114696367914ea34717ac2cb4fb9867e3ee41a251a18a0605ea8cfc15302f5467683088370e1a18c43a884eb0935466e2ff8624a333017c10c519788621a2c84050218f1a40828cac401034543ae87584d6a32715740a486cf106a22643a85191892e42ec3a8518f910a087a8c6c0930171462e28e8568a313153c091869d09ad461e0218086a30b1b7c2008772a3071e0c38691738d9245ca8c0c3fb22f545fe043917d802a04e28bdc7230ed91f3641d87cca2071a2c88151798c661d528bbc70d0ea145d627686f4a2e718c43a8517189fe1c1a8b7c3fd213d45b62988750a2d708ec1d451699126414485051658a2645928b3c727200145961be911ca2c71c343648750a2c3415c85f8f7ea2bf00fc043515d803604e28adc5ab1f1a18262c386ba894f18242538490a2170ddc885487d82c221f28acc51f0f2e159a6cec1671b39455e4028f84a2ab126c85d875490d7145485547ab8f5621aa8a9c15900494546364914f8e1a1d4a8a6c5470965452e0d0818b080d45262db843e8d8b111c24d46bf8d8a15fc35f51478b3a36428a2c1590235450e38b876ea283001c2bc513f8e221d4a806c78d201944f63c69022a1f716b421f50a18aa641ca84fc1f506d1402680486f0a063013c2dd81e6a01b1b7c85c500989d6118a7f6c7170ed53f4619b820706cd3f2618083609f63013421f4fa18c660f4c3ab4f8f83ea0d82448c6d70e09221601f804309b921fe030850490fb056c0124439898e10e243cc77d21f521de0af909e90e3057c85048418efa2102437c1b1201921b60e68fb090d30db47c041d58b4e0752430c553206121760e58fec90b3099c7e4485583824022429c1cb1fa1214628d8fa083db07040f6482783923e3a17fc1c505fd0bf60e282fc83e307040f841ef838207ba116c1c3045908ae0e1822a845f070c1174231838608c221ac4270869074e0df81d289af130c26b44d38986134a3a9c55d0ea506662af81988eab15743aa47518aba1d423acc55d0eb1126e2ad849a892f156c24b44998ab612620ebc1bf03ad07460df81d0902f209c40b4803904e200a29ac8530a6920d642988348f93214c3e447c190e21f023d8c8710f61212e43f884a8f4721fc3d1482990fe20a23dfc87f0f7d1f4e43f87d28fe721a43f944ef90f213ba427c87910ed1ffe43c87fe909b22144264849910a21223fec8850ff919f6448867c901f2244407481b90362172417c81b105d122642884888f7b21443de47b390a21eca40cc86110312036430880c8f8721843e147a190fa1e8233ec86d0cf92136437867c8af321642bc484b90aa15e229ac84f0a692126426853489df21242774835909613ba244c835091120ce4198488a27717040f9c1c103e544e61cc82430b1a090400d8312a26f054c0d147578aba1d5a7bfc6cb1efd444e2939112a0fb073483e47f980721fe22b9c1c30ae540060e590009ed316e47b44fcb839a3f2a7dfc3391f7d3ebe0e58fae8c9f072c32741e7838e079a21ec42b0879110621584408d13132c344411b899a046a100c1c9040109060e5824089bb131c26e44e1898e1382248c42f092110fe215843e88af10b422b424983960922121c1cb0485091e0e58246848b072c1224313839a0c4a18ac1cd06290c460e68310861b0734186430f839a0c3a7bbc1cd1eed44d60ab83a4a1d30fcc87450df87d2437a844c6d92111405e0e590169f83072c7e0513382a205d2898c51d0ad544be28f856a827f005409f512d83160fdc0d2512ba17e1bd281cc401219d1b7636e9038a0431c5c81051298a0605da893c44b0a0944963458704a20f0ca41958e74a0971a748254831a20e20c2825c4c30aa6412a891c845111544860ab8178a0971ccc092904aa1a7144c2a990d2a23f1e7c2b5511d8d921ddc38685530d2a220c399511b90ea1bc286ec13521b93ede7db8416a06b40d420b51198e361c642cb511790f220c23e5c8270f9544560dd81b91339223e37b8873112215744478752a0871c442ae83c90d9e1d4a408d0431021444e36b8706a2231c441e490aea21f1abc380510d8f1a136a885c6cb0ded137e28d84dea043100481044d58986135226dc557220110e626d84390c4944262238466a20f21e443250978a32425a882c1c706811e9e3698702800f001c42887a6a1eb0fd487a44df8d6e137a881c4c3023a135a422c85310894406290856aa1ff019c06f4837912220da87ec71d0d5e1d1a87dc55d0d9243ea831c1cb20c543ee31986750eae43e68308862a12f131c84b50f78986142c09286990aa2135a433c86910cd43d61809032a1e71b4c3b650f187f640b284bc6ad212d137e263855909bd1fd643487f4a1df131c26f48838dea0d8e1b18882a1db144c2a984c302421a4c26b90eba19a) (ReplayFast.packedGroup 6 0x1ecc3ec53458b0a18929a1c23500494d060d58922a67f0f9420d5327a64e2f7299ec3cf19314cee2fb822ca6730f5c6655337989a03144fb533585de106a2fdc0e500a601ca29ac5fb0bfa14d439b53338dfa1aea998cfff26414cbe1e183bd076e2ec2996c3d507922f02995c19701954ca602a931ca64f0f1c6655325869a07ba0f9c05503e54c8e2fc822ca643015c151931ca63f05b4039531d8b8607c298dc9a713a606ac4de5223813a193a173d22305cd4c6601981d0a62f149c3834f85864a3a22276c3cd07ae2e0a1a9c1251f090d461a984ed06a1494e0b79252a62b027415e82449b2300b46c853138c0a09a4800531180663642987c4731fb1488e911822ca61b0b14122530b811a0a14116480786de201a984c6c90efa1d42983c68306213c0601e92b29cf316ac2e2860b1f1a1a842cb4e739cf20c9418d8e729cf339e418f8f00a60b17fc31045198a3215643569080a2a31ddc8a853038c5a12ca23ac4750b5a010c22053018b5216c437f52ff8222026c01251f58e2247d2804c50f0bc2402297ecdd71cd6097c76e52fb8486092404b8280a5f3010c2d68475087d4bde30285b504da189297ac26b1f894a563649294a5e70ac412252f185d61082977c55908854bb62d985b70e894bae3059204a5d33a0c6f782591db54b9e00d8310a5cb39c475582531bbd4b8e74082531bd94b861a2811306294b3697092cd1ba209546e252cd84ae4b32970cdf11d0a094c75e52df84ae3d0296ec00b003604ea96dc009002a04ea96cc01f002202f296bcf331d6a095c6f44dbd806e00ec0198dbca5ab37843778df6a5a737dc1298ec290071a6440152d19d0237b412c8ed8a59f02b450c52cd84be399a965c3891bd14b2600780b4908f0afc9624803a1ee0494423880306694b1e15892c58c16090a961c07f258301e4012528197564a045dd50d9a1b213d485852bf8036050295ec0450281209e2e88826a577155428a856aa573171c37144778e9e48c423b52b795aa1a5456b516783160e9c1d19167034944fe364913e81a3035c0688024a56b0124959c093016d4ac604b80b6a55f012c02784dca55b160c007859502721af48414c8f991e18645fc4531839a072c1d18946892f14c424b52ab834e151c28084b2a553213c853529f8a2a155494e86831eee4a7a953c683254b16c435e52a38a2a155494dd0812536420a950cf8b0e914a7e35e85b709b94a76841908102264a6e0268138a53314ec29e83a883f307e42eb52978eee1c3494ac6f5217e1d42949c009016d4a468138200a51f16142f84485808a012426e415da506069c0d2815d09094a3685e8770a47b011c91e528b8126037a31ec76d0c7a1dba944c18b03494a1e2c686c0a453410c4059228a50b1b2c4415283830e05640d1528185ea2f2a93fc82f086945160c39144a4fb06143878800a4f70f840d2527982b2426293bc6f506c61ce293ad0f7024a3e02939d1111022410a938c03d016d49be11983a2a4db1e0c7ae526b831a0c42934c12314d1454e3438310a18b05748a9480185ea0f1c862880095d3142c2878ae8a11b1e5484652678d961b245a6508da16615ac27a84f7211949963be9266a16714f429d83ef21664992933c78314a949961f7876ca1db1e0c876526381b60692400c14d100149862c68624a4bf0bd41e38f028f9b1f340cc4f858d3a3942400c3c71f0914d629a888a8663135c40083309f0320047c0525d8d961b2465e525b89ee15aa441c6951105495692a925d24b63a9292ec24d04b2374292dc2531bad495673592551ccd4966126825b1d79495e12a8edca4ab093c6e25253821e058a928c5870d8104fe004813ea49f012c926c5b903cd492e92583d7079a2ec2925cb91079e30c2924d24507920f545c952478bc221e2922c3d1078a0f4c5e752338d9648ca921c7190e914906026844288ef1b3c562446b88ee11ac282523f8b92171c28252338d9248cc5df520f8b56483a91ec5b504ea079a91dc6c90d962882916cab3245a2eaa91cd123205d48de0d88a46a46b1a6450752338d9648c40d88a20a2571c348958752a4631b243658ac8a45f0e9c7d783a2a45b06c4506426f84de418a7cec3df1f3948ae17782809017202c44d4801908a2002914c3c91f092bd634c869515e9489e85f904298e731cc3498c74a44b418482148839106438a403c14905ea0f243679111100e0d52911cfdb0fed488604281571f49480e901847aa1af1c341e790a1208a1d4a0a1c3dd0602435a09ec143001a04f290fc6930de948762e58200a437002c04350a38a3e428a90cd0510e65485e3198756a42b0b7c3198674a4270274012521180fa0092419c8571065217604e885ca41f16a43a250e987ce062c874830106c20e8c1d382bd013a3eba906c70d2095482e30582bf04893fa63028fe88f9b1f3424d52098a72159a903c711079a1d4a902c0970489480e0218442a40310bc2a551ff8b721aea8b0c70d0d2645828fec69d20e547ee1f686450ee147e62e2908aa3ef17142d58596a3eb0f348bc51f3a1161daa8f8c4f709ea0f7482e51ef808e079a8f6c6c90de947ae2f485ed0b2d47a62d891e78bfe165a3d3c7930f4d20b6176841c8af315e44168434a3cb0c048f1c723074d47862f78706847b08f41d4482f905e1f6a8efc63f0c76165a8eec5b3087d))) (q (q (ReplayFast.packedGroup 6 0x51463078490a2eb213c8ba544f85be2a72a26c62b15c1512e2f0867c9f9b14547e654378a3a112c25f847c98df0df41bb8c6ea77307d49dc5203a23250da8cbc4bf0896147490192108df316cc2d4847a88c7213c88b86f9232e118aa24c6df07fe1dcaa23c5e10ced511636f876aa887048c42154418f3e4aeaa1fc70d0e1e332a37ac6cb06ea1bd2a1ec5a90be150ee1a285b1271950e627d8366800f001c3f254378e921d1c3528f8aa86b160c2ca86bca38715ec8e154339cea3bfc18f8e3a902f205c83954318b02164c35e53f78af64fdaa17c5890b261b8c9da4f618b26163c2178f60a85b16042c485f0a85748fc2f8536f8b1210b42c7842f26dd50a62c1858b0392071c2f88218a1d7142c87554278126508aa12c2bb0431508e02d80dca8430da41b086db0625507e3028248a83b16c480c4397838607141cb541b80964f8a970d2e10681506604980dca82f044c18954158b0616443125413a33201f410f48798bc221e2a08d3770cfe1af42bd86e2a81f43ec7ec9198a29314547e691490a6510fe2398885087d50360518248889f113c7fb52618afe4982a05c605048d36760e381cb04ed36366c68d9ca813076413b54078f1e4f6aa02c4f509ee0d9aa01c21f042e172c7c653cb8f2a4f2a43cc2df10f142fe85f90a6a457076491550fb88e243eaa00c2ed0835435628590d4a7ff044c1b2449f893e152a9fec2ef08494fee3028620a7f316a42f893f78b0a18829fac2eb267d4fce227807d09014fc62be858d0d794fbe9f492a4a37b1a04394857d23794d4e9a983cf07aa284a397c70d0e5d4f7e2be858d0d7536360b4816d1b1939ce1ad83149c7b09cc313415b86c20da40ad831283ff07fc1b44e37a7d24f7a710ce731c7a388418c8e36a7db1b7c3b8472f8e5e45429f5c68327894fa62bf858d0c4136766ce8e3ca7cf0dc444153e58c0a090a9eac23727a94f8e2da81e6a7c3184c13e53df8b621aea9eec45309654f6e38b8748a7b3112c7fb53d784660b3a9eac1fb00494f4e06c8024a7a30f8c7cc5199a332087a9e7c4f51f9d4f369af81d92333466404353cb87c6107a9e4c3cf227d45ee1f1917aa78f16cc92053c58b721af2943c57d250d4f0e04181df042d145e11183928873145c21c53c183c20d129dfc88502e94ef61b186f290470b741d98635082e19d44338822950f0b741708a86a65f0eec1da8c9ea65b4cbc9968bcea777002400580dca423147425f905289071b842288fb48087147425f844b08f6120c0219210a7730fc47e4500d87fe403285cc78d217135c636586c91955320e6b886950d26320a6b8cc870d3233c26a8cd511ae219746ba53b79e663af41c48f04a76b10b42648504a267146c0969132a7670c1408d53b189e213f40ba411b82a2046a894c4f522514ebe0aa806ca75b07340e48366a7573b5c77084d11c5d3c96792840f082a3b52792cf1308263b2a720cf2f1c821344792532d876a4cb2485c89321860e4247cc90b121a009247bc8f911ee0092379c6f309ce1be29d4c3ff0dbe055c84f53a7868a0cfc3418314978f18c45e353a3a15213d49d153a587ee3e2292dc1a5034e14f492d53a38e2e100c3b653a185c2105a9cfc51d097e15a29cec3b707622d329cdc15f07fa069a9cbd397145e0ef450953998b1607240e585910c8e0b3a9cbc3b1076e2882996c3b1076e2efa94bc6c9252d20060c28800a33b1de48ce530b877a4cb292bc24f26153e863678fa082b305640d0524b8b3a074a7c2c3291f0949261269256a3cb492c3a79248a2170fd48f2467d8a26442a262c4c50cf92136262884c891310a4244486f836a21ba9c9c77f272511062db8440871f1c341c7525380ba494a979c60b25e54bd604b92f495d3144c57450a38f3a428a8dfc51f237d46560af9194a31314348c441d5837e075242cc1cb10b1214e15f885290831574420539582a64262299c5150a65493e29090b0867b0cf492751598aae45629c9c711076e1d4a9c8c15723994e3e31884970ea91d4e3648752a6b30c040f081df26b13fde2638ff6894f152c04f84a6a71b0d1419f86830d754e2e0c581a0a7131e6c95d53878f324e163578744a7073c6c7a883271d094e0678d831d1ea14dfe497898c90871a7442184d68e5f224c828872ea6fb224c9bdd051205d4de61f282d2a6ef14542aa9080925f18644975375921206b446053738cc23d3a9b8c42b0b26160428d84dd210204d435e4f618e52152a0b7c16f0a093d7e7af8ee90cae3d829b7c6490965239e2a4874891bf239c2f088dea5c74b8c75c536d839e4b329b5c39b0a954da697d8278a6cf1c743a45361899210b436f9360a6cb1c742a553638a4e132421686d726c3055c282535f83b20bbc10f45238a4647829aec2110e014d6e7838f1d06323a1a9acc36103f607f47f98fab074d416e0ec8340906312dc88488310ced180698286210c021daa299c55509b9110626c8440871f1dec82d438d871e14cc1c651a38bce468a303c5c50c0e165a39cc2e326b11cc639885290e714d6630c8672a61b0274305930ca44f144c913910a84df025c13783df202d4d5e00480130171110e02485b308854d5620481f506cd4d4e51783c714414d461e58b8ca69f07340e583aa9f7b07047de534d8396091c2c78024a697025c1205003a0064c629a4c075268f) (ReplayFast.packedGroup 6 0x441c71d5559841e05caaabcf1f064638ea190c321063a0c9c73843219cea0c8477f55559f0a441e8838f1ea6230f8c86c4fe38a4e1b4c0a98791220214dc29d853d0a0a46a47f181a08b43168412f9310a717054c9c555538dae0d92aa8c15706c920b61ef882ca7a7154c9e954b3a6fa52caaa7c3410406106aaa6c3dd06020e8c7e482ab0835443e3cc910eaa97419c89a803f028155261bb90a6aa8f055c36b90a30f3a4e4498b91352016551610683668f4f1e4c3b887a70eda1c1c32085ab2115550e29d910092170bd448590428a2f060c28b55418e1e05f28bcc70d22f13e7e0c58f9eaa7f15248ca4f9f87ee3e7a253c4a70ee5541e16e9246a1ff148481cd50729c9128e290815f0dbe10048ca903929ca40a42a185690a0a128c87f505d8dae4172a9ec22104f5205e3878816aa771c3c17a8816aa730db420b407b82aa01ec7d255379ea63a2c12a8ec2aa6b025c7e255338e1a1de43a84579884e15e2a98c24507be091aa97c6d30ee154b6290856eaa57092c31255298bee08ba998d33103ad549ea938e1d1d120c8c7385527aa4e38d41908e4caa4f0cac18f8f08806f1694195803703ad4d1e017934700e954962ce81d68fcf1f9c3f8800383e2000c11654bf8ef652fa931c3eb24c5548e1f790d889d7418441b863109d6065c9c75521823a4e42a8fc05b251554762c38312887f05cc21f862aaa37043409355199d16545e727831f1e1554566d684611e79544e19d8f768df716ac37d86bcaa23122c259550f802a006c06f541fa83e0a02a86c111032153b61ef94eca68f4d1c0ea550b813a0922a84c21f0432017c1005507aa06068aa82c5272a0705ec0bb805b007e4bfaa80c09d048153fe26684c7028153f62c98011062605048948364a77f146c09993bea9871a0c1875359830a05341e38198a5fb014c01480e500e9166e2cd8fbd086a20a43ef50ef8016037a354d2fd298507ee28d90ee826f0f749ac830107460d8419f834103fa07ec09b86b90d5208fc2cb535987ba4d62a7dc60d048d53e67848e8906323c7a275c83720c213aaa7bc3e7083d53d63ca92ba9c3f12ac257845301b9371e29387029b7b015c14781f09b7336f470f8db90072371a70fc031006a387a97ed4f525fa09646f854f584be096c6eb54c39d0a530c97e51d3a04e474aa79c7170aae1e343a354f1881a515c7bd43598d9e0d62a77c60d048553b6175841aa9d7044409c54e9898e132c36154e78782485a8a5c153229653928b6c085242113ae24d849909d645b2a72c153034d538e391876aa9c30e64327482786b6209aa6fc1251b75537689a82152225536e0de8c10a9b3147c3c8856aa08f139c823460f8c1e09128ffd1ff0685535e0bd8209083553560ab8fa5010221c2a69c795083d50360ab86d727594e8e00b801d01b94cbe3c693a2a65b4cbc9964159830e05627fdc60f281902fe1ad82bb073202fc7fd8248a36f143c8db51a78976469a9acc1c726b114d62fb8534a55b008495651d78ef2475a73cc1cb1cf13f3e7e78706a9a307d40ad54cf8bca1bfaa66c33929971a0c361517189e645c2631c0c50186318aa64c3bf13e5190e32184b286f30de41b78ca8a98f0fe48dd54c58b721b0aa61c25d1b891b5636a8706a983012c0f354bf8e1a1cd2a5ec4cd09960c429c7c75709d64e3a637cc6f155e0dc455d54bb8a020da2a5cc5b503b21892a5bc5cd0dc552d61e58c98a9670f5c8a85201899248028ffd1ff067d52c626586c09f0714947c154af8e1e4f4e30c873483ef07dc9d74a4d81922932069c0d327a552b61718676a9571a4c37854a987f218f2866c6df07d21dc2379c69921ee433437954a78d163e52a4fd49f1125512638b9448a397472c26b50a589fa0554852516b9fe645ac01254a58c622d6aa51c12109ad528600780210271527e86183928e87044c02581408dbb1b74a1e8f8d0e851106026844098630eec61851a189ea46827e8c21d1fa2085aa4ec11d2251223e364888ea76704ac9d940518a4a04cc028549b839a07241b5532f87864cbaa4cc6b71f99525e85584f5217152563458fcc8d131a943445493839a072c1d150e78d6e439a8eac5550a2a04d48ea9148a923029c0ca5133a2660092a47c5b30b6242023d5c6350f555236022813a8f9b12dc22380c90f99482e90583a2a9170f2c62954898b0a188aa43c895109e1bc2832d15120ca4352421c54f108552162c886228f9b0f2c31a87cc854f18d415354438a9e510a807c067201d486690c8892a907016c0125481835e51fe0da89bea23f155488f521f8a16487aa3ec43f02e551ee2f08a64a8f300b40eb53b3831a4ecaa3bc2dd05ca27fa925d24b1ffe44eaa3ac07f026205ca632cc65018a27faa39c69320e54d569aa836498630efc61854718a0205eaa37c6190e6151b603280dc910b121405b40518876221424292af00a151ae83c9448a8d307d436f83ff06d1519e17282dd133d43562a790d4a8cb1e7c88054638a4215a23d5c6750f56126aa30c4a10a091fae26e87eb2105517e4338888a2eb13a48ba545d9fc61412231c5e10a1e213c23184eb214d516e08e90c8a8b308cc94c545786ea0dec1bf8aaaa67b0ed41dd8c6ca4ef0f5499e43f58dbe0fd48dd46f98d9649da2dbc44b097e14748cb847b0b6e1be43a554558a3a12fc2b354538752)) (q (ReplayFast.packedGroup 6 0x456224bc447096e18c424b93089d8b56b476294f71eb556b68ac95ad136606f460894f78f3653daad6d1592b6a2bf2ab0c11f0aa255828accec5133a3b1452c95d51d8a1e6c4ce915929ee29ba8acd5df1d8b493c6088ec5036a456447988f11dfa2bf28accec5249e5752762cec5217f228c45089c91dfb0ff4ab94ec5a49e30440d789b29633306c58c8efd1d893d6e88a8c109dfb42fc52c899d2bc6304477e81ad14dd3bf63cd8bf50c661d3c2ab89ed07ce412477e856d151a55d41e68f5aa17f2fd49278c110a42155c23c8569096a541a762cc1b16323b149278c11206e56b2762d03715253a8e25e95069633306c58c95d9170d2c665fa89ed0c663a8c77e8c11078211e40dc90371d8a2c6277ec79b07ce496a751cbf51d4612d48ac86330aae27b423c856d097a1e6c60883c113d63b16364837f217e1d5a751cbf50c661d3c2ab89ed08f2412481b95012b9e30443cd83e70ada55d47ad8ec5079a0a1c14b8c0d1dfa3a8c2f0820b1ed5573e23c81bd13d6541e1e09506a0db002c0f3480b9016052417a906cab7704d4270520baa960c24aa9510b87c60fd488583011f92063c905538fa0c220dc31884bb271d47068e0843d0b5a1c02a6ac79d0845527604283a498270ae41784479ab7611e460995e8982b279c0dd8b1498274e54ae7492d93ce1d660d68b1488f3304cadd95e9162a57444f38c09035a493c4f684790aaa18ac8279371273e12d44968c1b183a2e1c60a815329aa18c48eb8c0311020f243ac90a117f242de34581fa88f306b4a4e81ad249e14844f68c1b183a2e1c60b8c150e1e054c25d91d7110242dc8508c190d1656143ce817b08f21c02a4ed24f0a4227b425f939f2a5a14dc3ce8c1b170e305c60c815321aa527489355e9962a3044af3c1bb13cd579606d912c8df3142c34986f8abc7445452c55bb962a56ec54755e18572108aaedcb1522222a3aadbc121108127b64f695db2b6d27b64f68c18a2df057c36b916e93db27b43bc90371835577e0d68a58abbb10049f655dbabb61d3c4f68c18abb71e0c60d8775215213d47f685570e2e53cc3a485b1233557660d595b4abaf4abc92655d3835626725c2cb8b0bc22e1258dc1c9038e08624f6d5d313da40dc60887871635474e03591d293db574caeb8c110f0e40dc4f655d7aba657560dd8c10aba73074ae8d08d2b9f2c545c381ad13cd44460d58b8690230abca8047598d9e1c4488888110eb154be2a7952eaa271a0ca8955cd82aa05eaae5c3e5084557261088340a2ff00fc8bf527581263dd28c4c69906e249d20b1c0190046058c9da4f818d3a048c8c4836f1f0154be28484d6a3f31b4ca9791f90ed9571e29d94d8ab8b0ffc81f55c39d26382c14c8ea4ab8306bc5c655bf803e008c0c89200ab7b06dc52155bb836e279aadcc9eb036e2a4aadbc77d183956d60d889b2ab6706b44ce55b1836e2c72ad7c9ef03762c72ad6c9eb03762c62ad5c3b120e156a60dd89eaab4f2e2c0d78b188197032c3de87e49c3f387c070402b82d600ac03b459b8a364202017c461005e166aad2c3470629568e15b8fecab43299c05689a8ab3f1634361559d948a02b45b8559b8b1a18a2accd1ab1f51565ea3a8024ab2b54f45ba468f82a651d4ab3817b02ee130403c812b23b51316365868f05f21312a9ec1bb149148261748276a30b0acca3651558a3a12fc90491b2905f20bc0ea512b8c2654f225cd1950a92461224dc4470972126a6a6c63922a9352e34986c9225535066a68d4b069235026a8cd511a9e195c3328d72ab27148481d559187ee40b2ac7c12109a91eee3d187bb0195145e1e68516894f42b41fd87230a06129c0d2558d8316152aa51c551294543f62ab90fcab171b4c8c05589802602daac3c79b0ad9561628f879d0add44be3ce912eab0715642a550e5a1ca0652ac0c07f02f155fe1e688932186145aabec14502ed55ee12e8da6aaf315ec2e286c30dfd55de20c8ec2aaeb12943265211a4221932ab9c15321fd55c619b907ca07f1b4c81f556f839a07241b0556d83161c8c1fd83a88007170c2fc829b000521563f087e91eda15d442a47578efe1b243ab4d81805e3602ab5c51f0add3a867ab8ec305363a823b9c40301b61dcc2a28549096614040d455698d3243aa865c54f0d26432a381c6d70a4e444c38185ab2995559e0428fa4aacb0544095906eaac7495413b8c10aac31a641be90eaaa9f0c041ee954f1f91557e7e086051ff2091a7aac095016d3d2e7a88f550ca23d2a1d6c1cd03960eb2aaec21502e552260a981a08f57031c3d55479946a0b7c627517585be31428abd481139d431e387869506f60bd436590c70a564384441888109d2455a863c6cb0722431c8ba881298631a74a9d4bed97562fae5f68bef0d3a2faa5f6c6950d322fb25c8c58d062920ae618882b17620ecc5c8482b87620ee45c940b3905602ca6bec0ed01ce35f292cc15510fd30c61da8c309ccb095c73252498af6522282fd3df2025293e527905f148548d66418cf519de1a74642445788da018422b4daf8b4a51e26c3cd8701f236ba891cc3d172a0f1c61950a582a2429282fc6932469127e0ce849e87e70fcc82f4f7d9efa3cfc3288f409cd739ac92c92491d4939ae7358e8504a2399a86ac6932142448c86a555baab61bbc3758f4aaab73d643768f4ca20f) (ReplayFast.packedGroup 6 0x4234a219340923f2614a07869b1cee260c4778e57211a53d40d5891e9caf1c3c477842b13124ddc34590a1110241848b981b71199260e9278c37131123be21588e5119e4ddc9da868b11d24284387888120c245cca7a88ec8d3723bc470869b234e242234dc909131a0044267802311de04eca078e77070e26142c785890f36510c323869b11bf50b44c1812111da237c7b549839cae39742f086311305510e2ab911a91df503c92788ef1319248e9ba892291df503c4c294972886244c420811d26ea47340a988eea92f1a4c38790a1110241848b9898f28874234766511baa46446aa08c3ef226d487629e90b320d6487290fd47306c70d8c90f540f921233b6676896e98cf1e046334f6b8c623daa9f3c15f28d14ed62158011004614cc9bb86b702714bc60dc88eca43b054ca174c5f98be233a900cec31dc609447a950b7a16e22da8d3c12121a9446e38b95bea21314cc19e93768f9b06143e650b791ba06dc47f4ef38e66414488d42c98592037a719c36f05ea38ca769c3ed25e13a361f6841c9cef378c4b78e770f3a440429e8e8d1d9b4dd448e4e8d803e006489b815307d639ee06f81a09cef238448481b7118137f634e90549bcf1c4438789969bc72424676c1bb1181319e1db8c5c98bf06f444f4c5d8e2218c43aa490d8372243262dc42b0022008c29993770d6604e2617c6d7185d316638e8c3e98af1434a214c358d6630d262ac51b09b930fe0c59200986f15549b84c358a3656ea617c51f2769239e29e88e6985733b431a8c52984312148c64b2b815a2922554caa90dd21bac7668e7704b2378a554caa916561bbc73d82591bcd2cae74682591bf92aa677986ef1da5159e2ab8566953f0c9c6d748338b7253323ccc5f724ad17d63cc84248893111c224883288d30fac234851d2162317c234851d216217d437283e707d60fbc1d78b2b257610646178a9f155230845004a9fa5761dd43158a9f185630d2617c62b0a3a054c8cf90db08da11cca088ff69857454444a8809109e05241bb8f7f0cfa0d6434585d903d24ddc239821c96570fac1f78c610bea30fc1f583af18b645a4593446988d20fac62a45f587d611a42fa949718ae319c34dc51d216117d61f783eb08d231843bc8c5518ba1e74ab584bf0c9a3164244c6311ead11a61f583ef18c211a41f5877918be53dc234c3e707d630d461f9043112a213c3678b2b07d60ebc23495490bea27ec2448b268beb0fac2fa903718b917d60b295a713fd11a661f9043112e219c44a884f0d9e2cac284846907d60fbc1d785f50d361b942f086f10d1630ac0a9924f239a0474ad64c2b8bc22a9c4cf879b0e8a12f49fe8613295a2fd234dc69b154a40dc553469ba49e317a2facc3f20862254427889320a21b3c59583eb0a9e52bc5fa85dd0bea27f431bc79d27f917d61d78c3f1656122490e45dd8a121784a554489897a224c828854f295e225c433883b112a445c86187110aba142426181832a8242841cb88490e6a0e4c33d869b085217d4048822d0fda1fbc42b8489089218dc2ee91a722112cae23483eb18b511a661f83eb07de145495d904f21621dd42348a0118d231ac2878b2b155230860db8b2e96570f9c1f583ef18761b2c0a991cd026a2cbc617855327cd11a695d87750a2a42c48278555187e0f9c1f583af0e2211a461c8c670d9e410c28785e1112a223c427837106ee1bc461690b7154d11a661f92bb08321dd482783af08d20f9c1f583af186e503c5528153239a04d45958c211855503e1f589fd036e2caa234d2bb0eea18ac25a851508b2454428786c90bc2225442791170de21a2c9bb8fcd08620134234806f233e503a61fc3e107d630faadccd972b6b03cc6c4529381264a4c94550ef8282002487755ad98c2317462d906518bd56a63bb83771a95569e59681b7154d45a63bb91510d2645a286dc13521b5563e09a904ca9ef0fac81b877d18b9525e81b8c5ea45f1ddc6a5521d87d62c9a88ac1c10b861ea20b3c1671c7605b46c5416782d2059c6cd5111a45e09142c68310a1ff14840bd4f5ba09e1b0a795c217243a087a762c2011f7530860c18b198e22242a405c3c90d9e202c82149358bc23caa498cec5163224d460d8b151262308477ad0b109ee4262610c931126611e481b8557182244447ad85212b2215a45fa84b50376541c4f7493387f6525a498d03718424454608836d06ea3bd45fe893312624434290815321fe05ec0bb9475080e4e5e03c812b22b300948d59092a22b11e42ab908d0f36493c2b684b52b720ddc5468a950792109416b82ed248e2fd2610c479206e4454846879b249e42c461092bb0a0e56e49cb81b713da2a3454a83c922b14e5e4f689e513de267452183c90aba1c448218149098615444478893113220d47d1845b2b1d445623c903713da3044888850f222a06ec88689e513de4e5c8acc7110bc2223a888d5a918213bd61b983751525308636786cb18413b1649a8c029633306caed924f1f86304249bc9e3162606dc545493598362c6449a8937183a437c3c68c110dca2fd42ab89ed05ba11e422c85e10dba0bc477a46dd8e2e1b7249bcec5126e437c60890372b4d3b168108937a06e308249ad00d163a24d449b8ec522220ff4ab99114a223403458e95c11d8b4034608924f152a06dc4f74b1998362c6476295ad2222)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc46a4824f042600d404682071a2a03ec1738d591a861e643da80b085cf352410981d91a2a093c26384fd09e20b9c08e84d102d605e454842e79a9216bc1038d150b4600d421381c70996132433d85c50b2e17cc6a280fb049e023402a828524ae0b9c3f687a50f6207b41b980728fe3352412782130b46109c04681c7098e13f427890ed040e0764689867b023a13440bc8169152119ee1038d49049e02346b285f922c61fc46ad8d0d1a1e0cdc88a867b1a21356e127808d1cba3512689cd131ab639746a1516385164c8a8a6c4c71fa9448e27e84f102f5446e2e08dbc86570cac998510785224ca2876c5c521d943f634e8695183d2fee5fe869317f543b626584c90b52479a870c53709e215aa863c16d0bf542ee02294fea16f00f426484cd0126520a856cd3302d63452734c49526421f943de80cc9ba73b746eb82571d4937066e0825904ba093c7344dc19b8237241268dd29b83094412d8dc09a7b096412e8d3ca1375654674503f8af615f43244fe98032007c06e4fdd8b6209fa7c2c09d01b93dae8838f851c3a0c9c7264f6196f61a745bc4321864253e2793c15706cd3c8e0d78ba69e1b2cf450681ad17553b367668c930f0e3212772c01500360372766c7890f06321a42fc7a510bd39de2ab93049cbb17e414d93291fba08b2729c39d26d53196089813a949b062c8f1493f98ca030c52648a7914e24fc16f88b6914f0b7417288a68593024c25280650591390639194a89bfb20ac8914d818f0a431a2fdc0290bf523e616588f89a97154ca5f469b8efa1a6a567c77d22e5265e988911a83ef01e40fb49918f02539a4a4c5a712912436128890c930b09b47f449838f2e43f24c0c06f1b0125ce3c8903e8a1b1434a51496b8eee458a37dc67f0df51c9616194e08d131c943444967a6de0cea4b2c0a328a1183e051860e92c70bbc9e645b78aae16da4aec50b2395256e00494128e5f1ddc39749598f0a43824aac54f23f91a2636d868892a30f0c93b4949807610da4a1c7512176126a034c20100d201aa488c03d23192436144808f267523e63b1957491ef072c94188e5269a090400c80d502b923be2a584fd034523a62be959e91cb072c005801f013a057246fd501048206240d248d99e1a394c18d8f268a4b2afc5338acf24e62bc2040c525010205d246bc2c524451dce0af9420815f064c057455b8f0e0f048bc45238c8a1dca277c64502a6100c06d8773035213fc8a644dd8a4e467a0a1c58f0b26007c2c083dd02860c049b883a30d760c049dc905b048912260ec8fb8882713d47f6433ba6ea148c3728489130a00442c780230b1224744b1841311f613bc4b5833b0aae4ed44b2813b09ba44c446f44dd92c6122420988d911f60cec3cd84dc8677104c2448523123a258c277896b11f623644b3833b2b6e259219dc48908262614291891d12c613bc4b588fb11b245944a4851308564ddc345855b08561224209853326ee0cec4b188d9123a148c00f801906fe0ddc4b08e5d12a1156e318929689df23ec46c908d09bb06e44b04413923a41244c28523123a258c27784f7031623bc372801f0032104c84683e124f6037c26e855b11d223240db89108ab723840088023003e00642ad895d11ee56dc4ac455b8a260044011801f00320ddc2ad891311f218c434992968ab70ddc36590ed13111376215937709ba1382209c41312c642da209c52312c6156c48e818b11de104c46b840d0dca1e7c21580110b26008c2c092bb0276239435d8e4091cb24344724413923a13bc281818b11de163c2c4858107f646ec0d2864b0c42260c15c937f0826103c20a8ee488273b3c2098f2291af1e143bf899689df247485684ee8ab70dfc1ba88d689df24740c588ef12c6148c372942f0a0e145427790991f1223744bd895512e625fc1d795a889df148c372891d285e145428e8507031623bc4b18985274a3e241d784ef0f0a156c4ac88d712ba0dfc6a5455b875e10346fe83750f0a0044011801f0032352c47281b911f113be2ad88e91322256c4a1925d1302265c26181490c72111c27788950ead258e48e85230dca054c4b18ecd0a4239da766c91d21e2258e2448962907320e444a849689bb10ac7b084dd06763b341d14f61a5323b36157841a89c310ac0088023027250c42704e77a09250ba72bc55918b137f64bf92f11225379e8428c5f8a0642b21b1c6930f0a1b241b1886091bf191c3be88de8a47148c76648ef885e13242ab9364913b153c6fe45238a46227424488ef037623ea477c89d11de06ec62f489d891222cc477889d0372227a291c98b1bce12244b1958509821e7484d85229bcf23fc45b848912c223bc0db88dc932718c4367875093070fe4391842f099251642a549238e7e1aa248fc18b24f523be00f80192716564406f44899cee12244c5469b8e2245ca244d40f1cee122434d83870f061df447789112886244a477c77d070e23bca21898e91df1df43c188e9132e42349a0469b8eea14849279101243a1e0c491448992122614a07869b0b1e162448f8e570c8e23bc4c889930f361222477ce57123e2614a07869b1cee260c4778513070e10ac2648023003e006429993770aaa4ed4805868b1ec2265c6f381910c624a541bb895b1cbb0f9c0af81a706c2106c15980de9caf247c4c2940f0d3639dc4c188ef070e) (ReplayFast.packedGroup 6 0x465438b87230e3e14ec1da83bb282e419c26c86bf17d6103c78f44d98a361faa1ddc027069f0ebc81941c58aa6060c87290a0804f0ebc391871f0e42152418783bb004e56acae381a5226e2c040dd89ce834b0ebca788f251dfe0e2475781c5034a0abca8541c5960206e453a40278a7653643e085070f760db41dd87230e3e0c3c27687170a8214ec3f58027210210ac0e292ad25360d3c190810f0b76409c84541c58a764204215836d075e1c8c1a78f1f03921a54ab98bca804f14ec38b871f0f82141c3f587bb07761c8c187854923861af49e285ab004e2c0c0dd89d0804f0ebc89b836d075e0d3c9418139004e002401f82010566087a013c36d1dfe071408e84d9004e109c78a434f9dfe0d3c74b47c18a0e0eec27687230f822c0c5e487230e1614ec2b594d90eea2f2c285904a8f831eec1b687230e3e0c3c1d787170a9214ec0d18153027a536435f95571dfd141e1d7854909ee068c39184ed07761454283870b16062f24092878710851eee1dd83af0e462d0c5d887b903722ae23dcc549226d0eee39183bb076a06bc5a147b18e461c7c29381572066505c0bb44ed89da1ec40d7871717c90bde3b3875d1e71009e1b68f131c1e3bfc71d83b905ee04e40138045007e37846cd808b01ca014c3dd47b189da1c8c38b85490f621ee40d1815303722b5a3dcc7170e4614ec3af81b922022b5a3d8c4ed0e461c7c2a49195061e1c5c29d87b105ea1f043af81a302a61ee23e0d1010f7306e456347b18a92465438b853b03721ec456387b782a644043dac75f03451ec639087170e461c2c29d836d076242bc78188130ebe1d9c20188091e0e0d4432b9101154d195e151829b1c1a542c75544ed8e461c5c38f8b5509da0c3c33d8b4a89db1c5c29d84ed29b22dea276c37b0f123c8438b85490ebe41a458781b513890b2e29382cb0da61e4423c94d90ade116429d876b0c8a1302165d5af05961a2c49884ed0aa641540d781bb0cad13b64d987b1162645bc27647b185ca0b2c345893113da0ef48d2889b104a415420b854f06da2c5c3598b108caf42fc4f142cb85962c52276c1b515f90b2e16584ec8aef195c6a544ed835e2e1a165d1bf02a645bc1d2906f007e01e4af3815320de564427681a103460b2c06d8577062e41f4589836d0cf6302c78e8631181d19ee1b685f385ea3bfa2bbc15309da068447880db067646ac0958b1089db04440c488f311e20092264c3f723590bfe09e91d0857f13b49a88c0e85271cac498422b85825402057c2bd2a0100c615f822b015e35240e584cb099213e427d82ff0c0a17cc018833f017e175c3d840318be608ac0188d6d0cba35aa018c22b00620a4c6b24031862e0afc01885770cf607443e987f705ae3c947f847b18b2e16c41a245f385fe438415f85f30b520d143ccc4cb098e4cca17fc22b05fd19ee15f8d388bef50ec2f9c73f068915de15f80af1a92092c69e860520360afc11582591a7e197469d400780ae001a2bac25d1ac50afe11582bf05fd11d61488d0c85ff358c32b8d64857f02bc97b8d48851b072c26584c90c0a16d42cb422b8456355a117c80d0fc508ae11580af1a92182c0e584cb099208bc0f08596845f171411580af1a92182ca5c82fe845702bc6a481cb05ae029c115824b068a0a042bb85bd0ba208bc19f80af1a920c5c1cc828d263234e2146c7d10fc235146ae8287851a4c92117c2d7015e35240e583450456029c14085770ba216f4125831711ae34e498c87d10fc234a46de8d4481f713ec27e80fa845702bc6a4860b03960b5c19f834504560c044298219099613248fb422b8996133427d84fd258a0c5407dc2bf05860da2057cd33014e02bc07d824f04420b5c18b822f068a09dc69c89ed26321f443f48d690456358c2ff85b10e7e188a115c24f011a1e6499d890d050e08aa117c1d9015e0ce46ab824f0442131c27d84f11ace45346af84d10cf61c146b086ed183d08ae6ae8d45104e34a2018c033006234b2058c7d90f7202c2057c0af1aa503ee057824f011a03ec6aa85751a6103ee115822f0672093c0468221098e35146b28d670f6a39746b08d1501f611d46af422b849e02341158d2d1a7e15d601887f0845708bc18b80af0456093c0468d550bee34da115c24f006608ac3e881d08457093c04684cb099a1f843f491631a8e0a1492b822b0aea0e1cad281ee845f34cc0578d53062e08bc2f9824f011a359469c85f7a006458a2f9c3391acd08be11084c70f6a08bc6b080fb1faa357a117c0af0f6a00c4127808d062e1fc40e4824f011a132c2648d3f1ae64c642e587d10fd208bc2f985f70b2e16a46ba422f845e08b41c382870f611ed632e8d648f63132c2668d551ce635b2057cd33015e00cc127808d062e4c643d887d88aef132c26491e8815f34e43da80af05e6071c26584c9068635942dc85d10b2e081c2ff82ff9ac219946b140af9aae093c046831705fe0a146978031015e05a40c987b70f82546a17fcd5705e613ec27e83670f6a351417f8349049e088416b80a71a6609f40c98b1285ff0d240e38317099613242da8d650bfe165c2de8a910fbe1fec7ed92570aee0bfc0868d329a1b0d242e181ee95230d240f747b5811a093c8b187ef0f721ed23f8d1630f621fba3dacd33006202ba3d8c7b9015d19ee07d82111a9d0b9e2688d3281f7)) (q (ReplayFast.packedGroup 6 0x9a3fbcf6b282e0c82396cdab1b5a1cb46d347f18f0653645d5467b8e2e14eca6c867a8fcf145494d47c1a11a009a3ddc1c903960b3a3dcd18d00124a2a3dad4f5004d1ec635f8beb0f622a0453f918914e91ec608f8e391c7e0df49404737835624522ddc00922f916860d581ad134115260db89cc87df06dc4ed43c7a77a4282199c53b0eba009a058c1830aa60bd41e381ad0722204c40a880f0ffe1f243e78881066606549ac87370066097c04580b10b410d3e3c190d4804f571c0138c7f07de0d3c0ad80270e3e1c5c391853b282e16ea1f7c34f0be6009c1f785488ecb4aec09e43ef85ea0fbc77f837115c515261a7815b004e15243b245bb877616ec3d4c125023e2b823b3c00b22b91d963ad9195157606dc50a475ba63606dc0d68a78869f1c5c391815b00d217cc0c18553004e1c7c2a4870b0a761d943b384d9023a505c95d87750eb61d7c89b87a90d2a438c0e28881014e1ec44078393072a0bd43da81ad069e2eca3dad55114291ec611087b107123cdc35e93c50b6239f413f936d18211ec678486bd278a4b947ee8c108f532f640d68a348ecf1d9438b815b00d217cc01392350aa6152429d91010eea1d7c83991371116211467290f717ae06b4521476582b6009c2a4853b22021d7c89b8ba5035a281a32bc78321c517ceae3806902b6154c01387230e1617cc6638c770d2a1e0c399888b110e211442790f7198a195c5e08723198e145439185490a7615ac8ca875f193244dc7bf8aca8caf06b451145f38be61c8c0ad853b211a1d745d181ab155917ce034815b0a761d742a987230e1617cc34a87830e66222c42290f70cae4234a7a8bc88caf1c8c0d594f515a517ce3918ad5211a06ac5e5415b8be6056c29d87952202195ca6c8a688caf01a43c186568cf753d435f46578be61e5429d910102b62974034872314c2423452b927d14be43341f486950dca1c5ca7a86bf1eba0f2c0cb8a5b2bc2386a2f9c15b00d2009c3918549169e2cd4531865716be19ec3af8765168a49f42f94765804e19ec3b2875f02b640cc53147658cf61d7c3ad8027166a195c391815b14c61c5c38f853b061e505c26c85bb0d7e055c29091212aaa08141b446578cae19ee013815b2a86298a32bc02702b6298c59a8723169e15243af86570e461c7c3d8830e8caf40cc5a2925f0be744dc58243ef86de17ca17bc7930e3e1c5c85185071eb5056eae38069004e1c7c38b872305ee2ccc59a8b3d0f2a423457f83ef0dbe0fa40ad81f5163e0f2c95d86bf16761a4c93643ef85ee009c59a8795167a01a438b8b3106ee53d459d86930d7e1e0c79743b58f521f9a17bc717076a1afc0b2813d00d20bdc1be86951c7e048c5b742f78e2e0ed435f816516f23d8417b43b5a9ea009c38f87170e4614ec5af8b4f06fa0ed41dd941707de54fc58281b113790fbe2f98b44876b059409e85bb06f3048c5ae41a586fa048c34c8e3e80d301a438b81a5004e534c5b041a58e2e01a40d28a6b004e2d841f78b0f036227120d2c53b22021c5c03480270f2a2d82034c54906f20ed4a088379076a054c2a487b5034a009c38b872319920de41da81530cf61c7c390870b0a8257741878ca905ea3c1c3b383af0eca100c0be8c510cae204c74a880900d20d44293837119e91d9e1da87b906f10ed61bc8717004e1d9c1da87b7835a28da3b3c7170a762f6c3aec795220116b62d685ab21010de63b3867b0f2a43341bc875d034a1c5c29d94d929ea04f435f87b706fa0dbc65c47b7823e06ac5f58e3e8ecf0de43ae80270e2e06ac5ed43798eba0694013908d0e2e1c8c664871f0a9246541878ca906f217ca3aec67b034a009c38b8ae50eba4234541475d8e2e1c8c56b870b0a761e548668ac71002536457b467b8a761c5c3ae867b22022bba33dc75d25761d7429d8165027a069408f8767004e1c5ca6c841f0b771afc91a8e4c834b009c38b8c87034a42345d641a58e2e2cfc0d28717004e321c1dac7952a8506960d58ab4804f009c0d2853b0b76536438b8549232a31d464983750e4631ec1d8840d1d9a0ed20d2c549034a16ec33d875f226d19eeaa181a58cf61c8c01387b70f0a515c1da81a507622ccc0dc8aac834b1c8c013867b0f6e1e14a2b86e5076a4cf438f830f0e4215240d28c6c8f6f009c29d87b729b22cf23dbc53b29b2009c0dc8ab28cf715248ca85bb804e16eca408afe8b77009c7914069a04e01a2283c6d30a3e46fc2d5870689db0c6c72742f7899e04f4726812524d1009e01384ed05ee1e141bd83b5876a3c4a17bc72309da009cae382f70a0e1c7c2a49195061e2d4c33d8b488a0f1c8c38f8549232a0c3c29d85070f6e10347bd8eff03722b5417a8ac48a0f154c385878506f625644468825082e0b5c79283b58ebe3c8217bc02705ee06bc1da837b037206ec4cd853b22021d7c78943b5ab8e0bdc0d78be285ef571c27682f70ebe1c2c29d9101257652045868a5716161e1462b42f7ab8e009c27687170e3e14eca408b0d0f0a1a5417b8f371e6a1afc35e8515291e16ac79986511e61009e2a48027232a0ed4a408b08876b06bc2a48027232a0ed40dc81bb13350eee28a87ea876b52041d780270f620ed42a4919509da1c8c58185530a9246540ab86df0e3e1c5c391870b0a762f2c4ac888b108a43dc5e484d9282e0d921dac549004e) (ReplayFast.packedGroup 6 0x108a6e0c3eb01b6496a6dec6d323f5180636993010c0136b60228c649b3315142a383a69aeb14e42a287468d871c0436886c29a07154c34a8ef296030f745804d0187ce106a39cd3d328be1ce2671c46929c921c61f3956f10e1250e3188942999f55fc8fa47ab85be1eaa658c22127c121e625e887889db1e7421243299e42393c27683291f963d6260bd2832356069a5f0c1532052565a5b7d06727fe552a576c3f115d92c66259833a95db055c82e920a9313036c19d4987846655b20c2c3cf030a2c62297cdc10a5e1e546cc452f96de14bcade8aec8a5f36f468085531b8235d46718d030e1a1dd42978be11312261c2908dad02a64e546588ccf0306410c1e488930f8e430c828839327a61cd4ab981770442305c3098419023a524413e4dc19b8637045764dc38a5e2f846de8d012202054ca96853d0342068c6cc908d10020fac68195750c661de47ab4dc19b82290a297ca43035a2dba296c52f0a5936f65218dbd15da37060db8b6e9b7b493c6cc4dad930e26244388d999aea338a438c521236221c401f93909aeb290c0dd8b6e9ae7155cac34d6d9e8e3a0c12f8dee9ad70a0413b948f27f535a64b28e529abb0f7420d452d8a5a46426add2af231d35662aa8515238a16b433d4d558e1a415c44990510e6935368c8852d2325351e4b2854a9a8714549f7948f0cf534fe1f0841a82eb14840ba482f905e25225fdc1cb039a0f7c1d1468786220c34a5e86872b191ea687e8bfa86f31ea41bc8a629a7b37dc7a982571d851a7e34f87449a773ca4787831b1ca934de05e92bc9a6319fc37144ed89da3c2a14acebf052a3822697cff30755029629c853d014934b63778eae9a273b0c1278df69a233b2c6f0825d1e350c161828fea9a1f025c80b94fb0e91343604b82468d4b156438c86a50e8d33166fb8e8b04b23b8a63ac01d259131b67658e2f06363b2262bcdd318ae31b41278df098db3af462bc25d04a2374205ec01b017930a61478e909847131cac14c1f801e00840a0417182a205020b7c17129fe05ba605d1ab02b92fb60fa877297d7055c7c781f528420da40899128979330a458f8121152d1fee6e087fa96f3060c5bc4ba98482540405081a096f31c4411183cd293e481a5aec3c907aa2e8a5a9c04104264934380432396a638a475883231d512d4e5a98e2d06363ab25a9c329063a389a59dc243048215f483647fb8ff62cec12f8e649677370c12a8dce96672ccc61283c918452cce1e683d318d902f600680bc962f0c647884b1380164afa304c57b0c11104e20990a8962305dc0a893a6961711c42204b01a3e2055ca6b8fc895e71ecc2fd4ad3826a05ca561c64d207e465a551d2bb02812a462c38fee94ff218c3394a4d8d2a1c3431993090aa64df250ac5530d2a52ca4d0c70d26fa1d4a4acc3a322a60ea24abc3c520e10c9e7898e7d12ae0c9c1928f372016390a4abcf131cfa0c6478149218306205a486d1370a7a4402479c2ed2785238e0638d4c91af0dc488e48d5a1865502342c30f29861a146e348d1aa1e43ba413c521233d1e2e38b878b0e912056961817282eb054c0ba480188d244da3fdcdc11cde3a9c1298dda8fe3178425e86748f8304f463283408f6b09143078243031e152a3d8c82b1bfa1ec41e283d117811ec6a5a8bb28e6f0f8420f470ba3461c0233dd3771f623f32337c3fb1499181e162805b094a17ce04e80de87971294260435380e61f7499443338af64d120cfc557273d056e28280b180c6067a034cd9f1b2a0e246cc40278a765364013833300d253d409e40698796009c84687950f8202c41f6833302b601a42f9871f0e2e1c8c29d83bb06a6181c34a8bed03562bca303c53b07761afc303811f1c99181e5798a7f24fa53440d58ac287971f04199815b00d21c5c267869d024a04f4ae386bf1c990d4e27a903c85ef1c7c3909079251902c601380b105ee0fa4ab742f7866602c4013815b05ee234c846873685ef0ccc05894a1038e160c0e6802702b601a42f9871f0e2e0bdc267834f8d86549a17bc2f70eea0d3ca7a88e2869f073408f8e332576255a17bc1830aa60bdc08f81c7039a1e54a8b8e2285ef234446a88e3078a5254a9d40b186661ed409e87c1004e17cc0ad80690a76181c17b81ab01622b0c93e94d915e502c629d8125016244bc1a78ac48163049434e870b01610bde0d583e90e2e1e5417b86bf06a604945518af307961a54936435386a62a8c57983cb0d2a39421a9c69d06a6397c1e587831549181e19987b50f82009c0ad85f300d21ec4303908d05ee29fc5408125069d181e01387b106661ed409e87c10cf6056c034871f0e2e047c3ca908d05ee43345f586bf1cbe38c43c186690cde248472c8e550b52181a3d8c3330f6a04f43e0802702b617cc391871f061e1c5c84695c70f611f06013908d0666009c0ad80690a761fec3f887830f811fee19980270be6056c03487950a762ac40d594d925762eac8d38ba88fe306ac3f847c1a25e2aca3afc54914e519ee3e08333004e056c03485f30e3e1c8438b87230ff61d7c1f4830f05de090c33d8ec3100216845c08223171d2006785881505ea3d4c30c89368cf71c8c390802705de1c7c187833302b601a438b89ed1002205433d861927023c1240ad0130c4616d419048018a7616843f847fb8ff61e5401347fb883e))) (q (q (ReplayFast.packedGroup 6 0x38cc1d8947713fe105c40e881f1042201440787c70ffa118c0a5945b14793bfe1a886b3094e06ec50c84c9144e0ec46c08a0a9d9b0ec46c04eb186ea0dfc55f4eada902266a70dce49032637ba253c1bb094e386a71cc68b0d2a07ec4e644a7a576155426384c90dca1034253879e9a97155428a828104f2025c4424c638d06136260fcf7911092fa63b38e39200e037a58cc553205e42845e74a2f945e06bc1dc89ca945f53244e74a2986ea0dec50145ad8b5a50aa3e2ca2f144a28a43e2883890c340c488447c58aaa145425b84628d67054c86d44c98376132231ecad5156649cc57c463998c62e6c0638be8875b43141d644a78316129a2bbc5ad0be1132602f8a44885f055c1fe8c16829f18e40a7442d890a4abc13d438f885a10bc58c42f785ee18f2165cc1f2735017e0d781bb037226a402f89d705964aec3ba855529b21acc31581bb081a0e3c2648529080e452c43095751e6a18cc4f989f524e627c2264d04903760b2c1c786b3141627ec3e28a18871f1554a6c8a48859706ec7498a19206e1554a6c95910aee1acc95d87751d263ab43868153277e18ac1c784c911261a2c8288fcd26ee352c9e9812d0856184c165949d1d6202dc761d1d909813ac61d282e900f236749a1827c9d5b154c5088a21145e0db40c183b105ea54ec3458fcd20fa3bfa02fc05f0a5d39de1d88f1298cf1e44ae249218aa6248261ac7910da6147c9808e768d67149c3598135186a05cc8948c669d4f0e8c93583a89d2b389ca63452982a615549df862b2b1e131c28f86d7185e503483391351f6a04b4294846d23a6115ca8e83669d27054c617940d1df938e6a878f928993154c82a43ad83160fdc1d684c898cf4be43824c1f825a04cc8d54aed898e523c7f0411b804a04b408d4a1b9fbe188a196c1b90659017e0dd805f148922f6830914e915f2bb41a048ab8376277244ec13103ca0cfa430c3c1077a27ca294c15323b207ac2948024907b1424906405fa06e017a3e5c4cf1c711f161e0878105ba3e841b690348ef701bc8cf455b807e3caa235c2bb042d0b1e08e86aa80bf156c235855109860b1c3bd9477071a1f143e581bb0e220edc3c0855d0306147c20688c5119227fc31991f51126225c0d787c7218621243fa89dd07260e44243815304420bcc8379573233e0474203803f032a1b5c053836703d2017c15480c1034220f484e47cb837629523e2c1bb14591dee163855b08d60e340dd857794aa28b446288c90aee287c77e8e288aef1e0446488c50a3e49cc50781af13ba41340a983a51caa4e5a163c1bb1d4e1e1c2ad851f08d60b1c74a8a27035e15dc3bd889323ea27ea3bdd13502ae1b5c1db90c320a2550443082f30d160d9c10687048aef3a5428f840d080e275c8a5913702a6230445e9502858f3a54163940d26c63bf470d42c79d2a3a9c2ad81af058e275a294c52924b10b1e0a9889d076e1dec3c38551099e0e94826807f0aee1f1460f8a03115605048219573030e224c44d81a12186209415a82c72a82105c1a48e928f8b04740a983a500f201fc0c1812b0f96224c3e39491076e060c3868787218641441c98d4b295e088430982cb05d209f22bbc89d076e1dec826811d02a60e9403c807f03061e1c2a884cf05ae0b842bb82cb032a029c3e28a0302823c9482181871126068482882c127c2352a3e2c15303b204ac3e288930f970e3c63388ad115e476c50d47c5876e060c38690c320a20e4c8958d4a8aef1c343c387c50f9615da44eca13116222cc44e8a05035e27440a99475074a559403c91589d5306e44d2455b8ab606ec5234a7f897618c49c78a7e9c5306bc4ee4aeda2060cfa362c2e92811156e1a88ea70376156c3628aed1d520f043bd8e2895db3ab42678aec9d5b06bc4e7889d13991b1681683af0ef6282a2adc70d0f0e1b140ab9049060241741f88ea90ab6224c0d7905110c24f4c345905b13913aa60d789ca8d8b386c9d9851f2b2240b49c58153209a467c0988ea9112641443624ea9871e156c4f946c58e1a1e1c4308d4b27a61a2c30986c503b2416c1cc8f0104fd1b1606089e317ea22844518479071e18cc0f5889713d220ec25b86c49d4f11aca9e4ea583b208cc9044e97836e295274ac1b9135122360dd81b9135d15de830888d0aee1d523bdc77b0aa21a74823920c9ce7158c2a54e6fa09229f2732d23909ad11ae23581bb148930c60c18c309cbf14849b081570dbe4eb420095729a0b18646824e5d91121fcc1304e5582625602728c2dd05ca27f271fc5b308fd38e60928bc89c67100c29192830676302a291c4030a46036c28181a69a27344c7714e319fda187485e4e2d9c16421c7524e29835e2732235c46b06a1141e3c885069c4f191419d907888d711ac711c1bb1c3706bc4eb446b8f22149c36981531fc654b488085370a0a11ac8b84e0fa11646a2167c221059d21a68ef80e08e27100c60b45298a86068224dc53d03410cb60dd832c871b06e40dd89ac86a306e40dd89a8865b06bc4cd42278d5e46fa0f5d1d901ae00920a7c0c70935052e0c183b905ea3e1c857832d10d20d441c6814b029e14a438987150b4a07ac1138195006645023d5c4470f5517de2fb82789c1b07649158dfda56209e246ac8d51125376e82291f49ba714f49cf4dcf8a8a151c7ce4dc7801256226e1c79507c6) (ReplayFast.packedGroup 6 0x135c26a85fd094d02461a8852102a6017c2ab8569096a027c297832d03760cc424882830aa2132428584c30efe157451381830e224e4c1db888f1126225444d85df0bb6430c424884f104a0e5c1c984290bfa02448f693a10d1a216c11644918aa2132428584c30efe157425081830e224e4c1db8893112e1f1c8618fa31092219c1c985fd09220e5c0bb811d09ae065426a84a78d1a1a5c3768035082a15e4317867489231b243bf84912ace27e2250d56714490cc60dd832d013e017c1a8852f0aa2132426185570a4215a425a81530d921dfc2ae83312a0e178425084a706ea05dc08e895d0d1a1a5c27781830e224e4c1db8893112a430c42491b7072e0e4c2fe8091089113be45988b11dfa284a253c4c9065a06ec364877f214e21cc8309393144d12862908941114a1a3c4f84457aace31e21b1c3fd2ade125a196c18b00be1c7404f83310aae0d440a9938b2b2206ec264852108ae0cb49a78362865b28249cf832c88af155c2b484b52a0e27ea1b1c05f0aae3164290868f0ad10cb646890c8859712dc2f084568373017c1658363221a06ec19684a10372017c997899a865b017c810832c894312840dd84c9013e14bc02f81b90a16267ca3389a307661e24371868b29e512860dd8ea8892f53944c49572871b0ebca72436380be22342908557066206ec1b142cb80be155c19881bb0596148488683638ad228444ef88cd11961a3a165c1b90376017c1968933135d017e0d7805e858f433ca3240818a161a4c732405f85960b1c455808100be1d3c206879f0a420cc4a9681bb141e2324462868e85970e34163c4c90102027c2978363081e432a040c1af0376020416382cb0662283c52a88c9118a27740a994750e250b2e26481bb01020b2c1638a55145a27744ff94770766054c2518789143e1b2c1ba84171042213c853956714790b2e0d782c7010206ec52a90f117c90b1e1c68081835e02020fdc4b7288d02062648785059606ec19884a72b2a1284290808103f61d5c16341fb8dbe0ffc0ab949b0a424d8477e408189920cc44eb82830f0a1a4c285840321e213bca7292830676035404081fb110e213c37a88ad17c2280a040c521226e14f42b48153140a125c098808109811286aca84a7059606e426481bb09424f9c4cd44a18f0a266c4d184a1130e0dd437c86191339129e26487850596565437984a70f56148425182c7858e2f123d5c2cb0376565437984a70dbe06e426487850d26266c4cf89a502be10041d9892105e60d92253c4c90f0a1a4c28584a70f5620ac5db86e30d960dd43fe82dd17251eae29084c90aa21f14264878519361eac86a47c58a421e1434986cb06ea43ac3d5c11d2075129e26481b9094e0b743d544a7894e2a623d5c1b909922afc3c286930a161b2c1ba86e30ffa0ee454d44a1934612844d246f3ab2a0b2c0dc81bb06621bcc73790f10eaf43d45d346f3899206e437990f10f0a1a4c28589cb139e28bc3ab46f38f0a1a4c28586f28eaf0b7437146f39346267c1dc94670dc50b1e16390d48dc70dd47db86f48b0b12ec2f087aa894f2a6c250c6cb06ea1ff2198c1af09920dec04f81bb09421e24297850b0aa2049434c880306621bcc0a581cf05e6178436584a703721614886923b244228fa2c2c557062e04f42c28a8514f61e3489845858b0a40844d7458594421e34a8c44a78992017c04f852f062e1afc34c837b1e3d1286264837b013e1dfc364814b0a5d126e24d91008597027c297414b8aa20494ab4409f8376027c0a5835109be282a04fc1af099212843bf835103760b2c04f81830d72488450c409f8376027c51342cb8376132425086c90efe0dec1a885150aaa124431584b5094e060c35c9393112a118c4ea855502a64efc8a48a17117622e416589f8894f06ec04f8bc509921284364877f06f6124404f83510aaa054c9df9149025a18ac25a877f0e9e14542aa88b3144a22c43e2849708c647640f583af112a00940d0875708a6151c9814497916622c460b89f489230b744c883c12069115e318867510c620dc8308496813f388c0a5871d06a214542aa84c700be395c0a9818b209240b49c590f1277e152c3158067893e027c24884c70b0a16442c686e30a0a019c22b91328943052c28a90ab2b29052e02f92bb081a1e7c77f85550296055c9df8c37094206ec4628e2902ae128c2008c1689434aec0a581bb0992017c206948109420dec77f90dd0f3e397c4e644a1a5761dd40a584a70376155477f84a10992520471c89d1078e178491089d49dff0cb4250c14b02be4aec3158515098e017c206879f232a100436f84b90312069c28284a100ce51a406f4ead809202da3fec54f0ff9394672894788d731c4435c4529a09214a21b1c363099107ee2a781fa9b7b142c9174d818f2636f2209c78d082528a601691468f3316ac3cc490b86724faa463c04921f5017e372805e91870ae4868481f804653f2224c42908912076a49916a8f4f1b4c3d347fd8f0a487a37cc54f0df11ae61e4890a8bbb1e0c2ee41fb8f0a51ca0a5c14b094e06ec31585550a2a13248ab81af13ba27441d88d810372273475681fb026a1ae4a3e853282970d440a981bb0992052c86d8a288297129c0dd855506a2054c9df84c90dca4aec3ba862b096a1454206879f0d663bfc50f88c51186231c5168a0f0d96)) (q (ReplayFast.packedGroup 6 0xfac93180db2555191e31e927311ae143c8c18acd273e2b42167c3eb25062bec5648ad9156e2be42a981830e1e0bd4918814b06e2027c441852f110213a428785550fce2014407835715d6470c9f8839503d24e7c32382ce8def132437b83968df7017c63f46f980be257c4a9927312951bde02f86f38dea1bcc63f46f580be328a379c05f24e63302371d273194d1a1e2a9902e894f017c25344c9899253b4ac883028a53447c5eb44c9846613246e783df25320e8c2948a75150a1b3c8978a7314ea2a0494f814b0a5d14a693c86868993017c55d8ae5155e2b9c53c85530e1a0fdc89692830182036c56f852515c21a74264902e8a4b154c2aa862b0fce12d4345902f233a2202264d045132508b6a208ae0830f08b42928187099214a434b954717462eb45c78baf17560f34248452980be31dc5d28c871912309c1e68529190a0cc4a2092348993132434b954717ce1b8c5f78b9d179a0f344ee887924422f7a371d54717c6154c9c8811d0a4246c40ab869509ae020458c83af0a5e2204443862b025a418425a942112d608241068205010a18cc5c989cb172e071407f85e1201220bc736469782ae0f9c4388c2f186e207a264c1570a42017c2648bc1172a2f6c5ee8409079a135c5ec95530dae0bcc1b483271242081c89244c980be13242948697199233d46288711079a1d4c4498fa321ee510467846978a52132434b86e28a53055c02f86d70a5244d4833954b007e2c4c08983670412081405b941f2ac51b8e02f8c4f198e0f34273944119dd139e906895509ce22f444046978dca135c1d782c68993017c67c8ccb287e132467b852919e6412c284922119bd132602f8cf90dca027c445884521ee510467941878a4a017c34b8aaf14e62a5c5568ab7156a41ac1e6853d030e44bc55984c90de60cc234bc52506a21a5c5418a8514e229dc5268a8121461a2c6ed8b188d2f41ac0af83e70a7a06240c381a7225e1a5c3718ad7154e2bdc38883cd0ea6224c7d190f70a5e18ac4d695750c660b7c1778ee68dc744bc2a986e315aa2a948fa889320a240bc4aa86f38d161f9c29746e38aa644bc34a902f1102222c830884512d643dc297851509c21f9c95693f1049218cc54d869b05de2a840f5939f1a8610b234bd06b0a7a44bc0af83e7034e061c57d88ed11d62b6457c809f1116211487b852f0a2a1f9c7e582ef0ee60d9403286fb1ab621da292c42909430f7499a4429a0920c0e02f8bd2845b08b418185250852102c25086970dc641645dd46e38852128434b91e5174e49cc3718bcc8d2f47942488bbd175a49cc26b8bcc89432fcc5df8b9f175e2f3c2a99245030654ec34a869d09422fc2214c69708521bcc65a8c710aa61c34659904d0f3a413c08e890d0a5e210c1d784690d3a139c9be92168de710a434b86f30c6e3232379d2730de6334c371d2730aa61b8c8d2852f11261a749bd46f382a60ebc1e9913729ca310c4a0893d2a091b8e8278cd088531a5c0a985210dca50bc2148c7108af1b240a98457193a30e490383cd11263e8c37190f70a5d1b8e31584b5143e0b7c9239567195d115e2a98695066240bc1d7888120c225ac319893b2ae510a60a984291666115c6168a0f10f2559c645445782a6154c3868331234a1a2c34988930a5e1f1c86190511f9a1cd408e861308ae060c1c981950442029c177827c88af2814612887908ad10a6364815324e6052c1b8852f0aaa4aec31593bf096a1ae45168c4505be0f4c17784291da91ae693981530aa61a54198902f075e0f4c44094e5250624f48eb81eb18811a5e65b85fd992217f468481530aa618bc297869d19aa060c17a8817075e0f1489b94e5128231a44a295048c5f413c68345fd8d96052c1b8852f2576176c52a8cd918d60b7c1e284291e25176e2a9869519aa060ca9d83c518c1149611685248af329d45428a7324e629da292c5251561135626a8ab915322aac56384ef879a135e34a833089ab2ac43729273256e2b5c54d83d306611326556916915691286827852e8607017c18184a1094f2ecc5e08bdd24e62e92250c521080e017ca7291370a7a05fc2a381870ad21a1caba84a1094e18cc79a83cd07a63262253cc33187a1ae461344a1880e314c6448cab12ae332a181c05f15962abc55d927315cd08b6181822d272a18dc5f18be717ca12445cc83d3176d12461988695174d10a620c8eca845b0c0c214822d150229cc3ce904f05ff0bfc297442987c24cd2181c05f17a60c0c1a8805f072e339c81683af00be154c214889320a240bc3458ce5092231fc34e852e8923054c9c58555277e3f342cd812d085612449cf81eb0b0619ea248c62b293a1302214c70d234a1d543198c32872f017c674435180be2b72181c6e5060640b41d7944100be35c4641832d066233c4643814b19510cc62a989a0865b017c6b88c89195633cc0a5c371029508b65418a75150a29cc1168a708607017c5728aaf153a2aec573822d8aa61a541e9937d234908a636583750ded06ee0958303228906e657987d8835f1c541148392813f154c871405f835e017a048c5510a5d017e0dc805f0376275a02fc32d013e017c1a8852f0aa2132428584c30aae14842b484b502a61dfc2ae81bb06621244048837502ee13bc08e81830e224e4c1db8893112e1f1c8618fa31092219c0ca83970726) (ReplayFast.packedGroup 6 0x1b242a8805f024a43dc34c814b107e257464c90610bc21a6c1b240d580be25f44bf8efd0659019e927805f00ce25dc663897519ee321416786e280cf054c2ab93bf249e017c84d806706ae0e3406a836524e632040cf8c7c86cb32940cf8ca086af054c9df805f0de6124c19d83fd2ade10ba033c153277e14842b484b500ce017c63f805f06ae03561fe939b2506036c06a833b12e256621abc6c9285e1be460b83af06ae060c388913f11262254861884f045a0e421abc05f1981019e364863106ae111c2964059a49e1cac498805f00b22e545d28bdd17b21b240338bc1094e060c38883cd240e224c44a90c3109e0e44116836480cf493c02f8bdd17b21b240338bd70aa2049434c814b12ba2ecc2f0836582ae559c5e8406780be493c5ee8bd90d92245c48d8b950a42155c2b484b500ce2f540cf8bd113a6143c2f08879242a0f4c4328bb3109e055c34484830de23e2ca534067972a2f74319806713a50d5e364855d0bc220e422391b680cf124c06380e10c9a385202cd24f00be019c1ab83650a5e33942a8924f0a42017c3648059184e049434c895d0bc2467c0428c4880b31b2492785570e56017c02c8429079a47d44498fa321ee32040cf83b48853154402f8c77071a049434c84238bc2257202cc05f00b247d44498fa321ee31fa1daca0710f231f202cc6c900be31dc0a5805919310d96927805f06ca33921b4c05f19c90d960338357249e017c1b28c4b0aae493c395805f06d201641da819f19b50ed69108cdc871b330c0cf8cbe80b314842b484b5068e017c66081830e220f348fa8893112e430c3fa8867035e28c431982df018e238c90a8a7f055201642ef861b10be44ea1b4c153277e14842b484b508b20da41da91d9229204b41c683cd248e21e445388b52582467a1c6c15312c2257c51181eb071a21e21daccc3079a21e451943698bc2143c41c8447222e1dec233436582a61484203942f0df255ca1abd24f2135019e29085570ad212d426d924f00be1c74816818b2716412406088f906ae019c2978365189e329c3198fa11aca225c2a5849f1076121c24c8cea86cb03041d784b500be1b241b28633242e359444988970a96127c7d1883b090e43dc24c8c8086cb017c613814b1865019e81685210aae15a49c5904903161c7461f815300cd0d5e824938b03161c742ab8c3f205a14842b48153249e017c67b832d00cf131c9df806718450cbe1a882bf8f364ff2116c50f214e178418e86f0830f061c60d805f182208b4141832f0f3a0afc95d91010a7a11e44008368865f306c1ab847908b20cbc5c58b8106ca2e32197c05f1822564434b82ed065d0d5e02f8c1115262a545378a8907d611e4941850f11ae2a2c8248356845b061c60d805f18222fd4116879d057e4aec23c83690a5e4e5421186270a123d4c9068c8e86d32e045c6883d17110afe02f8c11152a2a248278479107a14ba116cc1b045a0da41da8b8b17022e3415f84d6876b017c608847918361a5c1da852f0a12108c9068bfd166645a45fb442380be304434b85fd180d0ed602f8c110d2e11e41da8bfd17fe27845998878876b017c60886970a42054ca178c1b076a108c93984571809108e31584b50aaa054c9df8c0d0d7230021dac05f1822301c2ed862e86d32a4c5468a9509de2a22116c05f182208b49ca847917162e045c6845906cb143c364870d170a340a116ca93152a29bc54484d720920f4c5454187845a061a1abc3eb17d90b3e1fe8153219e4efc217422d859e0d5c116836505d61e74ae543658dae017c1b28a7917822e945ed8bdd02ae0da45eb84e7075e2dba1b4c15700be2f0436b851f1f6a111489a90670c5601bc23684b517a22fac9aa83af05e6402caa093770e0a204c21885d9222e11921b2c6d700be057c1fe8e9315962b945578ae7134e0d94570813d06f21a740e280ff01ce0da471782b31c050d9602f8e9307fa4e6c94180c101b6149456f422da7ea08b2163d39b01b60cec1f29283219e1a5c0af82eb0a2a4ab43f38c171f960d94a1086db057a4a94216422d80be08b453c8bc1174a2f6c5ec8521013e222c42290f70a5108b602f822d12f625e477e8ae4845b0ff4163805f15962abc571809f1116211487b822c86af0b3c1f8835708520baca6a4357859e53b41f8805f20922e945ed8bdd17b21c3436486950d0e220483087510c5a0ba40fa93d6859f0a0c26486f705d60b3c197879d209e108c048852f075e11a41ab8ba7076a2ef42738bb0876b49cc5e6870d0d3a48648d24357979e2fcc5df8c31175d0cbe197849706ae2e845d58bad16ba12421abc357177a2eec5d8870d0d92027c440888b20c2211487b852f0aaa460c5dc939f176a0e5628785e11a050d5e3679273179a2f2c2a9870d0d2a052c46b87330a5e143c4408555178641849cf8bc70ea10cbe1418497179e2fcc5df8925124e2ebc5f881830e1e0bd404f855306e21b2c34a8881110e220c1e38805101e13143ff84e509d2138c1ca832f06ae14d42ce85c10769125e1418ce307d6036c9cc84968af31a7434c8d0a859f15e41f594d50c7a0b3c32385530e1a11dc297850b216a48344408aab244a2ab231ec63d1589191e56b8ac724e62ad223bc3eb250615543f3868b08ee1c34343888120c21d4431687130e2a410c3238aac8e2b2b148c18ac08e27))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c4aeb859a80cf027c02c80670102493c17f8ab0810308b41ca852101021e748278463225e15343ce81ad0496189c523824b017618646aa92cf1c01020604081ad141502061c9852f024a024435f824b0c4e02040d68a468103092c05d86190d3a0204ace8dfe8727155431584b5035a291c38693d311020e4c9cf84eb14810e4e3868a45072628ea1cac24b0176189c1a8835913510c7e94e8320845b08b481b822d0f36493c2ab831f156629cc3648ef51ae644c45568b79152e3704260431f845a0bfe3cd924f271214bc09e81250496568405d8dbe845b0bfc18f822d072e0e545d343978a5e1afc5d3824b0c4e323c9ca86971ea231cc367839718f60f245bc84691e650e5e3498c8c872b092c3138396845b0c7c1258627072a08b45f28397a25e14f43ce824b02a64e5482684dd121a068469b8b5304564b32116c3950a5e1afc5f2824b272a1a5c11683b5015a1a6405d8df4872b092c313852f024a148434e8619072a1e742318e5b1ee23cb419e9513162e3a3a1cac6bf1ea10c7e12585552576218405d8627063e0e544e68c8f06b10e562aa92bb0496218405d8627063e18ac8278be50e1a18649e9888120c20d644ed86c9072a2b3c4ea84bf13b10d660568df0863f092c0a99395277e1aa4966841911ed0bfe12582ff063e1e7431383511ea50c7e297813d0d7e2ac41258627024a0c7c72c83518c322bba18fc69d15ea2bda17fd04f05fe0b8c4d442ff8496189cad080bb14fa092c43082ff259a375c1f3904902be20440d342ffa53e0bfc323847709aa18f217fc5150aaa0f848b3891f1842375a033c36500cd0b3e30191b284c73a1418c8f0480cf0164033903704c3092c02f80bb038a189c6f882218c32339a033c05f17a6016404f835100ce0884297805f19ca092c05d81c50aae440402f8c7f29be1a641308df505e20cf449141c580be0712130d59106c60b3a110c06700be48d435f879f1eb107160568a3082fb3a1c6f982531d7d019e02f8bd3049602ec290944110c2155403382f10d524954a478fd280cf564403340d59fbe189204fc09f035a292204fcc9100b2092c1cb817d013e1e74827852f024a2bc4aa386851e42393c785831d06323d6419e8e8a813f05f41cb809f0a5e2bc492786bf01aa2fcc6858cd90d2e462465e40d5a49e15e412586190c4e3d4204fc17d072e1554131924f186e027c5f9899502a621c49df8cbd01aa17f204fc24b249e155428a82ff17e22f3c4ef8695013e02b430c82e3038a222408e87f309b23f34130857f0b1a575c110862301764b3217fd24f0aaa30dc0a98871277e0bfc1f59283182e0c340e3943506410bfe2a9924f0bfa32ec64f8a211876186432b82e3015a088c72e4263872e14542aa817d04962be456c89af216202b457d8695013e0714444811d0fe618641718fcd0fd6098c9f88683063e404c782417d872e2bc49ca8be680b301640d5817c85d7146c631908282fb01640be8365249e16843cd924f089d0a3e2638c1e82fb01641b2845705d605f4827852f0c6e306c23c8509241a2fe2116c3b50d92052c50f417d80b20bfc60d828f035a294450786c9094228b49e48711079e224c44a90c3109e48840be822d14790a3e0c081ad14a2283c50f83fd029a0f541b894ed13fe3e8444a889905de20243e7835903320a3c76542ff80b21c3417f8479035a27ac4f083938d920e5217fc70d05fe4e4408e81ad09424fd45228465140a27c48fa83cf11260bbc1c944658d92135c34a90d707ae27d217fc1ad05fe53b49a98a0b09ae28740c28a2a85ff0bfc1ea8a4509ae282a17fca1d140628544f942eb86ca0bac827879d05fe2ac2175c5a106ca56cc0d682eb0a5e1afc09e8125238e2bdc57a8e4c85d7155428a89ab135a135c1d783cf07ae0f544d2899f13460bac11983a306164a7448592a504f1118e0ab86d723621c0caa2911288af29240d6805886cb06b41ab406380be1eda02cc05900c60d943cd938907df05941f7444fa7120bfa223c05f030d11163198631189910c60db8a30885b017c0db89d2885305941be8f7a80c7016403183648727060c2a987c7218641440ca83930e6a029c65840638852018a1f7c52f027a0fba214c165209e04f43ce904f0a5e0fbe0908e4e80c7018c2a4806307de06dc4ee43ef80c60fbc8b281b713bd0e461e6887886df06dc527406380c60b1e0db8a0a80c705941c88c1b06de018c74b82c70a5e10bc0db8a50858f0f9c867939f02be40a40d39049058e037c5f4844f0db60eea031c36f02ca3a5c0db842d0aaa4e7c50f9273145a0f840c5891f213249e44ac8063046617ca1b7c1b706de2954214852f14a210be364956086df059452a836f085b14bc09e86bf034a29421b7c5550a2a18ac50f8a51147a12d4939836f145a118c1f0818b24f222544ac8fa1046627fa214c3e72506433c8248165058e1f9c5288a2d13fe1a2c289837d0e2218cc94a43fd943e49cc51643b5997249cc66b4391836e29248b28a44871b14bc09e91c886cb0d9402c432f8a221b3c1974365836e0d5e02f8a30865f18c42238d4c830f06dc51a405980b2061a06ac3eb182d016681b872b12620cbc02c80d500be493c5e940d5a49e1cac498805f1f3e019c29780d5198e33dc642927306c6329a06ac72b12623e7c92780d506c6493c02f8c7f059f) (ReplayFast.packedGroup 6 0xa263c3828886f322245b94121899e017c0908378914f1df484d41a5827a1afc0d2456d898215b2452c6d71e4d22365ed805f161d1dde3bb8af70ef22be2441c88317dd1e1e3c0878714a90ffe1ff82f6906f4cb441b48898f0e1de45b148838ef22fc23bbc7830efa2bea198c7770661017602e808680c30ad4178405d80ba01847da487f80be06d4584485b90b643523f9c7f319c921f6660887780be2d42437c96d00be2412181c3031611218e511805f1375217e4e9805f136120be5a0882f14d9216e08e959290b306b45f9485398de3dea423cc7f06e2328a1fec9c307fa2c32421cb3f16f60dc45a5483d96f629443dbc1ad17dd0fbe1f787b681ff03fc6be8d8681ff040c07980ff1af50f3e1e783cd172920e62be928e888b1114615483790064c9c65542ff898e0bfa401c951100520be09e81a490574c34944481f836e2b2a40bc43115b9204e9418c0a90131c446674803a6162eca400c05f168d1fce02f8b708fd3017c0de8a668fcf14848d8442988522c223e5c7cb036a06f453a47cb934606cc4e747c780be26fa3e2c05f16e51ee653581bd13891eae3d58b5e8f6f153c85a47ab836e2b8a264c7b309911dfe70482531c091dee3bd8d7e8d431dfc08086a0861b2f243e5812314b5045e08b830c8eff37b407c8da28ef736541298d8e8ee7372c6f78d7f005e37aa3abcebb04a63a0a39ac6050e6a4f92009c01324351d5604b90c08ea734e46a782591a411cd638e87b484eb09d48c6473389ce353a394cdbb1bd613446fa47159d0637bc1298eba8e2739f475a82531bd1187e30f8e3084bf097c6fb47038cfe4f12145c28b1c5903de42983dd108d03c607b80f11b2d1c0696a8dee852b0a54adc40f181e23b6214ac29501da382a37dceb925be37b237cd1a1262d1bde3d990c68de704147a046e393ee017c4da46db857212943dc46b980ba21fa083c1072b8513be02a84ee8c5f18bc6d880ed1afd173e307864d204a4c342e746a1820a35fa1bcc379155d1a6e156841e8d2f16bc38046899b2a369c12b8d7e8d0f1b4c2ef45c5898a4f4442c85c48d0b508c10d4657a15a355a323cf470ca63d222e2d3d10b8918f632c9372861f4b84187463780ca17ca318c06525150c6e3188e7106363872318c319064a38d2317c0e701f2362230dce131b62097c70245fd84be37a22efc76b29c653ba2edc4ff2a211716a7d876e8b373d04740825f1bd9154630585c50b5e1544325457996e22dd43bb8b7281e303c470545518c8a0cec0e582c323f115362e290248a931a84815442f92ca35a42174535a5761b02296c5c50b9a1c1a294c473230d14962c395788487092c121428994721de451b428584d64baa0d4d0c50351041e0838e09050a381a083c289185103de0838da301ee3622163c2c7043d096e340839d04b5144643e836689df00a403a44eb87fe4fb2274c4f309ea175c8f944e780623482272c51f0e0d0b9e6b382e71abd000e3f48002852b040cada428b852a0a2c1448e1489c704247a044dd85224c7226cc5bf0b863a6a057c0af262a13640c58fe689b30af4a364107820e03bc70844d78bfe09a415893e50f6a1c74391903f0c4513560168d910fb21ecc02a84c9820a4c7a262c2b10c161312066c05301e20332262c267240902ce2388fd8806b00d40598434894f186467e449f93a60b7c5ca449b894a46ba05cc24b01711266a528b62877b12649ce8b57077a2d0a24ccb4f16c60f245a24497892e0ecc1e08b56892f2c8c1db8b2e892354547a64487890e2c9417289b4890f0b7c16e89bc889f113c3188633165111de0a9849a88cf119c99b80c3019228ca233c9d317aa031c5ca40c5818a270406489b4818b030c0628b2888cb51ec5344463961a1784583445793aa17844ed444f965e18d45bb4447a5a63a2a21fc2531bed10be7fc8248885b1a4c2974429a8fe2d621fec1b114d10fbe34993bc876b0ed458289b1037a295a1dac86f137a06cc4cc4397938e18cc4da439596e6186458a4365938a2c3c0d88a6a865b3fec7f3431f815a291a12dc60d0e5108b602f855319cd061e09a90d50a5d049682183c911a9019e29985150aaa10fa02cc05900ce4aec1f740d5832637da02cc26100b21e6c37d405980ce098406a8058823f378473a82531d5d035608f816500be1e6c3cb80d5027a14bc09281871c5e096c725873f1c9a1a64116425b8496096c12e82511c3a537ca9a8e2a830f1e6c12582f102ca1e5c06a852f027a047c02f831f0e7e393434c8186863f0a0c0b2813d023e092c18f90310422080c1078e451c9238940178d8a863f059409e811f1c9614bc70e82551c560abc223939b085e0cb206ac79b023e0594125886101760c7c06a812506ca1aa206ac515098e155c39f948f0fce044406a43658f36092c43080bb0f2e0d9421483939bc20dbe73a825f1e350d963cd824b05e2218496682af27350c7e7e6873f06c9098602c8261063e092c1b780bb1bed0dbe0568a0a863f09840338165023e1d94727426180b2098403342c7807a4662130c2c702ca047c18f813d04c21e7435f836f1c990c7e0b2824b0aaa14544308261063e059408f824b10c2189c05d83650ece1aa4966879d27e20bb412243659c3a392c12f8dba85ff523c50d422d85c628d2092c3650859027e20c94dc812315fcacd40818a36)) (q (ReplayFast.packedGroup 6 0x11be0ec82ef1b86122496d84651e560f7c9378dad1d4911962f4851d08de020c3e0813b0f3234c4087850485f335e46b784d11a69048e349872e818b01ec1778dc329da106c21283af07c21dd417c852b03b60314043856902450c360778a4e810f0c348e180870b764522043c0871d890c3628a84c725463f3400a810f22fe4a4410e4123909a14bc35f86910c2e031c0918464818b01ec17c852b03b607741778b1b1b86106c1f094ed11f20ebc062830d031a0e6c7aa92a327de09f2062c56901890c3628e84c70c56155494f8aed097e35a47d6827d238602dc00d92a2818b14bc35f8ac3232e185c5b88b0901c2419434980c5061a18cc70c452b85de106c1f083af29da370c10c9509043e470c2e985d510ae04f47b5890301064fdc46a42f985de10943ba841b07c20ebc03d8dc30bb20be400a85c90a564714951852f0d2215a61c685a08a570bbc21287751b86371c130851d0bb20bbc212877508360ebc6e185bd0a7a0e6c2b4827d08e24fbc9bb852a8b9301ec17c85bb05de106c1f083af29da370c2e491c51ed6240e2d0884c905f4fe446a45c98bda246a17cc2ef084a1dd46e182610bb20bbc21287751b86106c1f094ed11f20ebc03d82f9038e076c1098ff30b7a3b148e285c70b9220bc42bd2a31f9a043c7da482f8a5e1a4630b83fd15d2255230bc82f16f916f60ee81c705de370c20d83e129da23e421285e91f5616f435f87991216155448283aa8b7b176417784250eea106c1d786910a5714bc5b8882f0a16255217ccf2b05f2457c8e2885685f308340418f910bd2235411c90150c0a4fa405b80950b224b9c7d6407b85de370c290939529da109447c877502de046c130807a846f3c348328c90823707649d994751e560214a148025046e09e49fc93f72a1101ee290816f05de370c9ca94ed11f2014403d8b1b23861afca8481dd03b6242c08d416f80f2573208dcff31f5a08dc08d407b85de01446e1939529da106c1d7842502de07740ed807b01120be40a8852b02e619ec0a0452b85de370c9ca94ed11f2014458d841b075e05bc0ee81db084a01ec04482f902aa054401282371fe60814295823727d24fdc1888fac8a5709f4a138107164d0be617784250eea106c1d78dc3239a04744ac80c78c2e41943678b4881132d345a08b7d16d60dc434a85e11e5101ee58d877511f20ebc1c3824b22da021403d956716e22c2410e814502a2499c0628201004a16f40448b75229e224c44b88990fea1f3c0cc852b137e2ce45b68b27168e241c48182f9018d256633d852e8c2f185c8a7906511262cf45b38fa30d3a54ba30bc54f169a2d045be83710d3a43aa0b7c2192a12087c2e985d5010a05bc42b405185de370c9ca94ed11f2109420d8617286a470c35f93f1238a1e642d58fab0aaa165c9cf807b00a21a0c6b48d2e8c2f0bbc6e1939529da148430b81db042605cc0bd815102821a4631580b326ed185e290861705de106c1d7869102aa3cac042925310af3dac426c9b716822cf458f8879166d1a4629082ef239a559c0bd803f02de1724a1e88d48c2f140c27d92b92ace15fca1543d792b2272c1e983d68c2b28844ef83d11401156e1a28113068112b625689b88a8f00242ad41a9835214042298fa883531234259854703510be6367870d1aaa185430b95290fda215c17c8691109922c609a88b092ef1e5476949758c66485487c953292e30fa4a69495fa4ca257c529496b835a1e0c5234967883610943ca840a92c31c8c7f983a892bf1de4528495987aa0f5a4abc4f328e125563648693290e454230ec61d1f164244a67475f8f2642ca2d0c5a10ebd07960f2800b0a2a15544424953835a2eb20c2ca6d14ae297452f89530309252e4a58a6092a326ec4a8899892a71de4536495193723e044db494b83622c0a4a2c3c916420f345a6480b96fe2d2c59f880b14d512b64e289b1138626ec93e89b687930f241e283d316ad0f2659183c9165d114625684af08a2409249dc9c7124f1df44e149258efa29b2226c44d08a21302491c1131545246e6e38238922f2cfc59e8dbd168124169cf8d4687af27cc1eb89ce9107220c3c1877d17e522164428d6a91f33fa44b348f79eaa2bb2476d57b1b2d08e613b8281047218822fac6af221e0d1410885f491c71b2c2ee485190a22fba198c6930661036606c88e2915f07340e388ae90a32eb40a58bbc8a37146c4288e55258120ae098882a91d7092c05d48e388a607da46bc1cd220923566fe828091a30fac40948cd8ca23bb2465c57d26d123260e68583038e165435d8340918b161c30492e0917b13d436c87ea917756846fb48b9a222256245ad2db1e551c461fd871090a7556c790482b83be0d12388cde7105655b2063c2df018d0c36267830c8a2f1c4428b46d1a9e2214a2e2c2670b89125e02f849685971df41654637857a18da318c2b30c611526368854886530c5c19448b38aaa350a458c6ab162105be01f816e8f4f0fb43d343bb8aaa0eea393c0db067646aa153c1e5068a011413b423d8e4e08f2063c0c7054d22b60a99565212913ae0a99038879f0edc1e743ff87fe13ac19d4187823a061a2e2c0970b891436286852e82971b2c0a548ab940e06dc55741a582ca133c0d244eb8c8a13aa446c57b24a122263bc8a4680c7018c44647878ef2339a3adc05f0eb5) (ReplayFast.packedGroup 6 0x25d45fa418588f20614a7a8c1100be536c52c4185951e24c439586e525761e7cad884bd0bc224c44f686c912ea2fd40c2889522a20ebca00418593da24c42f084bd0d9225d45fa8759109e512c0db8937030a2bf20d2c2d7034a076a11bc6ed1d5d08d602f8b6c83fb07f47748eef0caa3bc20fec1fd0cc6196c77b41fd919a3baa0edcf5f0cbe19ac7b241a58cba19c47b1419983fa50120c2c3e728010606354934b1cd505c6354901d1cd5038e2d780e2829b0ac4157838e828b25141e48b428287003401181130a21046e76586ef1db5045e2ab8d73021344c426040c7924a29a2059c559240502261eb8614810f4464950407b8d161adc2864051857e014202ed3a31fd221a2028c2ef09da0bbc02881d908de017402893f505de106c043807b03b2045a043c2ef1aba017203dc2ef00ba01440ec939102ae01ec09a81312ace10949fa817080bb01440ec82ef010e0174059908d084a106c1f5846f011102ce177842500ba01440ec82ef08de02ca044c1d9118a08e4a84848908ca22d202ec08700ba0142043c05103b20bbc20d8087272a1acc0a983eb118a559c11c408785de014421281d9018e021c04440c785de014421287950a4205bca7688f9023501ee9d983dd060241d40a1956f1f9222749ea405180a20bbc21280678eea1e54130405185de13b403389c500a22d5403d82ef018e34041b240c7967e29ac5bd837d16aa2d2c0d282f50a5e4a7c76382df165a25dc2bc880a80f70bbc276841b084a2dec1d787750f2a2dfc89f8895109e01ec91093f516d221e4596407b96f61b2459f8b4b108648a485381452ace2da2028c2ef09da0bbc6ae805105de34fc6e1806729da106c21283af0eea01ec4a980c7035a2e72063c7b710b210943ba841b075e06b45de885110f218cc16f83711f2e2f7c768939f0c9901ee5288a5513ba287c4ff8a0f24763e840c08371029a052c44a88990a5e213c3e78555214e066451e939f127d014617784ed05de34fc6ae806716960bbc6e18b7f161e0f541b2806710862dec1778dc316fe271402894ed165a21e431982df16d23b44042921080cf019c0ec80c680cf042495d82ef00ce34049fa879d0212155428a84c705de01ec0c2933503b61d9ca868f7515da09f410cc32d0491076e315846f03b610bc25f9148830b01ec3ce810900ce1f9c9c881572442031c0ee82050cf6402c3818366818f031c084c2ef084a019c9fa879d030a04240ec807b00ce0bbc20d8117822e0d141a087c106be0d741ad803f1fa10616084879d03b201ec03382ef28ea48840b8c171105e08620b8c41b0f3a0d6c1a08117a7be38dc9b4410985de10943ce86bf0f2a1dd4297806705de106c1d783e70212098430b83fd108236f40b48a6682131e7435f87950eea14bc2a787e72722055c910807f023a050411b81130d3a0984190820506ce1b1c084914f20ca224c5b38fa32a5d04265be842316d501ee250806780ce076403d80c785de11ba043c515116101ee177842500ce076403d82ef0f3a2314063841b07d654242448547010d031e033807b016702240ec879d118a0bbc4b3841b01664b6c96e80c722be3eeca0182bb054e1f02063c2ef0f3a106c05980871eea23cc15d86c4816707642fb8489284902263ce9475010f07641778e0d27d238dc970406785de109403d82ef0eea1e543ce80870506019c04485550a2a131c14182ef083618ac23480c708de076c059876729d602dc576827d058203fc8bf8473120a096c9bb40b388de155428a83bb1f9a14cc9f491bd261e02cc147827d05760872044c6bf0a5e106c23480c70112098430b83fd15fe29748b08b30811314bc1c683fd129606940c24067810e0a0c3ce87950eea01ec1778521083605bc2348089186e155423781c703ba076c033812d004a08d40848117116619ec13e91bd051d045e0638085052904262aa809325fe2bb413e40c784c212b2044c7950eea02241308b3881131e7435f82ef08360ebc29080870f2a1dd403d80c703ba076c0b8808902e21afc06381c70a5e1a74141841b08d247340b991c702a2045c10984ad18da34ec08480f308c623649ba84c101a6385a0b8c0852ace05c40b94089823a0504a7f808902a250aa063c32120fa3daa043c79d0f2a1dd403d82ef018e259c20d8469058e18ac23781db09c212fc6ac808689c3155428a92ad09c210bc3b385bb29d6431473d442f8aaa145426383bb1f9a163434093e9085e0a3c13e446f8aaa1454237800b11090b1e20d83af0a5e0b1c02c891714ba2cc41bb8b3c858f1afc297838d0d3a0b1c77040c78f3a1e543ba807b05de14844b3841b02de564c4138153075e047483e808500fe50bc28294290a56084c044812d0c563b0c01240898a5e1afc02c80c7011114ae11c91c306411416130884c858f0b7c4a84239aa1217c4a1e88ca80f70bbc276807a83cb179c36a40c58d861c1a03dc07b018a01760ec82ef04720b1c28a855503ca258c2bb85c70b96017410b42c783b20bbc282935f12b60b1c8af943b245514160ec848922b64b6c2ad915f291a3a94795423983b20bbc28e823903ca11be2aa8d4b11ee35aa11cc1d905de11bc416823926be542404185048473076424485ed25ba3dd411c446f83b20bbc237935f01061414a8483df046649bc63285f68a0b15ec30487c12719))) (q (q (ReplayFast.packedGroup 6 0x4492486230b2217fc70742498832014412480a884ab0144156862701a90926abb81b1887e3a2a0d7ce8b04be3d4a0cfc61917c9061696789b88307186465a414d8da61b5c2034125816e035200bc01710dd036e0e581c71b3a495405440c384f239ac05440178b2a071c010800f0b06073400b80c301b64aec551834e81b7030c00b8595038e160c0e6879d0d7a0c82061c0c3002e071c0e680db08320c842ca8583206e14d206dc0510152072c0e394151cd5030e06181cb039a0e8c86c89690b22162c0928649127a036c3198ebe824b072c86c81c905da4e6416687bb094a35ca06dc1cb039a0e8c4b485910392162c324893d0c663cd414b8e9e8187014405481cb038e073406180db1ce20954a0a93b681b7030c00b81cb039a0e8c0e38389064d030e00b81cb038e07347558e6706323aba00bc8a901b624540a680171272030c1f6894f00a202a42c881cb038e160c4a686230ef239ac20c95368187005c49c8bfb128e22a402880a90396071c0e680c281b7005c49c8bfb128e22a402880a90396071c0e68469018723d463a80db015a4b2c9724017802e04944a383e10a61005e14188a9003a005c48a80dd0186060c02880a90b22160c4a686230c32384a0c1c8a9122a05360d8924f11a5049602880a90446036e45480510152072c47a8c75015a374205ac0110396484a011c71d29dd007e02f8b3880230044a0780510b1e160431492d9003e10ac884814c803f378c008898d003e25bc2c080110b1e18842c981250d7601444978f50803f0494216898a80331bb477c4011921223040d6891d01b6014405481af03060cec008858f0046007c2c4858100321e6c77a8dc1016a4d344a086491a261894a9b82031d41036e19d855718b206bc0cf8ced067606140928913121e23fc47d8901037a0edc43c88cf128214840a980db273650ba0d7c90919da155c4cb41878aae51520c1c1870efa060c2ab8997131d061e092898a830704944c5878912dd058e76e84151e3504960b181250306237402f88ce8307058c0c18185913e017c45b4183836e058c0de88fe82c7049462d8051024a004401185810276060c0f385f50b0201440088183024a008c09d81630b1e007c12280b50c4604dc107937f1b1a23820c1c58f00a2007c00880b50b0240dc311814c82c70144008801f0676008c00c816301b60fac0c192892699060e2c7858100a2060c81b862283070144008801f016a0bb409b416382c60144008801f016a06140c38183026d061e028858f0b0218920c2c051003e163ca98940082c71b4c09281852a46437c28f8162830b007c02890410676360412087930da6004405a858f0b02188c09b814d042213920c1c2ed11f10496092940f00a2163c2c0879d09da40dc314814d041e084437c414d8152163c00f80d50d520534122413798ae09f405441258022007c05b40d584fe4b3405440bb81762e4c62383c3187902ee05d83bf267102ee5e783c1178102a606a8b1500be304482780d5162a017c60880bb125a44bc29e852f08f2142422c84c31262154c3ce89ed12562e1c4f3875f20d63074601855d0e1a1b3c39b841f238230241d784691e7a060c82181250866224c44c8df71e420bec1a590c3109220d405481af0891035658a89ed01aa0a4c130829301aa2c5402f8c1129ea017c6088795183627b435f87a91eb1035658a8c19030a04dc0c382491262300c14a84790aa60a9c58a89ed01760352153c6cb0d2627b4211429580be30443ca8c1d0d96061423c89310d26154c4f682950bc2257408e9593170d0a561ea83308493017c60882491516300414a86c70d92301c3ca917a852b24c40c290d31f4621d42ee84788493061423c893111c6061449888751f46434c5474187830a11e449886930aa627b48d390d5214204744458887109e061c4718a8a830f24c438785212b2655f46018931030a1a4c285884509a611e422c84c313da1b2c779845b106a157c5c24137962a04dc0c38c1900be11e4608897112621cac0c284cf119209241f38295181e24a4ab995b715190a5649881850d2627b48d390d5214204744439391109e2a5436485dc8493061449889ed1706469c86a952114dd061e09b8b15035a06ac60c8931162a27b44f2899d030e4e4209bcb1500be304412483dd1f92524c180910b20ea43a4498872b1602106caa78203067e0a3c47c8136851f4f7c96e824484932c5402f954d182108e61f694d283d708ec1d641858a5e09240c281eb1822017c4d941eb830a24c439589ed211a07ac13089b283d7061484689ef0d9224c438684790bc2228c450862b096a143c4f68239136626742a9828f13ca489c77989e30d160f9c0af8d0126ee3f3494181a705ae01340f582cb13d10a3e498908d13de1c342f0850f13da43a448f89e306ee0cbc44789e907a6036c5fa42498a5e061449889ed08f23f0c2878c1129ea27244d989ef0bc21c343648d0313c2574c11cc47908b247520c2c75904722bf411c81850eb2155449889ed00be30443ae8b8d08f21c3436485e108b2143c68191d5170108e60c285150aaa1b942638153277e11e422c82390eba304402f88f11c66178417282f10b5a3b6a11cc1850c5612d42aa8153277e24c439586e526e227b460a8c1110e208e486d8260847311e449889ed11e22c7493388d10bc2) (ReplayFast.packedGroup 6 0x178437684a71ac6115c26884790c1a02bc2aa856327be166c32d8f6e815f02742a3819b015e1a1222bc6e5123e3ccc6f88e13032e039c22b46eb80a209243cd84390dd613a438046eb80a209243cd84390dca1bac12185951ada1bb437c93df1e951cb667d859a8df3131c2aa86c68dd70144124879b08721c0234dc69b08250dbe21c86030dd50926028836f11d610e42ab83330dca107c89890b1022e1a6ca1e84f3049212cca8886eb9aea16c4a95424980a24c4c12486ef0e291a6e21c858b056e16c4a79903e86df0dbc02888eb0d3603521b7c6e500a21c2c475836f035e0854375868f0e5a1be44139101234214ec39a93cb09d21daa39ac95f0af206b444146f980a21a3c475836f035e1cd4028868f0dca53d437c8f508e6b1b94397c77712be06dc2bc468f8aae1a3a396c0510e1623ac0d786eb06de1b9495d841f0e5e42a41ca873506a21be40b6872d063e361239ac051072a209c4b5819e8e5f23ac0d784f10e221584333859a8e23151c72986c68e170144380c8eb01a9046e689811b0e02093c6968eba8e0723ac69086572b411be635f80b31f710dbe0d78d6d25aa1bbc1b746e98362375236dc8532ab63c643748f1e8dab10e447595a106a237c2363c5470ab23fe412046c5887208543614385881a360c6e48de51b9a37fc0b68daf0fae20341c08385069a1bac6fc8419035d1b0e2568da71be203e450546218c4250f235ec01f16691ace00f8c7e8d5b2cfc3bc8b408d532cac6f846a58f3610e234fc60507e11a762fa857f1eed1a46028850d03011a3e01187488d0f01449b385d30501189e36c8f770c4d1a06302952a8ce31e448d44011839600420a1c01b028519ae18b87f68c4f1b4c45e41ffa5f6030a0b0c16103fd15764578016839307243134275808e09d207bc0f700a109ee3fd827a87e315740284277a4aa09da1d3c8d7002d08f61f89493064e0e9c11e830b05f517360e6868305f502be04e80ae8a4b1734292463986621d22140c6a90501032631c8a4b13b603244fe42519a92353c1288d6284c30c5c130465580da0092288c3370a21192646480168c5306f452d43b58eb60ed2136c59104d9189e0498065004918961a583aa8c2b017c593427f89c2185205dc27f01750daea2789a683fb1b7c1b5412d825a00920edc5af0422157c09b41a583fa069433281da85ab175c17d42d39daa37a41278eb484d30b4c16a859704d10f5e3cb83d68497092c68640238496008a153c24b0e21097e125825e851f092c15340b384960a3a054c0b3015105c6125817080a301440544623849622e2030c24b00c1188612592488c3f092c86042ff84960bfa2e7c24b0b9d187612593568c2f092c39a45df8496177a30ac24b0d0d183e12587548c13092c36d40f7849603da057c24b015d17de125907e8123092c04845f584965302040c24b01010e5612583948be3092c43043bf877e02a22f3c24b20c5177612590048bab092c63a45d38496343a199c24b066517261258fc48b8f092c59d45bd84961ed22ddc24b175116b61258910817b092c05e45a18496237a2cbc24b2abd1656125934a8b27092c408422b849608aa2c8c24b2815163e125901a8b17092c8cd4589849640c22c0c24b182515a6125905e8abf092c8f7455d849654c22adc24b29f5156612594ee8a9f092ca8045478496183a29ac24b249914c612590128a57092c543451ba4de02a228cc24b27c51446125941a8a1b092c9f2450b84964982282c24b282913b6125901c89d7416c05444e984964b1a270c24b2589134e12592f289a3092c98644c384964632256c24b191d0cf6125833c8943092c89c44898496217223cc24b200111be125901e88cb092c7e0446384963efa22dc24b1ee511261258fae84e709cc05441e78496079a135c26b015109c613880a884db09b4054426584ca02a2134c2690151099e13380a883b30764054424184960902178c24b05e110e61258626848f092c123424584960912140c281015109ee13d80a883bb0774054427784ee02a2174c2e9015108ce11980a887af155428a90970d5a1464352843f20f61d14026871b23ba0f5c21c4087810e02a221fd2ed0d6a4dda217c03d008a36320ffc3f103fd10b623981748257054c72a817702de04ac393842ba1260092126cd491a9e093469c44239bfe37ec3748e00882b0ff429740038fc2000a1fed3ab0e5209747258f3b09a23d420f5d34903ad004600881ea8167004405940878022021a1f3c0110f4d0f5e008861c81a7004406941a9802206a2068c01101a10f56008851a879f004445643c9802213aa1e1c01110250f0600884e8877f004430f43ad80221a7a1c7c0110e150e36008881485ef004417b437d80221a3a1bbc0112ae50dc600890c486cb0044720435f802220721aec01128d5010e008804286b700448d1434f802239e21a5c0111fe50576008815c868b00448f5433b8022477a198c01122310cbe0089076865b004485e432780223eaa180c0111f590bee0088596804b004401242ef9b4e0b1e0b68f1a8247153c09142bf9e9e19747a340199dde006476742a78b06521214bc01112c10606028818101510a561cc841a80cf0c5c0334293802213f42a590a50146035213fc3cf29162f7213ec5b1299509e62d3803b08ba49fca92419ba51223bc0cd8f8884bf)) (q (ReplayFast.packedGroup 6 0x8146998d5f1ac2354c6948d450072109c086808f000e446a128c4e7010d093e04382d7049d00c604382d70062093e97a87328063021c27e8fa709e213e4240803105ae071c690865703b2094408b90ed04ea081c14582d10a562a720eec4c70a5d021e04382130996131c27d84f1049e16e4a7486c10f2e1c1a043c1dd09e213e424085af038e132c2638537010e093e14982f883bb13c427c84810b5e0a4c13581dd0996131c12785ef1a921b0497b8414810f53a436086fd0bca021a17cc4c705ce14ba135c4f909e209aa0eec4f909e242ec0ee826b8422083c24041dd86a248f402381c70a8214fc26584f909e2077424085af068a17bc2af826b0c224acc26384cb0d82353c2a085370e964ec41a182f9098e35dc695830d1a2d0be6263866905f214ba1a1c4cb0f3e1d8c713815d1e4a121c24f81ab06d5077691e85410996131c29b821311d607741a194e90d821e5c3a443438a82131c27d853709e21d2c6b08d4f0e0a0d0c91a82e5149d0d0e3328d76863f093c6a442ef89f613f41b38d271a3e346c68e8d191a460d2437682e31439093e690824f1a9d0a9610887068527012ca7f422f9d76093c76d421b9c56094c70e41ed83da376432c8ddc83db37bc32e8df283630c7c5b9419b8562409208bc0510872066c0d88425262601441b78d732152158408b84f109e6135c259419b86a2014421c8333206e155c0d89131287a10941c2819b01be1c54ace86e90cb2115c0be419b80a210e40d88351084a0e1419990370aae44c4a1e91010a0a16d4107858b066241ec19e80c702ce22ea063c167018e56840cd8e1a823304640888342833719646f941838ed252da0a2c6e12976175a09cc13518a902ce0d880c300cf0d4402886a500cd02be23e821508f5022603f821a80cf022402880b3027203541c982ed08321e6c3ca879d0ac6060c03381451a0a038414980ae828b014430d8067028a3e6c06441838a8e16844728449033502be09c85630f3a022406a805105da10646b186c7030611e43068839015d060e02882ed011204e42b180d51ac61b1c05984190f361e741c99289028b01441a7959d1a0a37e46da8f4f032e0a945cd40b3811203540e5805107260bb420c879b0f2a1e743268293069e02ccace8df08273022406a805102720bb43ca85ce82730144044859b05da03542a38419030612bc09c86190c5504e602882ed011203542a38419030612bc2cd81451ada082c10a83930eea10347a7879b0f2a113c1308da71e663a7470982a50271060e2a381cb0a9e027470f83711f12002428084ab0be50516331865b1e9d04e602a816d069a0e0411781ec811302243cd8e3c8113083c0c1805101120bbc09c8eaf04ae23ac6f0413982da365412b88eb1afd0226107808902e6071c0a280512b4223ac0c28df08113080c1078419009602241b093cf066e044c8d881388113060c20c805101120e8c19b869c833f15fc2fa40898f2a071c0448145883201443cd83770da9022620c818300a20bb4ab8862323ca02243cd8145035a067c9db8bce8c4710640c1805111d64b5a1e8c337282d060e028820f25ea4bdc101841903060d849e791b10caa0f446c695a11be10f46025833720210616028879b08a1060e02882ed041e4bd497b82030832188c0c283d11bc2372c6f4834d0f36060a1e8c0510c320bb420c80510cd602b407c8b27168e2c241e88d9e8cd71e6c52341859b4e37c474e8f331e3603e41a681848cab014420c81c70f3602ca311c1c70b424a0c472818b0c460dc67c488e506e1188e0ef86228c571e6c52384bb19fd17a630c8a468a2713f427c84cd0ca912366f886511be509263bf8db083631a9402840df80a2037c0d8879b087223ac1c941b186a2037c028839304921b9402884390666155c1c281b1226250f21c2c05108721a6c86c41b180a2037c1c281b104921c5432c8f1d08af162c176903e836306c4759438580a210e42ab82492626507484784e90b2242c408b84f309190926028824906a323ac02840df80a223ac06f80510493036c140827708720ccc28586050f360bec66285a90b622aa206fc2ed00cf09243ca80510f3610641a78067087223ac06a8d6d03961b9c37680b3052619347a780df089d0a4e2a384bf0896173c25540df8eea037ca378df111022cac056906122ee18cc4fd40df863e37c2059c3950c32291c0d681b7033e0ddc1a84067869e0144124879b08721b9410a85e90bda23ac06a81cb08ae0c9c05986c300ce0e546b1938327e21afc2aa85bc81670d3c02882490f2a17b42f4879b08721dd420c88eb01aa072c3728457064e151c10582150bb2147416b8fc9016615543158ad3033612d42388451246619dc84088650d16213c37885130da902ce02886e504921e6c1a7841911d610e406a84570bda17a40e58327060a0c5c10582151f724904a1b829301664b7496d80df123e11441c295a102da369a149c51d02de3e944ab947508fa0d2c01285630525115e12182410df216349ef866b0d8a3ee4970922125b911460cf8619246e0d421a7c24908ae1b9441c80510f2a08543cd843911d603542a38479048a002c25384510aca43ec1a793770a9a123428084f912ae50ac3e093c11ed61b121a7d15b236a0d3c25944a789821cb222bc05104921e6c21c84190dca1bac47580d51ada) (ReplayFast.packedGroup 6 0x37e0e28b5881931c742ad40b78dae1392052c455275d017679985fd1cf9011e7238e991c223d14740832b1e85007608b823900a223ac00f8051003a1b6402e93cb014a53d402340a58aae501a02ed3cb0472017400e84ff211a014400f81810e1611942a785c509d212cc30d80df0191017611c94f3003a13d436f86d909fe423400f92bb084a09ac2b5856f1faa060c29c8211041e12048d084c109664eec772813b0149011e9ef86bb048616e406a401da9a6014400e857d008e045c380842507d20fb400e857d008e45ec8468051003e0d4402e85af0b721b6c0f0820f08b648b43b2816706462a941118ad4814b02dc028405d806a0fb42c1857d0af64234290875d2a5a14ec3b5864b1186518405281e103c60544551838c808f45ec028805d1d1a090a00ec047003a003c0e381cb00a2045c05c80d4808f09cc023842481c74b748ff4047808e045c02e870a808f01741a8804680bb45ec02884e90ee20fb42ef4047820e011c10882030781011e00f81070a3a038c092851522f614bc08b908d00a209ac4b880f107da011c02e412580a2083c19e80b6820f45ec84680510ad615bc29d876b118623ac078d2bb00a213a408b80d5041e09ac1f6852f12e2423400f8211016e0cf436d80472b3a0cec0648db31b6e19846da40b782e6059c36a4047a57603547ea801f0db64224ace95710e51007e28f86d30f22049400f804700a241041f3903704fe0a94283825f0e01011e3c8956b0da61e4428f8125003e02dc33880f10a0e0cec2a491bf0c7618fc19785cd054a011c25286b3020e2c4c7ba862f02b70d5c4df4107863650ca078c7910da6147c2b791e1098102de369871f0e420d6c3834047842a1c1a00fd1bf024a1e44369851f0526536429d90f30ce2007c35186b10676011c3838551026e23ac0ec40478502030c04b87251eea0cfa00fc51f0da61e440ff80f129b2155414982750a7619c429290f30a6e0a2400f813705863ecc05b804701fe0d5a078c2130e0d011e149827529b214ec33885550f22007c09b90f3058607fc14491bf090e011cac58428816f0b0c254809d02b5011e35e81371066193c5898c6c803f147c3c886d30e0e53640ff8047016e024c8df853b0b7219c414481250f22084c10385ef003e19141ff84c119f603c45ac86bd168e0db478b40f180be03c4518401fa9b215540ff8047016e2c4c04991bf052609d4419853b0a7a4bd41d5879121e60a241138fe3020e31b400f88ab0d79041e243805f06d606dc0834227880a22941da41ff852609d4a6c853b0ce2155428f87910a4a43cc14080c3044e025c9388dc7058607fc8118201042d0b9e22685d68527536429d8c350ce10a263c886d30a3e014481b82892602097a144c79100a24104092851f07ce09fc475813684eb155c3c542278c1617fc0614107820e1b8a092c017044e147c3c881cb038e003c00e86010249094646d81b711f906ce0d9827518ce09d412781b30512147c1c3825113be0edc0fa8f1306c23c940b4816d1c86367c8058215112109d612781b305120e1c149932d04ea1f2a149c97303650a264b9916f00be10341c389b9077a09d61b98f128367017c206824f138a270c0d9878510be0a249f38275138d0a2e28a8555253a1a0c80583ba8513093c02f89c306fe39dc4dc4275876e1e7c79c42518366093e12780510daa093c12889af04e71e3c38b8557022e1d22128c99900be269c3cd8251134a266402f89a70aae045c9b342519332017c4d3814104a240dc4d586c916f2267c176842484d7107c033841a84a30144127c9a700be26620eec05b0049070e02f89c2828301ec3a78141206e0a220a0c07b0f021df451a407b9112045c0a080510eea070c9c3874511ce249c2ab93670efa26ac515807b035620fc4ed880f2162145c27b84690345070e3ba80170e9e070c2ab87490e3624ec28f81e50759070e0a087750efa40dc50689ab0386155c50e9367100e28aa0e1c77511ce05043be89ab035641ac4ed4141a49e2222086c079004900d60ee8537021a00d413984c7000e3f5c278856b08721cfc173410d8096083c036c4c7099a448c09d4035898e133401a806d006a131c0038fd7021a0ce4173410d898e001c7eb853705ce150401a88330e9216e426587970d8101b60258337028100d66b18203041e01b40868265098e001c7eb8d49006a34546af846104223582086c20f021a13ec27e8367098e001c7eb8d451aa6355c19e83491abe359c68a831d195a31c423095c91ac1043610793b109f613f41b38d451aa6355c1a48657157d01b60868271008e071c2a18541099a13e427e83ab0406025c012820f098601b2086c2710422131c0038fd709f613c40e18d49021a0cf43828d5f1ac2359c1278223041e345401782031a89093e6ab82111ac21bb426380071fae357c6668461041e34520e1c271008e071c10180970b26083c289410d8422131c0038fd709f613f46ab8d5f1aa6358410782032762345432b83671a8a11841a48abc810f51dc8ba8a36800f453400340398f8a339a01ac05109f613f41b38d5f1aae354c6908d450b3e02341a486f5006900c62ba8d4e800f001c02584c7099a13f4ab3813a800f00c427e80071f4e1c0a018c1d9010d001e003820f1a9d001e04382f9067200c41278d4904a2071c85b81c30426)))) (q (q (q (ReplayFast.packedGroup 6 0x3de1cc8b910485038e01e809303b9037636b8fce818f007c02c40c5844e0de2058c4f5237101b602484ec809728c402f83968013014400e804b002a4aec004851f206e045c47580b1050206bc06a806d018e09ac06282ad0a9a1284329935a818f00740049037016201b402888eb022e035414080152576012c028826b2706031c15688e916260912063cf6b29963882036c05111d6045c256806c8163002408b90370a3e005495d804b00a217d407b81db018901b600a8051035e01b41ac86ac8013002408b8015022a1d12004c015257614bc004801d01c602c40638c970efa0162063c78300b102c60288b3f1682186409183af04d5002600a804b003a014400b810f028206042fa81e70422083c004800b001a0bb41c6826b02ce093c350862f01ba02c4aba9099018e0ca20c0c0152576012c02881810d7e155c0ff41858472111a0c0c1170282043c02880d505da0c84250826a8283045c08a80510096157c00a83211ed601144914115802a4aec02580170d7e1b042c38066821f005421240f7821e03dc025805103ce002ca6288e90d7e19fc1f8851f054a1072087c01d009601440f3800b0abe1624297810f04220bb426985e71ece4d7408a410f80a2107434f83fc81ef155c0258051002e045c3a2806703fe147c0f240678aae18e2025c01500a2019c2f880f700962a8c212810f041e43fc09e40f781ee019c2dc85af00a216242f8852f11d6050208ac05111d614bc3a281810d3204520c0c05111d614bc25680e30d2606c421141418db60456ace872881ef019c2dc869680cf045c03340e3992a324c3bc80591679019e00a806680db0504508406780da019c2be805111d60a0406a84790bd6483c050c01d12be15e439a81b708ee1dda036c05111d606ba033c57b00a20d440d78d6d00630354140801d033618f200cc5150aaa08cc28d929f06160c2494e83bb254e3ff4144401580a208bc0c28015012e172200ac067083608bc01882c307d601b40c280510426045c68880f71db600540368213022e019c10b806d0426045c033879d0f36006441e401580ce014403681850426045c20d822f00620b0c1ef846507da0fac0208535067a1ccc3ce879b04b606942b1854b014206441f88015022a06048e68528806301b40c2804100a2084c033841b045e00c429a833d01c60f8c10082850e66173c033841b045e0e741cd80510a8e39ca07bc26d04ba19946f740e380a208bc08b80670b2a1384136805101c609742468dee81c7019c76d86511dbd02ce770825d1be900c6028822f00da061410280410426019c20d811725ea00c412084e10a9e171c05080e329120694028801d0df2158c20580b30e22055ca1c40e3845e0144121858d0afa156412080670836045c10380f70f3a007437c840b0166038a07bc74b25de439c07b421784de0142103c22f00a20904050855909c2019c08b85470b7613f473981a48063019c20d83e3045e0e6408b806d030a4bd41028051042608042e7806700a21e742b1871100620bba100c067083608bc028811700da061410981a50ac6354438840f7a5ba03da00cc6ed0032194477d418580ce08bc08b828100da025c30f805080db045c033806d05020614028821f0836085c1ef83dd0b9618741004185822e019c0368281045e01442ca846b083506063cd853327bd03fe6cc846481ef1054028406d80ce106c117818501ee03fc97a806c81ff182c7f2406d80ce01b407f8051022e081c127895702e606142d785f515a6448c3cd822f01ee151c20d84b31faa1484388856308fa33ec52386190301081e10e8d1080db014411780f70a8e06142d7806708360274268822b07c24eec70f81e700da158c38840f78f36019c20d8051052a08bc16080ff022e34441ef83e5058603dc103824f043b05b44768d7e840f03fc688816502e655c42f48edd1e9e37c46d38e131d3a3c1423a87dd0bf5061607b8067043903de10380f680db01b439940f780ce0a54117841b057e0aec07b811700a206942b1871109fa150c0188d25224606840c242bf80a208ac1ee8488852b4bd4117426f8c3209b615f8edc845f019c08b8351026d067e1178dee80cb0194a0c40bd866e1d0a059c0b300ce014420d83dd017a0cdc0cf83d0817b14bc0598fd50f3a3da408b806700a20d441fe401b862a006c13640b380ce014414a80b304ee0a04302873f0a6102ce03380bd083609bc05940bd80ce106c03380c3012e014414a8683073202fc11587250b2a4de405e8314852b045c03380c3052a019c061828100a21a44125858d267e0c3a18ec16d049d0c6e020851885ab13e426582d4861b1d84a2e401d8f2a0072099c4c7296104b6099812c860b4ea483e41fd880207f2166c2e9059900a6014807283fb057c0fe42f99bee09747a9401183160fdc182801107510a4e113805882c3005c01293070dae058213dc09d012609ea144c0d5026e0cf4174427f8b621cfc17b832d2b4509d63f287bd265509ce29381e4844f097c02f822684bf40dc111423982fa196438a42278f0e33a2111c8a706d2229c111878116f9088e4538b5e84433b041298df483ff4a1c360952b2485078e0e381cb01850716a29854a8307088402f8394830310e47a0413b9f321db4092c5ff0659034e06993dd0049041e9d9816f28ea0d7a078c78d27b5) (ReplayFast.packedGroup 6 0x153c30e941920921224002c4c30c1e3a742178da7020602ca001c02d000a01d400140058b8616fc0374003800637c402b8e8500963d1c1058e9d1e3600143ef87d3263207549c183251e762c2c72540059e36014c00180d5013a37c401680051b4e3a140f982a1068e0d247998f0510da044c07c816d02e6093a025c077000a369c02880031be200b407c804b1462007c0e14077800a369c7428a290fb21ecc029800301aa027402b80771d3a461431b85e100f101de6f880f90bc213ba001c02d000a369c02b80531d0a01d404782670fa23af40018e9d041618c40328f4700ee01e678d80511b4e12fc413816d15b6017c532407788c24ad479d407580f60bc2016ce85000a369c016805700a60a0c15982af1d3a035499480930fbe1f4c04780df006701242614005819a014c316807b0c7a3d4c00282f1055e16b406a40059d0a16740298f1b00da01ec02d805703a61f443eb87e10e9a1f0c03a82091d3a000c1508ebd1e6602741338f85033a37c403b8033000a392a03bc09d00b6358c01f80b50216044c782834905fa0e1c2b18218800b04740b48193024e1af40858005067e492c1a3886c80eb0acc1578e9d00063af2037c1331e8d015e0378f4700ae369c7a0865f042a3b72037c65b1e8101b602d8e85062e098c19280171c9600fc08980b501c6035202bcf411d0a00b40708edd00ae3df41058e9d1e3613542d385a51e763d4403681d1062e098c1928ff51c9501b602a8e85005a13243ec405781c23b747a080530c5a3df402b809d055e151c70f806d1be203f478d806f104e0c72036cf4101c23b747be805700a60abc1058e9d00aa3a1401692b51e76169c22f8f1b02da01dc3d687af0fc21f4c15081d71e660c5c250826280af3a141058e9d005a3af4163829b26521f943d9805500ee12f4039405381163b740708e1301163b7402b8da701de3a14016805300ea030c04b807902ca01cc3d787d3011e01b406fcf3b1e36169c0eb832508de392a03cce1301163b7402b8da701de01e2047ca2903aa3d1c4638f3a80af01d401e808b0186025c76e8e131d0a023c74e805709ba1f7c3e980df03aa3ab479d40df811605c2047c08b0c5a037a045c0751c26022c6d3808f04ce3af42b987ed0f4a4c841048e9c819b08547a3408f91d601d2045c0751c263a1447582671d7a023c14e85730fda1fbc3ea87bd14523d1c0ea8f3b118e3d0424a80cc80f30c7478d40759c2637c414080d501d601d403c8da700f60394045820b1d3a0a8c371408b80a603940458283055a0aac79981231d3901e6140821500eb01d479d8f471d0a16746f8803301aa0a0403c8da701ca014c23092fd03d64d1c3d683170fc200249908e9d05560bc203cc281041201d479d84271d0a3d1c2ce8df10066022c06a8281037e18b474e805726424cc43ef83170fa61e8c8a3810b00123c6c9c1832504c6392c9838fcb007e0e7c1fa83a10732051408a82f1047a08ec1af816100f204fc35a879e822b3d1c31e8f5280eb3a147a3859d1be200cc04582811e3604546d380e500a622fc0b38e4b02d601d422c814108823d420b5ce851be200cc0df87ad0f5e1e843e9810b2a4a0c5c384938282cf00cc192816b037254920a0cf1b153e1bdc3ec41159e363a1423982091d3a4cc419293830882392a075ce131e8237c4075808b0cb63d1c7a08e13022a04ca065c053053e065c0658fbc8267082c74e412384ea4ca208ac057054639a2070c65f1e81037e106826c817b16ac2e640b380aa0a441a940b18cda3d1a048c21108fd02067ec8fd501623fda03dc01500a23d4c00e808100f6271c47586a881030144475805105c63b746f8808101f2021e1078da6810337c404080f91b4d020606a80511be202b41718edd01020abc0738e128103035400e8f5300a21a3c10a85791e8e147c0f2803080c7017c39180e1003e23ac04080910166018c14087530c0a16f42aa80df0ad237d40438dd680c702cc07082a711d602040488985017a059c6f8861900c502f602f8dd71dba02b430c8a36810f007c29780870d263942059c08111d6007c070805f02460a0405e85f1246a1afc0598f50817b05041fc85210e46041a048c439026d02060a085210102024417893b30e460fe415882af298e140c27f8e5503ee0d7a048c0e100be339c09180810396007c0a082f104760ac415794c709fe1b640fb8091246a1afc30c8f508123148409685550fd5020647581410a42038439180bd0aaa020406a948f05e20a3c04882ff07f24ea474a818d031e3a9c28183d48103155404081352ab102f647581410a42007c070805f0246035401a8115017a48d47608f5104ae37d205ec8eb02460354070801f0282148401a8115038e1c8c4159559017a05bc3124115838e1c8c9ef86bf0b72242c19e81df065a04543124123887203860a0872321e2155c3c6907b01e216c40bc88eb0f1a41ec2ab80f105e204cc2d880e10e66048a070c2f10f1a155c078907b0b62007c02f80e10c2e061c68986dd01be162c0f6417987f2524c1b240e180be0bc423380e11b62382c0b3c0ad05b21b8a0a0c2a7076904ce19e813304ee18143a980db0b621cfc39e87410c2e33142cb83650476097c1f8842082670cf42d8804508721cf43a083330bba132c12681cb0c0a0bea091d037026504560aa86b902f1)) (q (ReplayFast.packedGroup 6 0x17c5a3800900b60dfc200806300d600f403980770bc206f425b88230dc501ce02d840102be018c039801f00d601d403bc1bd036501d6004837f0e1e017c01e85e1037a0fbc37189c114860ecc24185150aaa15dc798407380de017c0358b4b0f720146200815f0a42243402884b880df016c3658375007a01bc954882080df018c02d83750762105c037805f05ba2c9a037c2d708063c92028c1a700a2068a035c00900d61e3426d886b146201cc037878d0aae15b2039c00904a101bea7980050b621e3426d902100de142c19d841280df002400f852f29e600142d8878d077e0cec353813d0da201b40908e3a80db00245ac406b8f1a007c02d85570dba136c8108789007a3ac449a406380c624cc036406380da01ac02f806321e21ee2036c00900d6017c0318b5510c6017c2ab878d220201b2035c0091462018c03583fb205a01bc004893315c901be0db800912662d82035c00919922d3c2ab878d2202207a031c06300d60192036c1bd14c101ae43b8063801200f4ab6866f05e643c4031805f00b61e148248eb100d626e412786cb0292512c439887b100a219c1aa83b90dc6148c11989c105c218640fd406ba09255b403582a7046501ae031805f21e218a46f3806305b600f402d850f0f0a017c878862d0bc21fc4432884f037a08a452f4063801243c400f8a310f56002462f90850c5a46043ba8a3121e200f4031828300d6298c24384bd0bc219d44329049109e19f45a2406b801200f462f91810eea018c14190850c5a28c4878956d07f601ac1b584bd0bc2161433a8adf10ca18fc427904925122aec24d88e3289901ae004843080c7002451890f12ada01ac0318233036e2a72035c0090a1e43c4ab68a63164a01c429182330bc21864171883116b5019e004887c80cb0024660405b80be007c5b8403d807a002466d405787f21e3400294f30b62015a028c543061900f602f8b64806b00f4020828080630a0412580c2804700241da401d82ae0544188401582aa01aa004c015022e00d402880090aae1d2400e802305da1a1a00ec117006a1c2a004c117006a1c2c08b803500a223ac140803104d6095400483e102a616ea004c03500a223ac08b8281006209ac12a8521035e072c00e80090e6a51d40b7956504e6027c07b802508160d0411f832e806300d408b805111d606bc140801d00b609ac397851f03ca00c40cd8d6d0bde129c032845100f5019602883e10b76090c2a785012a21016e01a805111d60a0412a826a80972234052812c806b0d4408780150422045c01a806500f63d343288f56806b045c087801d0422012c00a8051006a173c02d4035821e0844135801d002a4aec0258ac300ce3f54107803500a255d4037806d09d240941f0852d0e6a18bc2488a3a80db09ac0878015038e012c01a800900ce0074aba806f0ad614f408b81e10422014469e80a126ba0a9429680b70672140c180806c80df045c00a80510a3e158438880a11a79019e00481e104d6080c108801d009600540e380510aae42c46b9913109ea13dc08b80670e8a239c9b382e708c60f2c0cc806d8342102a032c63d0c8d016e69e86fb0cce02c202bc7230275014e12e800080970bb40874045892e02ea01dcca1194e32941658caa8067062c1fb912d2bca4e9406784fd038900b6a8f805b0be60352014d3b3021900162ab80f08003000403d815a800700543cf400180063b740148001000a3c047094005800603cc76e4001800a000c76e80011e9e37c409b80e90c0e384a014c1031b4d001600184e31db9000e03d8003000a369a001c00301f237c2002c0051c26000c0008f4f0052181c10780d48053000c6f881011e81001600180e71be1000e0008f4f098a3af40018e9d03820b5c00280291c2603d407682991b4e085401e820f05e23d1c78d8e85056e17042ce8f331eda065c207834d0fbe1f8c40c83d907b60e1c11293b707161d3c0e683c31232200c42586cd005a1dd433990f90ea100b67a980dd044500a600280011e9e18247a081050b5a369a002c0031d3a00146d380291e8203d470982151e8e09c47428f1b00da09e479d8f4101ea4ad4709402984e200047a784c51d7a00a47098e8510aa15c478d87d127060c940ea8e4b1e7611cc220402980b60ae4252928a800b00047a7810501da3d0470982b9094a4a4a001c0011e9e08246d38003040600140768e12800b1744164849b01a9000e10486f31b4d00060018da700023b74081800502c628c2002c001021d000e00180010c5a084c13640018006021c03d8003000a080c74e805504223c6c7a3816d00520a0c15782ad2652384c79987e501da032c3d9800100e500a61788264800b3af40028da7000608441018f1b09b23a740b68055053607c43f287b3005203b407c8e131be2024c7e3402980f600a43718df111d60ba2002c20f0007000c14080c31dba078c029802d000a3a74032803301c607246d38045085e040c0ba824e8067019494180bf24ea4512002c005007600cc6d3403b80060a0476e80571d0a441c7ff808e8067000c029828104f649c2016c00500060a04061805700a63a1431682bd05823a74799802d0fbe1f4c0ea8f3b118e09b2016cedd0b860a1c78d400580a6000c14080c31dba3a140198f3b007600b415e8004805b3a14029828100663cec01d80c31dba) (ReplayFast.packedGroup 6 0x174a1e80370e29017600e88eb011a40dc2828447022a191403194f31fda01842ed827e80ab023406a4047803a01bc4758047097e4b8a023c4bf00a900760e582b1055a0abc0d4805d0a7e15140348465091603fc0238f9b00de155c2ee874b013e166c34182ad0132159405e923f0046041c00e409f867214d204cc0951ad9011e15782b1008e12c402e80690a160ab407f84650a8a072c0d480230aca041c06c801d06be044c0bb4095807a00de3cb8036808f40642d9859900ba507497b85570a8a14fc2ee82ad01fe119415782b1055601bc229849d06be044c6dc804680bb0abc15682ab0562072c2ab84b309e613fc27c8453089600f402e941d203216a404887170e761bfc02d81150bc23d32048c0910a9501760e582af05620ab40d4808d11d60174259844b09fe14042ab8125012a3e5484f80f6812b00f481b805b236a17846b64091869609a2037c06f007a12f405d408d841e00aa040c235019d01ee27884f9015d01c6a95858f1c7d01562258055041e084404084f720a501be25a8094809b12ec026805f019d01a61b7806e80a73b6c0298dee80ab083c048403f82a655941d2906f007e0342022c617008a027c169404f85f60c9c03d404d89762db2024c05f035a032a01bc5e100b500a603f8028805f16d42c5402b91d6013c03480b9005600bc0468e04805f012402680b9009e00ac034824904a600dc75b85a70092260421c8557023e05b42fd87af0fa62a7c0eb8221062e16c439f92bb206e07fa015c0b90092013c01b8069130203b498980e905060acc09682b502fa1c4c05d802b04a6026475b93290b4e1f7c3e98829023e2a7c0eb894904420c5c1928319099e086c972827d2a265124072402b815a02ac73089811cfe399c73184270bf201542e1802f26521d5c3ef87e30fca1efc7ed88290f4620343d9811f0462042c1a68387071239c4015845900e203e442584370cf20c4c18b838107061044372868d088e188439f8e8881f3168c2198e891f96402c18b8129043500ae21a802b0b4638748058e8881d3037c07640b981da02e46d880e90566037a074c0ed006e03e407480de81f3013c0348dc51b96015402480ed017236c49898dd1006e37ac2d389810bee37cc2e1829b03e21f7c3e981d71bc22a7c19283191bea36ec6ef900b2a260fd421c80e58e7e049c223404980d2012406a406981da0394034803701be0844074c2830ee5039607c804e811b039405d4069840603b2027cd7f00923654046877b0d1200dc6d080ed0422080c6d28d931b36170406f82830172362407480611b52367c2fc834d03de1f7c7ed882904620e1c0278068817302ec060862e809f14442318d8b0ff236aa026c0ed262602e201bc8eb01da02ec01b804d01aa071c2c4804f01be18bc7ea8ad300c2034e1e18022809b23ac024c0ed0176037c157862e806f10e407680370e2e056c07480610f1a1dba01bc0bb009218bc2ab80ed01be056401b804901a6137c35b9499009a04bc1d387270045034e07480df098e16cc2c481272a56111c3018fdf0e7e026c2c4817d024e005c1eb867b1f9a016402d843b0222043c069810106f6047a0adc0bb009218ba0acc5b3203203b201bc5b3006e10f204cce9104a6372a01bc0490b6603b404c847120324f1c7ea877b006e371407cc0f9017500de07690190b1605646dd80ed20321c543bd84390b16037c14180b90566372c7de87df030a1f4c39f8037044105660be87150b7e10e422c821b04a60564760873f03090566129859d006e1f6c40d82370bc502e631780ba813310e404ac5572315012602485b30886175405c8095013210e419983311845040e17180ba81db23ac081408f81da023c16941578b6654aa0aac2f91dc5040e05d81570206055405d415785c6365a0aac0f91bad05462d48680829b1854049414982a605642154145835a02ea0a0c2770ea6185a09fc28127f609da05dc7c7017504ee81b805a826f178401e41338b160b3c2c7412d858a0ae413b4125800a53cc2d8878d217204948a1403b94ce017c0394009801200ea022c0090089049e004825e818b002406241238012060a090c0090525045e00482268073002401c41158012088a087c0090d7904360048302820b00240a6406180120182080c009093103f6004812081ef002441b40f58012211a079c009088903c6004886e81df002411640ed80121ec2075c009213503a6004858081c700248a540e18012320a06fc00905e103760048ce8819f002467040cd801231fa065c00917a5030e0048ca2817f00244b640bb801228c205bc009190102ce0048ade8163002467940a580122b9a050c00912f9027e0048408812f002420340938012312a047c0090809022e0048c88810f13dc2b7407b860e189203cc11b00b501de00f878300b501d600486b280df14e42a2874880d7021401e4063a9e600143c685b105ed016e00487f280a3002402d8b59001201ac02d8ce70012018c02d801f00a201bc03a8369001214bc8d38adc80eb1e0c004801f06d101be00f805b00de0144297806310b6002400f805b19c90146031805b003e155403a815300a244049df87750012154c01e9149026a1acc6728ca3108e143c94240758012016c40b407380122b72037c0090f06339202dc05b0f1201bc0398051100101ce02f8a6700de))) (q (q (ReplayFast.packedGroup 6 0xf1c3328ec880331554001828b060a0baa00ac05f0046000c06680250022155428a84c7000e08cc1fc802f0032146c00e8021002a403c166402fa55e121406a40118006017c066802f0e56003c001805f0022031c02d86bf0a5e471c0a5813d00464ea4061402f8006005c02f80390242007c02d852f005e008c02b900d00ce4624061402f80be000c066402b8eea42a4007c00f0071000e02f8003028a032a007c0770189002e0d580ca8007000c05d4007800e002a001c00f00be000c0158092805b43c4033402b80be02fc290812a805341240334025803e0c5c090402380da000c0a640138f1a10fc009400b80160002010c6df0c4d001e0038122803b524c14b401b8042050a009c007015100463958260801b001c1df400b800e10e2004c8010185000e006800300be033c05d800900160044007815f0a4206ec35590dd23b246c40d0813124e2035c06880b5038e503432483a701aa1cfc26d40118176002c00485430316374c01e80510022148435591b10262004c36b940d007e1ae41e7401380be016c032839101b9004600780ba80170024008800b02be017c090801f0dbe4084028805b27b214bc070813d0d7e03f4726400b80be000c008800b01650046004828309460482001c00900be000c01c8557002244f43c6902100ca0434886803b2262051c3e6803c8023003400180390aae03c4090800b007614841be94628007002402f872b0006016c00f811701ba09840668145021a0fcc0328809079a317444990c320a2550485082f30d1613aa001c72b0c6a124c14186e50f06004432680031ead004605d804900120a0c251800f836e00ea004c009001b012405d400980121dd408b8051003e147402d8783215200e2004c0bb001a00e400481b710d600ec26f8058801302ec0db80090176003401c800f0a3a00ec0a991ce801f00f400783d310f204ea007c051036e155c02f80a1016202942909463206e016c0a5837d0115003605d81b700760034007801f0a5e016c028800900be43c400880cd0d2a01941e282f5124100462aa9463026a10b409c400f801a1cac02f82610076564c297813501990036007803d001a016c01d81532939003e006805b00761424395801f04c2147c2a980090506017c0a980e3001e3e84319889300223e8c2ae803f0199004606080bb097a0b7c141805f0d9e3e8438688970e72250c43380b702f619cc0ec86130059003605d80090d96003401e8051097a17844ba80ea801b1b94395828300be0044001800d01e619347ab400d8a3a12fca2a91550a6e021c00640118076017c878885b00c9003e02f80dc801b2a44a5b9126801706dc05d400980be030a003c02b0016001c47580090176344400680850f2e016c01d837f036e01b2006c00b000e23ac0068280801300ac0058007006a155c3a493db0e8a1c6c38e80310a6a4e1400485d300850026003802b001600d43a285570e921c6c38e80310a6a4e1410980531a22016c3778154800f00440078605048e02742868465008e23ac015800b0aae004c39d878d0f2e165c27d84f909961d4c1468643040a001c0fc82c301f63c9400d81031a820022009c5570056003c0088605048e15ac28e852100250046475800b04ee00ac020831b008e067c18f80db0aae004400e873f00520464011802480533f7ca5c4023806600aa00ec01d11d6002c13b802b0636011c2ab874702361abc02d401d91d6002c02380db00390046475800b008e036c008801d8e361c6439d873d071e01e2008c8eb001609dc2da802b040a0c6c18f800f0aae162ca5c8fdf013606241688045011e1e34a22400f808e002c475802b0aae1c7400785b50022007418f848f2a5500760c785b5040a036c30280a30a9613ec01782d4802300ac007831b00821c7400588eb01b600a4008802b001e0c6c2da8041008e002c47580db0aae0c7c0cf898300b6046c01b803d00fa0ccc00e40118bce0044011403380fa0252007c71d008e002c47580bb04ee4ba4302803325a254ac2d985b1001e4ddc22e803d0b6e0132019c71d0aae23ac00582770c0a54ac2d8874702ae011c9748141005600dc019803d004611b47c1404791d6002c015821302a209da021c115240100761a58fdf009d003e6f58e7f04b23b5a006d037007a016c2f08053042600aa005c8eb0016003402a400b811a003c39f8505001a002c037879700b623ac97184c1003a0854015401d81be1c5400e824900c200ac041808501a5007605d80e7023e1bb46fa400f801a002c037855711d60424971400d801a002c26081cb01be0ab4157800f0055003600e90190396037c156903700b6010c00e8605055e0aac006800b00de155c2d989651e7e178401e80710a3a4fcc03d80830ace1cec048404382a2007604688eb01be0abc15681cb206e016c01582151ada04dc007c083010a0574011400d8562037a005c0df003a0034007800b00de40dc02d804700860aac025805d25ee1644af2808900450176475808d1ad9012e037801d206e002c007800d00b6011c02182b1055e3e6c06482ab0aae085441c858f048e1d2c7c695e5004651d4025955c808723ac006800f0016017402184bf0bda04cc37d405d91d6017410888390b1e035202ec8eb011a1c52023c5d9008604da00ec01d11d6015400e804711d600f4199808d206e) (ReplayFast.packedGroup 3 0x21fc00f805b0a42054c8558039002a397c00440158d960dd476687fd00ea436c2974013870e0412008d59100cd003e9c58066801b4ecc033400ba05a019a002c387012d000e172836d1d950006036805f004600040018120800300040088003002e1e3400980050c820032000c05f0006033401c8023004a016c34a80ef0022155428a8007002e003c09080270016000439893e9291e2bb4445888707760d740bf87c90ffe047407a8195066a029c0e782e9027d002e001805f019a048400780390046009400880070c26005403382e9003200749d481f500e607f4005401d80be000c066802500b61a5406180f505ea)) (q (ReplayFast.packedGroup 2 0x225c44d883b104a54e403a800d104e51d4068806b029e0202001c7e9002a03ac0da810d076e1e04078852105ca000c0a6863323ea225c41d87f50792209cac9816f000a01ac03f814f1d460524040805b0182034400982a903d2006a001c7e9036a04340788521000e0ba4095836300ea000c00440158fd2) (ReplayFast.packedGroup 1 0x80bb10fe000c07887e90a420b94008802d001600a4007802b029a03ac1d780091f42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27356 : (runProg 6 (evenMask 217) (s27356,get4 s27356 0) p27356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h38 h56 h72 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27356 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R Z4825 u72 72),Z988,Z988⟩,⟨Z1617,Z5443,Z1617,Z1617⟩,⟨(R u113 Z2712 113),Z7033,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z182,Z3873,Z182,Z182⟩,⟨(R Z1147 u94 94),Z4934,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1887,Z5610,Z1887,Z1887⟩,⟨(R u113 Z2924 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4156 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1281,(R Z5061 u78 78),Z1281,Z1281⟩,⟨(R u107 Z2239 107),(R (R Z5826 u38 38) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3100 u92 92),(R Z7693 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u45 Z622 45),Z4616,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1434 u20 20),Z5209,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2509 113),Z6724,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z4848 u72 72),Z1042,Z1042⟩,⟨(R (R Z1675 u80 80) u94 94),Z5507,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7198,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3990 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1166,Z4972,Z1166,Z1166⟩,⟨Z2028,Z5663,Z2028,Z2028⟩,⟨Z2975,(R (R Z7538 u30 30) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z472,Z4244,Z472,Z472⟩,⟨Z1316,(R Z5103 u78 78),Z1316,Z1316⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z6066 u30 30) u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R u109 Z3145 109),(R (R (R Z7740 u30 30) u92 92) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4738 u72 72),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1510,Z5235,Z1510,Z1510⟩,⟨(R u49 Z2529 49),(R (R Z6849 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,(R (R (R Z4876 u38 38) u72 72) u102 102),Z1089,Z1089⟩,⟨Z1781,Z5535,Z1781,Z1781⟩,⟨Z2831,(R Z7256 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z300,(R (R (R Z4020 u38 38) u72 72) u102 102),Z300,Z300⟩,⟨Z1188,Z4995,Z1188,Z1188⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R Z5709 u38 38) u102 102),(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨Z2996,(R (R Z7603 u30 30) u94 94),Z2996,Z2996⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4392 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5126 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2323 109),Z6354,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3201,(R (R Z7783 u30 30) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4761 u72 72) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1581,Z5258,Z1581,Z1581⟩,⟨(R u49 Z2579 49),Z6933,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u30 30),(R Z4910 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1853,(R (R Z5565 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u56 Z2851 56),Z7398,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4092 u38 38) u102 102),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u56 Z1216 56),Z5015,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2205,(R (R Z5761 u38 38) u102 102),Z2205,Z2205⟩,⟨(R u107 Z3045 107),(R (R Z7658 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4516,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1407 u92 92),(R Z5155 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 Z2472 112),(R (R Z6582 u30 30) u94 94),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3242,Z7834,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z924 84),(R Z4800 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1601,(R (R Z5286 u38 38) u102 102),Z1601,Z1601⟩,⟨(R u56 Z2645 56),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1021 84),(R Z4829 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1622,(R (R Z5456 u38 38) u102 102),Z1622,Z1622⟩,⟨(R u113 Z2719 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1151,Z4953,Z1151,Z1151⟩,⟨(R Z1913 u38 38),Z5616,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2942,(R (R Z7459 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z373 16),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1292,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1292,Z1292⟩,⟨(R u43 Z2244 43),(R (R Z5837 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3104 u92 92),(R (R Z7703 u30 30) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4628 u38 38) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z5216,Z1477,Z1477⟩,⟨(R u113 Z2513 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,(R Z4852 u72 72),Z1057,Z1057⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5515,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2785 u102 102),(R Z7217 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z249,(R Z3998 u72 72),Z249,Z249⟩,⟨Z1173,Z4978,Z1173,Z1173⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨Z2982,(R Z7578 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z485,Z4328,Z485,Z485⟩,⟨Z1323,(R Z5108 u78 78),Z1323,Z1323⟩,⟨(R u45 Z2300 45),(R (R Z6134 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3153,(R Z7761 u92 92),Z3153,Z3153⟩⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4743 u38 38) u72 72) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1516 u94 94),Z5241,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2549 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1094,(R (R (R Z4882 u38 38) u72 72) u102 102),Z1094,Z1094⟩,⟨(R u43 Z1792 43),Z5542,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2835 u120 120),(R (R Z7260 u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z320,(R Z4044 u72 72),Z320,Z320⟩,⟨Z1193,Z5001,Z1193,Z1193⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5715,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),(R (R Z7634 u30 30) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4428,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1362,(R Z5135 u78 78),Z1362,Z1362⟩,⟨(R u109 Z2327 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3208 u94 94),(R (R Z7788 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4769 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,Z5262,Z1585,Z1585⟩,⟨(R u113 Z2604 113),Z6942,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1125,(R Z4918 u78 78),Z1125,Z1125⟩,⟨Z1863,Z5585,Z1863,Z1863⟩,⟨(R u56 Z2855 56),Z7419,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z356,Z4116,Z356,Z356⟩,⟨(R u84 Z1228 84),Z5023,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u43 Z2214 43),(R (R Z5767 u38 38) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3063,Z7673,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z577 16),Z4550,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1411 u92 92),(R Z5163 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z6598 u30 30) u94 94),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨Z3255,Z7846,Z3255,Z3255⟩⟩,⟨⟨Z936,(R Z4806 u72 72),Z936,Z936⟩,⟨Z1605,Z5295,Z1605,Z1605⟩,⟨(R u84 Z2664 84),(R (R Z7001 u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1028 84),(R Z4837 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1632,(R (R Z5465 u38 38) u102 102),Z1632,Z1632⟩,⟨Z2731,(R (R Z7139 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,Z4960,Z1155,Z1155⟩,⟨(R Z1939 u102 102),(R (R Z5631 u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2953,(R (R Z7492 u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,(R Z5089 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2251 43),Z5986,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),Z7729,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4688,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1489 u30 30),Z5223,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2517 113),Z6786,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1068,(R (R (R Z4860 u38 38) u72 72) u102 102),Z1068,Z1068⟩,⟨Z1731,Z5521,Z1731,Z1731⟩,⟨(R u56 Z2795 56),Z7236,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4006 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1178,(R (R Z4983 u38 38) u102 102),Z1178,Z1178⟩,⟨(R Z2047 u111 111),(R (R Z5681 u38 38) u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2987,(R Z7595 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z499,Z4358,Z499,Z499⟩,⟨(R Z1330 u30 30),(R Z5115 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2309 45),Z6190,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3180 u30 30),(R (R Z7771 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4751 u72 72) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1573,Z5247,Z1573,Z1573⟩,⟨(R u113 Z2553 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3353⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z1099,(R Z4901 u72 72),Z1099,Z1099⟩,⟨(R u107 Z1827 107),Z5549,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2841 56),Z7270,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z341,Z4066,Z341,Z341⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨Z2175,(R (R Z5729 u38 38) u102 102),Z2175,Z2175⟩,⟨(R u107 Z3028 107),(R Z7649 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4472,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1381,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1381,Z1381⟩,⟨(R u45 Z2336 45),Z6478,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3232,(R (R Z7792 u30 30) u94 94),Z3232,Z3232⟩⟩,⟨⟨(R Z904 u20 20),(R Z4773 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1589,Z5268,Z1589,Z1589⟩,⟨(R u113 Z2614 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1133,Z4923,Z1133,Z1133⟩,⟨Z1875,(R (R Z5590 u38 38) u102 102),Z1875,Z1875⟩,⟨(R u56 Z2859 56),(R (R Z7435 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,(R Z4130 u78 78),Z360,Z360⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5035 u38 38) u102 102),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u107 Z2226 107),Z5777,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3073,Z7679,Z3073,Z3073⟩⟩,⟨⟨Z606,Z4562,Z606,Z606⟩,⟨Z1417,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1417,Z1417⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3262 u111 111),Z7851,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4813 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1609,Z5311,Z1609,Z1609⟩,⟨(R Z2675 u120 120),(R (R Z7005 u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R Z4841 u38 38) u72 72) u102 102),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1660,(R (R Z5485 u38 38) u102 102),Z1660,Z1660⟩,⟨(R u56 Z2749 56),Z7170,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z4967,Z1160,Z1160⟩,⟨Z2020,Z5653,Z2020,Z2020⟩,⟨Z2962,(R (R Z7533 u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z449 65),Z4215,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,(R Z5099 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2271 107),Z6046,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3137 109),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z750,(R (R Z4733 u72 72) u78 78),Z750,Z750⟩,⟨Z1503,(R (R Z5227 u38 38) u102 102),Z1503,Z1503⟩,⟨Z2522,(R (R Z6830 u30 30) u94 94),Z2522,Z2522⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z4867 u72 72),Z1077,Z1077⟩,⟨Z1771,Z5530,Z1771,Z1771⟩,⟨Z2807,Z7246,Z2807,Z2807⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4014 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1184,Z4991,Z1184,Z1184⟩,⟨Z2056,Z5705,Z2056,Z2056⟩,⟨Z2992,(R (R Z7599 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u78 78),Z4370,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R (R Z6314 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3184 u30 30),(R (R Z7775 u30 30) u94 94),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4756 u72 72) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1577,Z5251,Z1577,Z1577⟩,⟨(R u113 Z2557 113),Z6902,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R Z4906 u78 78),Z1107,Z1107⟩,⟨Z1837,(R (R Z5559 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u56 Z2845 56),Z7288,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z345,Z4080,Z345,Z345⟩,⟨(R u56 Z1205 56),Z5011,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2201,Z5752,Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R (R Z7654 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4492,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1385,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2361 109),(R Z6554 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R (R Z7796 u30 30) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z920 84),(R Z4777 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1593,Z5274,Z1593,Z1593⟩,⟨Z2628,Z6977,Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3861,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1143 u94 94),Z4927,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,Z5599,Z1882,Z1882⟩,⟨Z2893,(R Z7449 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z364 16),(R Z4144 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1258,Z5055,Z1258,Z1258⟩,⟨(R u107 Z2232 107),Z5788,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3078,Z7683,Z3078,Z3078⟩⟩,⟨⟨(R Z615 u92 92),Z4582,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1425,(R Z5180 u78 78),Z1425,Z1425⟩,⟨(R u49 Z2505 49),Z6710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u84 Z969 84),(R Z4817 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1613,(R (R Z5435 u38 38) u102 102),Z1613,Z1613⟩,⟨(R u49 Z2694 49),Z7012,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1016 84),(R Z4826 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1618,(R (R Z5446 u38 38) u102 102),Z1618,Z1618⟩,⟨(R u113 Z2713 113),(R (R Z7044 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3874,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1148,Z4935,Z1148,Z1148⟩,⟨Z1888,Z5611,Z1888,Z1888⟩,⟨(R u113 Z2928 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4157 u38 38) u78 78) u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1283,(R Z5062 u78 78),Z1283,Z1283⟩,⟨(R u107 Z2240 107),(R (R Z5827 u38 38) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3101 u92 92),(R (R Z7697 u30 30) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u45 Z628 45),Z4620,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1437 u20 20),Z5211,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u113 Z2510 113),Z6727,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z4849 u72 72),Z1044,Z1044⟩,⟨(R (R Z1676 u80 80) u92 92),Z5509,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2782 u120 120),Z7201,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3992 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z2029,(R (R Z5664 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2976,Z7565,Z2976,Z2976⟩⟩,⟨⟨Z475,Z4248,Z475,Z475⟩,⟨Z1317,(R Z5104 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2276 107),Z6082,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3147 109),(R Z7744 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4739 u72 72),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1513 u94 94),Z5236,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2530 49),(R (R Z6850 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1090,(R (R (R Z4877 u38 38) u72 72) u102 102),Z1090,Z1090⟩,⟨(R Z1782 u102 102),Z5539,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2832,(R (R Z7257 u30 30) u94 94),Z2832,Z2832⟩⟩,⟨⟨Z308,(R Z4041 u72 72),Z308,Z308⟩,⟨Z1189,Z4996,Z1189,Z1189⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5710,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,(R (R Z7604 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R Z511 u78 78),Z4416,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5127 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2324 109),(R Z6362 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R (R Z7784 u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4765 u72 72) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,Z5259,Z1582,Z1582⟩,⟨(R u49 Z2588 49),Z6934,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u30 30),(R Z4911 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1858,Z5569,Z1858,Z1858⟩,⟨(R u56 Z2852 56),(R (R Z7402 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z351 u72 72),Z4098,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u56 Z1217 56),Z5018,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2210 43),(R (R Z5762 u38 38) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3047,(R (R Z7659 u30 30) u94 94),Z3047,Z3047⟩⟩,⟨⟨Z559,(R (R Z4524 u38 38) u102 102),Z559,Z559⟩,⟨(R Z1408 u92 92),(R Z5156 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u112 Z2475 112),(R (R Z6586 u30 30) u94 94),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3246,Z7837,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z925 84),(R Z4801 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1602,(R (R Z5289 u38 38) u102 102),Z1602,Z1602⟩,⟨(R Z2652 u20 20),(R Z6996 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z4830 u38 38) u72 72) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1624,Z5457,Z1624,Z1624⟩,⟨(R u113 Z2720 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1152,Z4954,Z1152,Z1152⟩,⟨(R u109 Z1930 109),Z5623,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2946,(R (R Z7460 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z406,(R Z4166 u78 78),Z406,Z406⟩,⟨Z1293,(R Z5067 u78 78),Z1293,Z1293⟩,⟨(R u43 Z2245 43),Z5872,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R (R Z7704 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4640 u38 38) u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1481,Z5219,Z1481,Z1481⟩,⟨(R u113 Z2514 113),(R (R Z6755 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,(R Z4856 u72 72),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5518,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z7218 u30 30) u94 94),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z250,(R Z4000 u72 72),Z250,Z250⟩,⟨Z1175,Z4979,Z1175,Z1175⟩,⟨(R Z2043 u111 111),Z5671,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2983,(R (R Z7579 u30 30) u94 94),Z2983,Z2983⟩⟩,⟨⟨Z488,(R (R Z4337 u38 38) u102 102),Z488,Z488⟩,⟨Z1327,(R Z5112 u78 78),Z1327,Z1327⟩,⟨(R u45 Z2301 45),Z6154,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z7762 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z778 16),(R Z4748 u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1517 u94 94),Z5244,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2550 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z4886 u72 72),Z1095,Z1095⟩,⟨(R u107 Z1815 107),(R (R Z5543 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2836 u120 120),(R (R Z7261 u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z321,(R Z4046 u72 72),Z321,Z321⟩,⟨Z1194,Z5002,Z1194,Z1194⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5716,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7643 u30 30) u92 92) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z528 43),Z4430,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1363,(R Z5136 u78 78),Z1363,Z1363⟩,⟨(R (R u109 Z2328 109) u111 111),Z6450,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3209 u94 94),(R (R Z7789 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4770 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,Z5265,Z1586,Z1586⟩,⟨(R u113 Z2605 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R Z4919 u78 78),Z1127,Z1127⟩,⟨Z1869,Z5586,Z1869,Z1869⟩,⟨(R u56 Z2856 56),(R (R Z7425 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z357,Z4118,Z357,Z357⟩,⟨Z1229,Z5028,Z1229,Z1229⟩,⟨(R u43 Z2222 43),Z5771,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3065,Z7674,Z3065,Z3065⟩⟩,⟨⟨Z579,Z4552,Z579,Z579⟩,⟨Z1412,(R Z5164 u78 78),Z1412,Z1412⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z6610,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,⟨(R Z3258 u111 111),Z7847,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z954,(R Z4810 u72 72),Z954,Z954⟩,⟨Z1606,Z5300,Z1606,Z1606⟩,⟨(R u84 Z2669 84),(R (R Z7002 u30 30) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),(R Z4838 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u16 Z1633 16),(R (R Z5473 u38 38) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2734,(R (R Z7141 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1157,Z4963,Z1157,Z1157⟩,⟨Z1996,Z5650,Z1996,Z1996⟩,⟨Z2958,(R (R Z7503 u30 30) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),(R Z4188 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1305,(R Z5090 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2252 43),(R Z5990 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3124 45),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u16 Z682 16),Z4692,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1490 u30 30),Z5224,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z4861 u72 72),Z1070,Z1070⟩,⟨Z1745,Z5522,Z1745,Z1745⟩,⟨(R u56 Z2796 56),(R Z7238 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4008 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1180,Z4988,Z1180,Z1180⟩,⟨(R Z2048 u111 111),(R (R Z5684 u38 38) u102 102),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2988,(R Z7596 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z500,Z4360,Z500,Z500⟩,⟨(R Z1332 u30 30),(R Z5116 u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6198 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3181 u30 30),(R (R Z7772 u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4753 u72 72) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1574,Z5248,Z1574,Z1574⟩,⟨(R u113 Z2554 113),Z6896,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z4902 u72 72),Z1101,Z1101⟩,⟨(R u107 Z1828 107),Z5550,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2842 56),Z7281,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z342,Z4070,Z342,Z342⟩,⟨Z1199,Z5006,Z1199,Z1199⟩,⟨Z2176,(R (R Z5730 u38 38) u102 102),Z2176,Z2176⟩,⟨(R u107 Z3031 107),(R Z7650 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4474,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1382,(R Z5145 u78 78),Z1382,Z1382⟩,⟨(R u45 Z2339 45),(R (R Z6498 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,(R (R Z7793 u30 30) u94 94),Z3234,Z3234⟩⟩,⟨⟨(R Z905 u20 20),(R Z4774 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1590,(R (R Z5269 u38 38) u102 102),Z1590,Z1590⟩,⟨(R u113 Z2616 113),Z6967,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1134,Z4924,Z1134,Z1134⟩,⟨Z1876,Z5595,Z1876,Z1876⟩,⟨(R u56 Z2864 56),Z7440,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4132 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1254,Z5044,Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z5778,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3074,Z7680,Z3074,Z3074⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4568,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1419,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1419,Z1419⟩,⟨(R u49 Z2491 49),Z6678,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3263 u111 111),Z7852,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4814 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1610,Z5312,Z1610,Z1610⟩,⟨Z2681,(R (R Z7006 u30 30) u94 94),Z2681,Z2681⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z4842 u72 72),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z5486 u38 38) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2759 u38 38),Z7172,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1161,Z4968,Z1161,Z1161⟩,⟨Z2021,(R (R Z5655 u38 38) u102 102),Z2021,Z2021⟩,⟨Z2963,(R (R Z7534 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨Z1310,(R Z5100 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2272 107),Z6054,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3139 109),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z761,(R Z4734 u72 72),Z761,Z761⟩,⟨Z1506,Z5232,Z1506,Z1506⟩,⟨(R u49 Z2525 49),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R (R Z4868 u38 38) u72 72) u102 102),Z1082,Z1082⟩,⟨Z1772,Z5531,Z1772,Z1772⟩,⟨Z2827,(R (R (R Z7248 u30 30) u92 92) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4016 u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1185,Z4992,Z1185,Z1185⟩,⟨(R u56 Z2059 56),Z5706,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2993,(R (R Z7600 u30 30) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R Z507 u78 78),Z4374,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,(R Z5121 u78 78),Z1343,Z1343⟩,⟨(R u109 Z2316 109),Z6330,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3186,(R (R Z7778 u30 30) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4757 u72 72) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1578,Z5255,Z1578,Z1578⟩,⟨(R u113 Z2558 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z4907 u78 78),Z1108,Z1108⟩,⟨Z1840,(R (R Z5560 u38 38) u102 102),Z1840,Z1840⟩,⟨(R u56 Z2846 56),Z7289,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z346,Z4082,Z346,Z346⟩,⟨Z1209,Z5012,Z1209,Z1209⟩,⟨Z2202,(R (R Z5753 u38 38) u102 102),Z2202,Z2202⟩,⟨(R u107 Z3041 107),(R (R Z7655 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,(R Z5150 u78 78),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6558 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3238,Z7816,Z3238,Z3238⟩⟩,⟨⟨(R u84 Z921 84),(R Z4781 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1597,Z5275,Z1597,Z1597⟩,⟨(R u56 Z2633 56),Z6978,(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3496⟩⟩,⟨⟨⟨Z176,Z3862,Z176,Z176⟩,⟨Z1144,Z4928,Z1144,Z1144⟩,⟨Z1884,Z5606,Z1884,Z1884⟩,⟨(R u49 Z2902 49),(R Z7451 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z365,(R Z4148 u78 78),Z365,Z365⟩,⟨Z1267,Z5056,Z1267,Z1267⟩,⟨(R u107 Z2233 107),(R (R Z5789 u38 38) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3080,Z7685,Z3080,Z3080⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4584,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1426,(R Z5190 u78 78),Z1426,Z1426⟩,⟨(R u113 Z2506 113),Z6713,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3268⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4818 u38 38) u72 72) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1614,Z5437,Z1614,Z1614⟩,⟨(R u49 Z2699 49),Z7027,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),(R Z4827 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1619,Z5451,Z1619,Z1619⟩,⟨(R u113 Z2714 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3875,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1149,Z4936,Z1149,Z1149⟩,⟨Z1889,Z5614,Z1889,Z1889⟩,⟨(R u113 Z2934 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1286,(R Z5063 u78 78),Z1286,Z1286⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z5835 u38 38) u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3102 u92 92),(R (R Z7701 u30 30) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4624 u38 38) u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1439 u20 20),Z5213,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u113 Z2511 113),Z6729,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R Z4850 u72 72),Z1051,Z1051⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5510,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7206 u30 30) u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z244,(R Z3994 u72 72),Z244,Z244⟩,⟨Z1168,Z4976,Z1168,Z1168⟩,⟨Z2032,Z5665,Z2032,Z2032⟩,⟨Z2978,(R (R Z7569 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z478,Z4249,Z478,Z478⟩,⟨Z1321,(R Z5105 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2277 107),Z6086,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3150 109),(R Z7753 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4740 u72 72),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1514 u94 94),Z5237,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2531 49),(R (R Z6851 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R (R Z4880 u38 38) u72 72) u102 102),Z1091,Z1091⟩,⟨Z1784,Z5540,Z1784,Z1784⟩,⟨Z2833,(R (R Z7258 u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z309,(R Z4042 u72 72),Z309,Z309⟩,⟨Z1190,Z4999,Z1190,Z1190⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5711,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2998,Z7631,Z2998,Z2998⟩⟩,⟨⟨Z512,Z4418,Z512,Z512⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5128 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z6366 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3206 u94 94),(R (R Z7785 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4766 u72 72) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,(R (R Z5260 u38 38) u102 102),Z1583,Z1583⟩,⟨(R u113 Z2602 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,(R Z4912 u78 78),Z1122,Z1122⟩,⟨Z1860,Z5570,Z1860,Z1860⟩,⟨(R u56 Z2853 56),Z7411,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z354,Z4100,Z354,Z354⟩,⟨(R u56 Z1221 56),Z5019,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2211 43),(R (R Z5765 u38 38) u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3052,Z7663,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R Z1409 u92 92),(R (R (R Z5157 u38 38) u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u112 Z2478 112),(R (R Z6590 u30 30) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3250,Z7843,Z3250,Z3250⟩⟩,⟨⟨Z926,(R Z4802 u72 72),Z926,Z926⟩,⟨Z1603,(R (R Z5290 u38 38) u102 102),Z1603,Z1603⟩,⟨Z2662,(R Z6997 u92 92),Z2662,Z2662⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1025 84),(R Z4835 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1625,Z5461,Z1625,Z1625⟩,⟨(R u113 Z2725 113),(R (R Z7119 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,Z4955,Z1153,Z1153⟩,⟨(R u109 Z1931 109),(R (R Z5629 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2949,Z7481,Z2949,Z2949⟩⟩,⟨⟨(R u1 Z414 1),(R Z4168 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z5070 u78 78),Z1301,Z1301⟩,⟨(R u43 Z2246 43),Z5962,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),Z7721,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4644 u38 38) u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1487 u30 30),Z5221,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2515 113),Z6760,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R Z4857 u72 72),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5519,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2787,Z7225,Z2787,Z2787⟩⟩,⟨⟨Z261,(R Z4002 u72 72),Z261,Z261⟩,⟨Z1176,Z4980,Z1176,Z1176⟩,⟨(R Z2044 u111 111),(R (R Z5672 u38 38) u102 102),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2984,Z7586,Z2984,Z2984⟩⟩,⟨⟨Z489,(R (R Z4338 u38 38) u102 102),Z489,Z489⟩,⟨(R Z1328 u30 30),(R Z5113 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2306 45),Z6174,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3169,(R Z7765 u92 92),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z779 16),(R Z4749 u72 72),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1518,Z5245,Z1518,Z1518⟩,⟨(R u113 Z2551 113),(R (R Z6855 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R Z4887 u72 72),Z1096,Z1096⟩,⟨(R u107 Z1818 107),Z5544,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2837 u120 120),(R (R Z7263 u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z323,(R Z4048 u72 72),Z323,Z323⟩,⟨Z1195,Z5003,Z1195,Z1195⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5722,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3011 43),(R Z7647 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4462,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1365,(R Z5137 u78 78),Z1365,Z1365⟩,⟨Z2329,(R Z6454 u92 92),Z2329,Z2329⟩,⟨(R Z3210 u94 94),(R (R Z7790 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,Z5266,Z1587,Z1587⟩,⟨(R u113 Z2612 113),Z6955,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,⟨Z1128,(R Z4920 u78 78),Z1128,Z1128⟩,⟨Z1870,Z5587,Z1870,Z1870⟩,⟨(R u56 Z2857 56),Z7429,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 Z358 16),Z4120,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1232 84),(R (R Z5030 u38 38) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u43 Z2224 43),Z5773,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3067,Z7675,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4558 u38 38) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1414,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1414,Z1414⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z6618,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨(R Z3260 u111 111),Z7848,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4811 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1607,Z5301,Z1607,Z1607⟩,⟨(R u84 Z2670 84),(R (R Z7003 u30 30) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1034 84),(R Z4839 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1642 16),(R (R Z5481 u38 38) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2736 56),(R (R Z7142 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1158,Z4965,Z1158,Z1158⟩,⟨Z2006,Z5651,Z2006,Z2006⟩,⟨Z2959,(R (R Z7513 u30 30) u94 94),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z443 65),Z4202,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1306,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1306,Z1306⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z5994 u30 30) u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u45 Z3125 45),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z696 u30 30),Z4730,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1491 u30 30),Z5225,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2519 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1071,(R Z4865 u72 72),Z1071,Z1071⟩,⟨(R Z1754 u38 38),(R (R Z5524 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2797 56),(R (R Z7239 u30 30) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4010 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1182,Z4989,Z1182,Z1182⟩,⟨Z2049,(R (R Z5685 u38 38) u102 102),Z2049,Z2049⟩,⟨Z2989,(R (R Z7597 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z501,Z4366,Z501,Z501⟩,⟨(R Z1333 u30 30),(R Z5117 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2312 45),Z6230,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u30 30),(R (R Z7773 u30 30) u94 94),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4754 u72 72) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,Z5249,Z1575,Z1575⟩,⟨(R u113 Z2555 113),Z6897,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R Z4903 u72 72),Z1102,Z1102⟩,⟨(R u107 Z1830 107),(R (R Z5551 u38 38) u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2843 56),Z7285,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z343,Z4074,Z343,Z343⟩,⟨Z1200,Z5009,Z1200,Z1200⟩,⟨Z2177,(R (R Z5731 u38 38) u102 102),Z2177,Z2177⟩,⟨(R u107 Z3033 107),(R (R Z7652 u30 30) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4476,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1383,(R Z5146 u78 78),Z1383,Z1383⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6522,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3235,(R (R Z7794 u30 30) u94 94),Z3235,Z3235⟩⟩,⟨⟨(R Z906 u20 20),(R Z4775 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1591,Z5270,Z1591,Z1591⟩,⟨(R u113 Z2617 113),Z6970,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,Z4925,Z1140,Z1140⟩,⟨Z1879,Z5596,Z1879,Z1879⟩,⟨(R u56 Z2865 56),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4138 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1255,Z5045,Z1255,Z1255⟩,⟨(R u107 Z2229 107),Z5786,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3075,Z7681,Z3075,Z3075⟩⟩,⟨⟨(R Z613 u80 80),Z4578,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1420,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1420,Z1420⟩,⟨(R u49 Z2495 49),Z6690,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3264⟩,⟨⟨(R u84 Z967 84),(R Z4815 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1611,(R (R Z5423 u38 38) u102 102),Z1611,Z1611⟩,⟨(R u49 Z2687 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4846 u72 72),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R Z5487 u38 38) u102 102),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2769,(R (R Z7193 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R Z3976 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,Z4969,Z1164,Z1164⟩,⟨Z2023,Z5661,Z2023,Z2023⟩,⟨Z2965,(R (R Z7535 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z459,(R (R Z4224 u38 38) u102 102),Z459,Z459⟩,⟨Z1311,(R Z5101 u78 78),Z1311,Z1311⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6058,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R u109 Z3141 109),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z764,(R Z4736 u72 72),Z764,Z764⟩,⟨Z1507,Z5233,Z1507,Z1507⟩,⟨(R u49 Z2526 49),(R Z6844 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,(R Z4874 u72 72),Z1083,Z1083⟩,⟨(R Z1778 u102 102),Z5532,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2828,(R Z7253 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4018 u38 38) u72 72) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1186,Z4993,Z1186,Z1186⟩,⟨(R u56 Z2068 56),Z5707,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2994,(R (R Z7601 u30 30) u94 94),Z2994,Z2994⟩⟩,⟨⟨(R Z508 u78 78),Z4378,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R Z5124 u78 78),Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z6334,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3189,(R (R Z7781 u30 30) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4758 u72 72) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1579,Z5256,Z1579,Z1579⟩,⟨Z2575,Z6910,Z2575,Z2575⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R Z4908 u78 78),Z1111,Z1111⟩,⟨Z1849,(R (R Z5563 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u56 Z2847 56),Z7291,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4084,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u56 Z1210 56),(R (R Z5013 u38 38) u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2203,Z5754,Z2203,Z2203⟩,⟨(R u107 Z3042 107),(R (R Z7656 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4512,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1398,(R Z5151 u78 78),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6570 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3239,Z7817,Z3239,Z3239⟩⟩,⟨⟨(R u84 Z922 84),(R Z4782 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1599,Z5276,Z1599,Z1599⟩,⟨(R u56 Z2634 56),Z6979,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3866,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1145 u94 94),(R (R Z4929 u38 38) u102 102),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1885,Z5608,Z1885,Z1885⟩,⟨Z2916,(R (R Z7453 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z366,(R Z4150 u78 78),Z366,Z366⟩,⟨Z1275,(R Z5058 u78 78),Z1275,Z1275⟩,⟨(R u107 Z2234 107),(R (R Z5794 u38 38) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3089,Z7686,Z3089,Z3089⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4586,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1429,(R Z5191 u78 78),Z1429,Z1429⟩,⟨(R u113 Z2507 113),Z6719,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u84 Z971 84),(R Z4823 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1615,Z5440,Z1615,Z1615⟩,⟨(R u49 Z2700 49),Z7029,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),(R Z4828 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1620,Z5453,Z1620,Z1620⟩,⟨(R u113 Z2718 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3876,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1150,Z4952,Z1150,Z1150⟩,⟨Z1890,Z5615,Z1890,Z1890⟩,⟨(R u113 Z2937 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z372,(R (R (R Z4159 u38 38) u78 78) u102 102),Z372,Z372⟩,⟨Z1287,(R Z5064 u78 78),Z1287,Z1287⟩,⟨Z2242,(R (R Z5836 u38 38) u102 102),Z2242,Z2242⟩,⟨(R Z3103 u92 92),(R (R Z7702 u30 30) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4626 u38 38) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R (R Z5214 u38 38) u102 102),Z1466,Z1466⟩,⟨(R u113 Z2512 113),Z6736,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1056,(R (R (R Z4851 u38 38) u72 72) u102 102),Z1056,Z1056⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5511,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2784 u102 102) u120 120),Z7216,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z247,(R Z3996 u72 72),Z247,Z247⟩,⟨Z1172,Z4977,Z1172,Z1172⟩,⟨Z2038,Z5669,Z2038,Z2038⟩,⟨Z2979,Z7574,Z2979,Z2979⟩⟩,⟨⟨Z480,Z4251,Z480,Z480⟩,⟨Z1322,(R (R (R Z5107 u38 38) u78 78) u102 102),Z1322,Z1322⟩,⟨(R u107 Z2278 107),Z6094,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3151 109),(R Z7757 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4741 u72 72),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1515 u94 94),(R (R Z5239 u38 38) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z6852 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1093,(R (R (R Z4881 u38 38) u72 72) u102 102),Z1093,Z1093⟩,⟨(R u43 Z1789 43),Z5541,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2834 u120 120),(R (R Z7259 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z310,(R Z4043 u72 72),Z310,Z310⟩,⟨Z1191,Z5000,Z1191,Z1191⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5714,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7633 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),Z4426,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1360,Z1360⟩,⟨(R u109 Z2326 109),Z6390,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3207 u94 94),(R (R Z7787 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4767 u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,Z5261,Z1584,Z1584⟩,⟨(R u113 Z2603 113),Z6939,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1124,(R (R (R Z4913 u38 38) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1862,Z5584,Z1862,Z1862⟩,⟨(R u56 Z2854 56),(R (R Z7414 u30 30) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z355 16),Z4112,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1222 u20 20),Z5020,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u43 Z2213 43),(R (R Z5766 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3061,Z7664,Z3061,Z3061⟩⟩,⟨⟨(R u16 Z576 16),Z4548,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1410 u92 92),(R Z5162 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R Z6594 u30 30) u94 94),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,⟨Z3252,Z7844,Z3252,Z3252⟩⟩,⟨⟨Z934,(R (R (R Z4805 u38 38) u72 72) u102 102),Z934,Z934⟩,⟨Z1604,(R (R Z5291 u38 38) u102 102),Z1604,Z1604⟩,⟨(R u84 Z2663 84),(R Z6999 u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1027 84),(R Z4836 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1631 16),Z5463,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2726 113),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,(R (R Z4958 u38 38) u102 102),Z1154,Z1154⟩,⟨(R u109 Z1936 109),(R (R Z5630 u38 38) u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2950,Z7485,Z2950,Z2950⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1302,(R Z5071 u78 78),Z1302,Z1302⟩,⟨(R u43 Z2250 43),Z5974,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3115 45),Z7725,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4648 u38 38) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1488 u30 30),Z5222,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2516 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1067,(R Z4858 u72 72),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5520,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2792 56),(R (R Z7229 u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z268,(R Z4004 u72 72),Z268,Z268⟩,⟨Z1177,Z4981,Z1177,Z1177⟩,⟨(R Z2046 u111 111),Z5678,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2985,(R (R (R Z7588 u30 30) u92 92) u94 94),Z2985,Z2985⟩⟩,⟨⟨Z495,(R (R Z4340 u38 38) u102 102),Z495,Z495⟩,⟨(R Z1329 u30 30),(R Z5114 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2307 45),Z6178,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3179,(R Z7768 u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z780 16),(R Z4750 u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1572,Z5246,Z1572,Z1572⟩,⟨(R u113 Z2552 113),Z6889,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R Z4891 u72 72),Z1098,Z1098⟩,⟨(R u107 Z1819 107),Z5548,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2838 u120 120),(R (R Z7264 u30 30) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z340,(R Z4052 u78 78),Z340,Z340⟩,⟨Z1196,(R (R Z5004 u38 38) u102 102),Z1196,Z1196⟩,⟨Z2155,(R (R Z5726 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R Z7648 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z532 43),Z4466,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1371,(R Z5138 u78 78),Z1371,Z1371⟩,⟨(R u45 Z2335 45),(R (R Z6458 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,(R (R Z7791 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z4772 u72 72),Z883,Z883⟩,⟨Z1588,Z5267,Z1588,Z1588⟩,⟨(R u113 Z2613 113),Z6959,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1131,Z4922,Z1131,Z1131⟩,⟨Z1873,Z5588,Z1873,Z1873⟩,⟨(R u56 Z2858 56),Z7430,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z359,(R Z4124 u78 78),Z359,Z359⟩,⟨(R u84 Z1238 84),(R (R Z5034 u38 38) u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2225 43),Z5776,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3070,Z7678,Z3070,Z3070⟩⟩,⟨⟨Z593,(R (R Z4560 u38 38) u102 102),Z593,Z593⟩,⟨Z1416,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1416,Z1416⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6650,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R Z3261 u111 111),Z7849,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4812 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1608,Z5310,Z1608,Z1608⟩,⟨(R u84 Z2674 84),(R (R Z7004 u30 30) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z4840 u72 72),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1647 u30 30),(R (R Z5482 u38 38) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2745 56),(R (R Z7143 u30 30) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1159,Z4966,Z1159,Z1159⟩,⟨Z2017,Z5652,Z2017,Z2017⟩,⟨Z2960,(R (R (R Z7522 u30 30) u92 92) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z446 65),Z4214,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5096 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2270 107),Z6014,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z732 16),Z4732,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1492,Z5226,Z1492,Z1492⟩,⟨(R u113 Z2521 113),(R (R Z6820 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z4866 u72 72),Z1076,Z1076⟩,⟨(R Z1756 u38 38),Z5529,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2804,Z7244,Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4012 u72 72),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1183,Z4990,Z1183,Z1183⟩,⟨(R u56 Z2055 56),(R (R Z5686 u38 38) u102 102),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2991,(R (R Z7598 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z505,Z4368,Z505,Z505⟩,⟨Z1341,(R Z5118 u78 78),Z1341,Z1341⟩,⟨(R u109 Z2314 109),Z6306,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3183 u30 30),(R (R Z7774 u30 30) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4755 u72 72) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1576,(R (R Z5250 u38 38) u102 102),Z1576,Z1576⟩,⟨(R u113 Z2556 113),Z6900,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R Z4904 u78 78),Z1105,Z1105⟩,⟨Z1833,Z5556,Z1833,Z1833⟩,⟨(R u56 Z2844 56),Z7286,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,⟨Z1201,Z5010,Z1201,Z1201⟩,⟨Z2178,Z5750,Z2178,Z2178⟩,⟨(R u107 Z3035 107),(R (R Z7653 u30 30) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4490,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1384,(R Z5147 u78 78),Z1384,Z1384⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3236,(R (R Z7795 u30 30) u94 94),Z3236,Z3236⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4776 u38 38) u72 72) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1592,Z5271,Z1592,Z1592⟩,⟨Z2626,(R (R Z6973 u30 30) u94 94),Z2626,Z2626⟩,Z3493⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1142 u94 94),Z4926,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1880,Z5598,Z1880,Z1880⟩,⟨(R u56 Z2866 56),(R Z7448 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z363,(R Z4142 u78 78),Z363,Z363⟩,⟨Z1257,Z5054,Z1257,Z1257⟩,⟨(R u107 Z2230 107),Z5787,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3077,Z7682,Z3077,Z3077⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4580,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1423,(R Z5177 u78 78),Z1423,Z1423⟩,⟨(R u49 Z2499 49),Z6694,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3265⟩,⟨⟨(R u84 Z968 84),(R Z4816 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1612,Z5432,Z1612,Z1612⟩,⟨(R u49 Z2688 49),(R (R Z7008 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4847 u72 72),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5496,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨Z2778,Z7195,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3980 u72 72) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,(R (R Z4971 u38 38) u102 102),Z1165,Z1165⟩,⟨Z2026,Z5662,Z2026,Z2026⟩,⟨Z2973,(R (R Z7536 u30 30) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1315,(R Z5102 u78 78),Z1315,Z1315⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6062 u92 92),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R u109 Z3143 109),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z767,(R Z4737 u72 72),Z767,Z767⟩,⟨Z1509,Z5234,Z1509,Z1509⟩,⟨(R u49 Z2528 49),(R (R Z6848 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z4875 u72 72),Z1088,Z1088⟩,⟨(R Z1780 u102 102),(R (R Z5534 u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2830,(R Z7255 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z4019 u38 38) u72 72) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1187,(R (R Z4994 u38 38) u102 102),Z1187,Z1187⟩,⟨(R u112 Z2080 112),Z5708,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2995,(R (R Z7602 u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z509,Z4384,Z509,Z509⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5125 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2322 109),Z6338,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,(R (R Z7782 u30 30) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4760 u38 38) u72 72) u78 78) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,Z5257,Z1580,Z1580⟩,⟨(R u49 Z2576 49),Z6916,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z4909 u78 78),Z1114,Z1114⟩,⟨Z1850,(R (R Z5564 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u56 Z2850 56),Z7292,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z349 u72 72),Z4088,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u56 Z1211 56),Z5014,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2204,Z5760,Z2204,Z2204⟩,⟨(R u107 Z3044 107),(R (R Z7657 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1399,(R Z5154 u78 78),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6574 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3241,Z7833,Z3241,Z3241⟩⟩,⟨⟨(R u84 Z923 84),(R Z4783 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1600,Z5283,Z1600,Z1600⟩,⟨(R u56 Z2639 56),(R (R Z6983 u30 30) u94 94),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1146 u94 94),Z4931,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1886,(R (R Z5609 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2921 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4152 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1278,(R Z5060 u78 78),Z1278,Z1278⟩,⟨(R u107 Z2238 107),(R (R Z5821 u38 38) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3099,(R (R (R Z7688 u30 30) u92 92) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨Z1432,(R Z5192 u78 78),Z1432,Z1432⟩,⟨(R u113 Z2508 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3271⟩,⟨⟨Z979,(R Z4824 u72 72),Z979,Z979⟩,⟨Z1616,Z5442,Z1616,Z1616⟩,⟨(R u113 Z2708 113),Z7032,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27356 ok27356)
