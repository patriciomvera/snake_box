import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s34776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 9150269686876188377104) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8855364991469339918380) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 107761669537806) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 878288798419763216) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131685) (lf 8855364976076177129488) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 8855301948771138011194) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052578913616040) (lf 104465550524466) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113809185431687) (lf 1116982328389730334) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622121) (lf 9150503878454858579992) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062963875027648652) (lf 114358336749576) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8892402629997261095088) (lf 104464611000356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691192343) (lf 1116992774085738550) (lf 3691192343) (lf 3691192343)) (node (lf 12819292339) (lf 7822194198753371848744) (lf 12819292339) (lf 12819292339)) (node (lf 134154915848340) (lf 6272631652368769122316) (lf 134154915848340) (lf 134154915848340)) (node (lf 3547567) (lf 7010609521500759752752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 127004935774343) (lf 6862945479326081286160) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575583) (lf 1116994970222805038) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 6567788569145960087572) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399556) (lf 954842291477438480) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538124849165) (lf 6862945483724127797272) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 7600959383852160712768) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177963) (lf 1556542) (lf 16175177963) (lf 16175177963))) (node (node (lf 44533509398543) (lf 1080956280485314600) (lf 44533509398543) (lf 44533509398543)) (node (lf 91880723694654925561987088) (lf 7379472335485979164702) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1071971074416623758) (lf 8560036922513145774088) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712114389) (lf 6567833615037838524454) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261056275853262868) (lf 900825489529700416) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953395353) (lf 7822257249148155150376) (lf 12953395353) (lf 12953395353)) (node (lf 135254427353238) (lf 8707628891700623392780) (lf 135254427353238) (lf 135254427353238)) (node (lf 3375385) (lf 8781695110963702595632) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 864770297587679248) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575601) (lf 1080980466318344238) (lf 12953575601) (lf 12953575601)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626571) (lf 878307490654584856) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915460010125) (lf 864774695634190360) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 8855355999663247949896) (lf 5167996939) (lf 5167996939)) (node (lf 16175194347) (lf 1998964) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 954857689941966892) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564863632) (lf 7822239229252087496734) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5436448785) (lf 96766150443016) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 7231916403891613597738) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 1080973872671359048) (lf 10671579283) (lf 10671579283)) (node (lf 94902964506261946789871642) (lf 864785690750468140) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564270233) (lf 8707800028486463782924) (lf 14564270233) (lf 14564270233)) (node (lf 3326245) (lf 129754318340146) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 7379562399781945344016) (lf 15637815465) (lf 15637815465)) (node (lf 112713432342661) (lf 7527172402059630149686) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 114360618450986) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758505101) (lf 107212987285534) (lf 13758505101) (lf 13758505101)) (node (lf 34637770743847) (lf 8855274908481676066840) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344237589254090412032012) (lf 76974940848136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454063665) (lf 6936768495413189017636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 131952334995502) (lf 1220629) (lf 1220629)) (node (lf 3422855189) (lf 7600959365160463040542) (lf 3422855189) (lf 3422855189)) (node (lf 1080978823360118984) (lf 6124958620587021942796) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1999036) (lf 103365502009386) (lf 1999036) (lf 1999036))) (node (node (lf 1288063580369010710) (lf 1117009266760155220) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 855786745484361882) (lf 7379535393577343860780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520221225040) (lf 134149948997646) (lf 193520221225040) (lf 193520221225040)) (node (lf 3424565) (lf 114361960628286) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 3020234789) (lf 6715326490739862650896) (lf 3020234789) (lf 3020234789)) (node (lf 35738356211759) (lf 837769590141796398) (lf 35738356211759) (lf 35738356211759)) (node (lf 8929278100447367282850) (lf 127552879132686) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 819744752043212816) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 9150666003643397701648) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486430125394151096454) (lf 7822320309438543102010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 129754318340146) (lf 7449960491) (lf 7449960491))) (node (node (lf 711647915559436422) (lf 92369915854888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62126769446959) (lf 6346436652957855711262) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322785372643846045710) (lf 1114120) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577896691) (lf 8560226089090658467876) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 878307492936286266) (lf 10671562903) (lf 10671562903)) (node (lf 12819292327) (lf 837761893560336424) (lf 12819292327) (lf 12819292327)) (node (lf 974937) (lf 7231862344203410636812) (lf 974937) (lf 974937)) (node (lf 3293449) (lf 8707709976285125509168) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 8855193839290336739344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 954868679756480558) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 96766955749396) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 1116999919636250640) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292645) (lf 774702701878804504) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 7600977398250670227520) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177957) (lf 129756331606096) (lf 16175177957) (lf 16175177957))) (node (node (lf 44533509398537) (lf 107213926809644) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 8855211861385427648542) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 7231889363602151653384) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 8560081975002093977638) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 927847087293972544) (lf 10268893333) (lf 10268893333)) (node (lf 105565331456152) (lf 7600923341861002149928) (lf 105565331456152) (lf 105565331456152)) (node (lf 8120901717) (lf 8781442889593360089100) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 130853695766576) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 6863008529720864587792) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 7379535399074901999670) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 93469628776486) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797121270329483274) (lf 927848735823216664) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707655931444491223180) (lf 954846689523777560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 9150512912042392404040) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 6936723459416915230756) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 1116999921515298860) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3959873587) (lf 7527109338470707314718) (lf 3959873587) (lf 3959873587)) (node (lf 62127843385361) (lf 8560136001704948105224) (lf 62127843385361) (lf 62127843385361)) (node (lf 1693419988264583256) (lf 8781442906086034505770) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12550627467) (lf 927853686511222860) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559987) (lf 954857684640055340) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 129751768203276) (lf 1007709) (lf 1007709)) (node (lf 3326247) (lf 104466221613116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 9150485880549023481910) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388457) (lf 1392682) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13758734477) (lf 878304192522305566) (lf 13758734477) (lf 13758734477)) (node (lf 61027123585067) (lf 7600923333064909127704) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082829) (lf 78074452492296) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107241) (lf 8781442902787499622436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876947) (lf 837769597188259894) (lf 10268876947) (lf 10268876947)) (node (lf 7852236837) (lf 7600977379558972555294) (lf 7852236837) (lf 7852236837)) (node (lf 1080978823225868432) (lf 91268860657676) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2015470) (lf 107763548586026) (lf 2015470) (lf 2015470))) (node (node (lf 105014032031887) (lf 5829855753602429288464) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124077) (lf 9150422824656682041388) (lf 4094124077) (lf 4094124077)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473719) (lf 8781713136357328388164) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 1026915284316102818) (lf 7526983229984559317008) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576148511) (lf 954863182198259758) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258149) (lf 93468420816916) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 864780748316999696) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723179) (lf 6715326495137909162008) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259970569) (lf 8855355991966666555450) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 107764756545596) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764486) (lf 837761900606865448) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62125695672361) (lf 7379454321087469649950) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858300559) (lf 7231862342004387381256) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 9003056033251550101540) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 918841538850160698) (lf 12282159251) (lf 12282159251)) (node (lf 16577388711) (lf 6863008542915004121128) (lf 16577388711) (lf 16577388711)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (node (lf 3244301) (lf 8707746005082144538672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 7084324422609508073488) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 927851479636181038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 134150351650836) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 878296495538143256) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7379472332187444281368) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 7822347334334842257472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177901) (lf 129757942218856) (lf 16175177901) (lf 16175177901))) (node (node (lf 10035389090457605734408) (lf 878304193461829676) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132504104607917) (lf 864777994169073694) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 6567833598545164107784) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130803) (lf 8560090982201348735014) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563877001) (lf 1080969474624847936) (lf 14563877001) (lf 14563877001)) (node (lf 136352328122520) (lf 7600959370658021179432) (lf 136352328122520) (lf 136352328122520)) (node (lf 729113) (lf 8707664920497642422284) (lf 729113) (lf 729113)) (node (lf 3473695) (lf 103366038880306) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 8855256889685120040976) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 8855274924974350483510) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743115) (lf 1080971123154092056) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349415) (lf 7379517368183718068248) (lf 26941189349415) (lf 26941189349415)) (node (lf 8634004080183119200394) (lf 7822347340931912024140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 6494019616045590200356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936845489248239752) (lf 107214866432046) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 837769598262853778) (lf 9150422816960100646942) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858316945) (lf 104462731952136) (lf 114912858316945) (lf 114912858316945)) (node (lf 16712130793) (lf 7674647268860702900266) (lf 16712130793) (lf 16712130793))) (node (node (lf 12684796045) (lf 1117004868713644108) (lf 12684796045) (lf 12684796045)) (node (lf 103916399648923) (lf 7084369473998944649260) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 6567707501054132387854) (lf 1007643) (lf 1007643)) (node (lf 3309867) (lf 8560226102284798001212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 7822320286348798918672) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 8855364996966898057270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803241) (lf 107763951239216) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957880799342247591950) (lf 7527172385566955733016) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 78074452492296) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074417) (lf 8560090981101837107236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295441557) (lf 900819991971561526) (lf 14295441557) (lf 14295441557)) (node (lf 1387172460931465236) (lf 8855364983772758523934) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 12544200349672429617172) (lf 104463000387596) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16510730430) (lf 114360618450986) (lf 16510730430) (lf 16510730430))) (node (node (lf 104464276177038) (lf 6715299469142098378768) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953559227) (lf 7822284272944942678060) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 7674638246268285353998) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 127557308317776) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 9150296708473952649232) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405471) (lf 918836583665713198) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564549) (lf 114359142055956) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 918841536031588368) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 7526983234382605828120) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 8855392020763685584954) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722712141) (lf 134153036005436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 26939175854093) (lf 918826693899681832) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 774706000413687838) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532684431) (lf 6272640657369000624136) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 6494019617145101828134) (lf 8121131093) (lf 8121131093))) (node (node (lf 6715326495144419672198) (lf 1080966176089964602) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711688375) (lf 8855256902879259574312) (lf 16711688375) (lf 16711688375)) (node (lf 1777815) (lf 6567806579146423091212) (lf 1777815) (lf 1777815)) (node (lf 3440913) (lf 8781587024572645507120) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 8855211853688846254096) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028272) (lf 954875276826345518) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 8855211858086892765208) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443753096) (lf 9150539929242110165056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906480301) (lf 130857722298476) (lf 15906480301) (lf 15906480301))) (node (node (lf 97316511015049) (lf 878307491996762156) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030800529) (lf 6863008537417445982238) (lf 132503030800529) (lf 132503030800529)) (node (lf 5436448841) (lf 7674638242969750470664) (lf 5436448841) (lf 5436448841)) (node (lf 2023667) (lf 127554489745446) (lf 2023667) (lf 2023667))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 33539064487979) (lf 8855364989270316662824) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 8707709956493916209164) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 104465550524466) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 7527109330774125920272) (lf 11342749833) (lf 11342749833)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 96768432144426) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940485) (lf 878294296917508126) (lf 9731940485) (lf 9731940485)) (node (lf 26941189316623) (lf 7084387477402337886232) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 9150666036628746534988) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7674611236765148987428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 112163272884270) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 7822284265248361283614) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579145) (lf 127552476479496) (lf 132505178579145) (lf 132505178579145)) (node (lf 1121531563521933528) (lf 7231970447087142141994) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103364428988556) (lf 1080977173353726030) (lf 103364428988556) (lf 103364428988556)) (node (lf 855787295844221098) (lf 7822239236948668891180) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 761941) (lf 96766553096206) (lf 761941) (lf 761941)) (node (lf 3506479) (lf 127555966140476) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 7822338300747308433424) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302181895) (lf 7379562422871689527354) (lf 5302181895) (lf 5302181895)) (node (lf 9150666052579048063144) (lf 130853695766576) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370723237347941498886) (lf 954852741804097566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 9150485864056349065240) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062963875027697860) (lf 91268592222216) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057660081) (lf 7674692301558441803812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 954863187500105782) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 6715389554328785485864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704738771093) (lf 129751768203276) (lf 134704738771093) (lf 134704738771093)) (node (lf 3252619) (lf 6936777509209513541680) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 7526956208386795044880) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 8560145012202737745934) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 6198817656675055681552) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 8855392013067104190508) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990851) (lf 8781587005880947834894) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 774708755769425936) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350187) (lf 9150512881256066826256) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503843527) (lf 9150449853951027707962) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 107764085456946) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124972175) (lf 1116999920575774750) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189333009) (lf 8855364980474223640600) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028331806735) (lf 127552476479496) (lf 61028331806735) (lf 61028331806735)) (node (lf 1085498367919390896) (lf 7674728330355460833316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691241495) (lf 1116999922186387510) (lf 3691241495) (lf 3691241495)) (node (lf 12282388647) (lf 8855211866882985787432) (lf 12282388647) (lf 12282388647)) (node (lf 1098997070629994644) (lf 6493992581253686394892) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178761) (lf 7231970450385677025328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 819747502366670982) (lf 7084306408210998558736) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105015911309471) (lf 900825483422728238) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241445) (lf 6567806583544469602324) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 954870333050617872) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 7084306412609045069848) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 114362363281476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 1080971124227833896) (lf 26939175837705) (lf 26939175837705)) (node (lf 91882494649641645491191848) (lf 7527046288075924013086) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1071970524325265550) (lf 91268592222216) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641205973) (lf 6936768496512700645414) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711688361) (lf 8855274917277769089064) (lf 16711688361) (lf 16711688361)) (node (lf 1777753) (lf 93467883945996) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 127555160834096) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929608) (lf 900799095143514128) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12953559217) (lf 1117009263874179118) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 900809545872900120) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 900803493190025240) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 9150503904843137646664) (lf 5302214667) (lf 5302214667)) (node (lf 16175194343) (lf 6272640672762163413028) (lf 16175194343) (lf 16175194343))) (node (node (lf 114910844559501) (lf 954870334929666092) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564830864) (lf 8855256897381701435422) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62127843418129) (lf 8560090965708674318344) (lf 62127843418129) (lf 62127843418129)) (node (lf 2039929) (lf 7674638261661448142890) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 1080973874818842696) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 900814488306303020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 114358605185036) (lf 16711884953) (lf 16711884953)) (node (lf 3162407) (lf 130853829984306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 7527136352371890192400) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377215173) (lf 7600959378354602573878) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 127554758180906) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552868493) (lf 819744752982736926) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841409253391) (lf 9150422813661565763608) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 6051162634893771505672) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 7674638258362913259556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46730922074131) (lf 131954482479150) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852154917) (lf 7822320294045380313118) (lf 7852154917) (lf 7852154917)) (node (lf 941365585509941392) (lf 8781289767206029213708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1933500) (lf 104465013653546) (lf 1933500) (lf 1933500))) (node (node (lf 1288063580369010702) (lf 1117009268907638868) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1548349) (lf 7600896322462261133356) (lf 1548349) (lf 1548349)) (node (lf 23623073880) (lf 1163278) (lf 23623073880) (lf 23623073880)) (node (lf 3359031) (lf 8560226106682844512324) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 6862900443329807499280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 864791188308672558) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315726437) (lf 130851414065166) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 878301992559493136) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 6198817661073102192664) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 8855337977568157040698) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 134152364916786) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600770206283894702214) (lf 107213658374184) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695688721) (lf 6715371534432717832222) (lf 62125695688721) (lf 62125695688721)) (node (lf 12322920481182758551566) (lf 6125057697579801018376) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662515) (lf 8707800041680603316260) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 900822190994817082) (lf 10268893319) (lf 10268893319)) (node (lf 12819292311) (lf 864783491727212584) (lf 12819292311) (lf 12819292311)) (node (lf 729111) (lf 8560027917512914272268) (lf 729111) (lf 729111)) (node (lf 3326217) (lf 103365904662576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 774698303832293392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 864796144299327646) (lf 1080969471201902638) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443547845) (lf 97866467393556) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 734173610880778264) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 6715389545532692463640) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 130855843250256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389073414974177288) (lf 819749701120606252) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318390276241) (lf 9150359766565317345310) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434573) (lf 7674611221371986198536) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147507) (lf 96768163708966) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893321) (lf 927848738507571264) (lf 10268893321) (lf 10268893321)) (node (lf 136352328237224) (lf 7822284270745919422504) (lf 136352328237224) (lf 136352328237224)) (node (lf 5973385241) (lf 96766418878476) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 134152230699056) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 7084369458605781860368) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 7527109351664846848054) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 96768163708966) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121270128132100) (lf 954852741401444376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 1080947480969199640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772278987) (lf 8855392028460266979400) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 7674593222366639472676) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7674638247921714299016) (lf 100066497314862) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 63225610002451) (lf 7600896314765679738910) (lf 63225610002451) (lf 63225610002451)) (node (lf 7583965201) (lf 103363220307976) (lf 7583965201) (lf 7583965201)) (node (lf 1693419988264484952) (lf 96768432144426) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403094669) (lf 954875282128011340) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559979) (lf 1080958476085477420) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 130851279847436) (lf 761883) (lf 761883)) (node (lf 3424553) (lf 7674728343549600366652) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 9150449830861283524624) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172896167502018) (lf 7822338321638029361206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899561) (lf 97868346441776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 864780749256523806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810447) (lf 7822284261949826400280) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 6051171642093026263048) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107217) (lf 96768029491236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235091) (lf 878304194132918326) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852236821) (lf 7822338308443889827870) (lf 7852236821) (lf 7852236821)) (node (lf 1744981) (lf 93467883945996) (lf 1744981) (lf 1744981)) (node (lf 2015422) (lf 8560226092389193351210) (lf 2015422) (lf 2015422))) (node (node (lf 87421510402190) (lf 6198790635077291409424) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 6567833601843698991118) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 8707908152260916215888) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 7600770206279531741200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 1080963973643681838) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852630117) (lf 96766955749396) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 878307490117713936) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964941) (lf 6862900447727854010392) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 9150503897146556252218) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 114361826410556) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 878304193193394216) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 7822176178857304195102) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967695) (lf 8560027915313891016712) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 127554355527716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546503) (lf 927848738104918074) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540295949652901910) (lf 8707610877302113878028) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 3293453) (lf 107763951239216) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 1080973869248479278) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 91270471270436) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 89620398587928) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 7527046284777389129752) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 8855365002464456196160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057627309) (lf 130857453863016) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 864785690750451747) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030833297) (lf 900806791724908574) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523123217) (lf 6936768480020026228744) (lf 44535523123217) (lf 44535523123217)) (node (lf 2040055) (lf 103365233573926) (lf 2040055) (lf 2040055))) (node (node (lf 972861642219094152) (lf 1080971125838446656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 7822320299542938452008) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 97865930522636) (lf 8120901705) (lf 8120901705)) (node (lf 3490079) (lf 7231979458684443410482) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 11879653541) (lf 9150404794865009737744) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 9150422830154240180278) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 130853024677926) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787531) (lf 1116982327987077144) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994347) (lf 7527091320773662916632) (lf 34637904994347) (lf 34637904994347)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 6567806592340562624548) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 105564055535662) (lf 1543675923) (lf 1543675923)) (node (lf 1089973376620322978) (lf 7379562407478526738462) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 107761266884616) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712114409) (lf 8560090984400371990570) (lf 16712114409) (lf 16712114409))) (node (node (lf 10335977612) (lf 1117004870861127756) (lf 10335977612) (lf 10335977612)) (node (lf 103916399583387) (lf 7379517379178834346028) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558312547454107674) (lf 90169483231246) (lf 1558312547454107674) (lf 1558312547454107674)) (node (lf 3326251) (lf 8707800054874742849596) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 8855337954478412857360) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789159081) (lf 114361021104176) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863553039) (lf 918823944785068062) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 7600959361861928157208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 6493920521460625080328) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 8707664933691781955620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 918834390481076278) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230484) (lf 107761535320076) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3162371) (lf 127554758180906) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 6862873421732043227152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685107373) (lf 8855301941074556616748) (lf 12685107373) (lf 12685107373)) (node (lf 1876131) (lf 8707655914397899292686) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 8781713142954398154832) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 6346436645261274316816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575611) (lf 927843783054671918) (lf 12953575611) (lf 12953575611)) (node (lf 6778560549) (lf 127553281785876) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 927848735286345744) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538393350157) (lf 8855148807692109463576) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485861384) (lf 9150539925943575281722) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 1540156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 918841537642201128) (lf 44531361898509) (lf 44531361898509)) (node (lf 62126769446953) (lf 6715389548831227346974) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071971074416656582) (lf 6494001586253917896712) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712114419) (lf 6567806593440074252326) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 1080971125435793466) (lf 1253401) (lf 1253401)) (node (lf 12282306713) (lf 9150404808059149271080) (lf 12282306713) (lf 12282306713)) (node (lf 2023623) (lf 6936741460621285212172) (lf 2023623) (lf 2023623)) (node (lf 3457297) (lf 9002947953457562779696) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 9150359758868735950864) (lf 26940786647049) (lf 26940786647049)) (node (lf 175926223011888) (lf 1080976068271767598) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257831) (lf 103365099356196) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 837759151089598488) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 9150359763266782461976) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 134156257230956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059465) (lf 900814494413422636) (lf 114908697059465) (lf 114908697059465)) (node (lf 132504104607889) (lf 7084369466302363254814) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418185) (lf 8560081958509419560968) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880247) (lf 6567833617236861780010) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 927851485340483656) (lf 1269907) (lf 1269907)) (node (lf 33539064487963) (lf 8855392010868080934952) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885013) (lf 103363488743436) (lf 16711885013) (lf 16711885013)) (node (lf 3227941) (lf 107764085456946) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 7822257235954015617040) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 97867943788586) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95117487743109) (lf 774708756708950046) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 7379535382582227583000) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 8855392031758801862734) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 8560054952304818077732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 113262784528430) (lf 12013723795) (lf 12013723795)) (node (lf 4094058533) (lf 8855301933377975222302) (lf 4094058533) (lf 4094058533)) (node (lf 114912724066449) (lf 134149546344456) (lf 114912724066449) (lf 114912724066449)) (node (lf 8255266875) (lf 7674692304856976687146) (lf 8255266875) (lf 8255266875))) (node (node (lf 12617678988) (lf 1117005970372755534) (lf 12617678988) (lf 12617678988)) (node (lf 855787295844221082) (lf 8855256905078282829868) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 761933) (lf 97866064740366) (lf 761933) (lf 761933)) (node (lf 3522863) (lf 129754989428796) (lf 3522863) (lf 3522863)))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 8855355968876922372112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217785703672605851654) (lf 7527136375461634375738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 134152230699056) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622125) (lf 7600977376260437671960) (lf 35737416622125) (lf 35737416622125)) (node (lf 936861435992506508) (lf 93467615510536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789224625) (lf 8560136017098110894116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910035) (lf 954870335600754742) (lf 1677910035) (lf 1677910035)) (node (lf 11437512784544503578646) (lf 6862963506918730334248) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 130851279847436) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293443) (lf 7010564485504485965872) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 7600743184681767469072) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 8855355984270085161004) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 104463134605326) (lf 1892515) (lf 1892515)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 35738356244527) (lf 9150539918246993887276) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990819) (lf 114358739402766) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111943) (lf 878296495001272336) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131661) (lf 8855391997673941401616) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893165191) (lf 7527172404258653405242) (lf 13893165191) (lf 13893165191)) (node (lf 7315742795) (lf 114361155321906) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124955787) (lf 774711505823563816) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695688745) (lf 8855392002071987912728) (lf 62125695688745) (lf 62125695688745)) (node (lf 61028197556295) (lf 129751499767816) (lf 61028197556295) (lf 61028197556295)) (node (lf 1085498367650955440) (lf 8560172045895129923620) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3691175943) (lf 864793387331960867) (lf 3691175943) (lf 3691175943)) (node (lf 12282388631) (lf 9150359772062875484200) (lf 12282388631) (lf 12282388631)) (node (lf 134154714382484) (lf 6567779557548658819084) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211529) (lf 7674692308155511570480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981128999074) (lf 7527028265980833103888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12819325111) (lf 918839882200645678) (lf 12819325111) (lf 12819325111)) (node (lf 16443613413) (lf 93468420816916) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 1080971122617221136) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 7379454317788934766616) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 8855337980866691924032) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726093) (lf 1605700) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361882121) (lf 1116985077504344104) (lf 44531361882121) (lf 44531361882121)) (node (lf 91882494649641645491159056) (lf 7600833264370896437278) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1712209) (lf 6494019600652427411464) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 7010555472807673069606) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056275853262856) (lf 918839888039215168) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16711688345) (lf 7379562412976084877352) (lf 16711688345) (lf 16711688345)) (node (lf 729173) (lf 6936768482219049484300) (lf 729173) (lf 729173)) (node (lf 3424537) (lf 8781713125362212110384) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 954842291477266448) (lf 11342766245) (lf 11342766245)) (node (lf 106115624304816) (lf 1117024657037197358) (lf 106115624304816) (lf 106115624304816)) (node (lf 9076870068535266164902) (lf 134151425392676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 900827138058944536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 918817891967942680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 7822347338732888768584) (lf 13893214411) (lf 13893214411)) (node (lf 16175194319) (lf 6494001601647080685604) (lf 16175194319) (lf 16175194319))) (node (node (lf 114910844559497) (lf 1080958479508570156) (lf 114910844559497) (lf 114910844559497)) (node (lf 8855301943827363070096) (lf 7084387480700872769566) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 7583965257) (lf 7231970428395444469768) (lf 7583965257) (lf 7583965257)) (node (lf 13872496543863466164312) (lf 8560081977201117233194) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550660251) (lf 1117002669690388552) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 918828887084220460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018828214424) (lf 127552744914956) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3211559) (lf 134152364916786) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 15637749897) (lf 7600923328666862616592) (lf 15637749897) (lf 15637749897)) (node (lf 117111478853765) (lf 7822320307239519846454) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803301) (lf 129753781469226) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988677) (lf 878301993499017246) (lf 11610988677) (lf 11610988677)) (node (lf 61026049810471) (lf 7379562404179991855128) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 7231754255613330292744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488242360368) (lf 8560081973902582349860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5704458261) (lf 136350381572142) (lf 5704458261) (lf 5704458261)) (node (lf 7852154901) (lf 8855337962174994251806) (lf 7852154901) (lf 7852154901)) (node (lf 1080978823360118928) (lf 81373255860236) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16376496316) (lf 7674728333653995716650) (lf 16376496316) (lf 16376496316))) (node (node (lf 1288063580368977934) (lf 1117024659922944112) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575931) (lf 7822257251347178405932) (lf 4362575931) (lf 4362575931)) (node (lf 23623073872) (lf 6936714440123032567822) (lf 23623073872) (lf 23623073872)) (node (lf 3408183) (lf 8707800059272789360708) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 7084261372214724771856) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356146207) (lf 900819985864507438) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852597349) (lf 90169885884436) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 837759150552727568) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 9150485882748046737466) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1458226) (lf 15906726091) (lf 15906726091))) (node (node (lf 927820697673220230) (lf 819747502097350696) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737416605737) (lf 6862945487022662680606) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920481182758518798) (lf 6493992579054663139336) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880243) (lf 8781587017975575740452) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 12282175639) (lf 12282175639)) (node (lf 16577454263) (lf 918826688060964904) (lf 16577454263) (lf 16577454263)) (node (lf 974919) (lf 8707601870102859120652) (lf 974919) (lf 974919)) (node (lf 3178765) (lf 7674728336952530599984) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 6715389541134645952528) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 1116998268757737518) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8781713109969049321492) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 878288798956634136) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577771) (lf 6862963498122637312024) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013001) (lf 8855355995265201438784) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057823917) (lf 134154378182736) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750796) (lf 878301994438541356) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030833321) (lf 819741997224280094) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523155985) (lf 8560054936911655288840) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147447) (lf 6936777503711955402790) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876937) (lf 954868685058244672) (lf 10268876937) (lf 10268876937)) (node (lf 136352328237208) (lf 8855301938875533361192) (lf 136352328237208) (lf 136352328237208)) (node (lf 729161) (lf 6936777489418304241676) (lf 729161) (lf 729161)) (node (lf 3408159) (lf 7010609522600271380530) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 7379517363785671557136) (lf 11342766217) (lf 11342766217)) (node (lf 614467) (lf 7600896327959819272246) (lf 614467) (lf 614467)) (node (lf 66527500738633) (lf 97867675353126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887797121270329483268) (lf 954870333587488792) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 6863008534118911098904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 9150539933640156676168) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 936845489248256140) (lf 107214597963822) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102816619585683) (lf 7822257243650597011486) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858317001) (lf 7231979435594699227144) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988130267224) (lf 6936777505910978658346) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12684845205) (lf 954875284275494988) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559963) (lf 1116987273641312300) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007691) (lf 134149814779916) (lf 1007691) (lf 1007691)) (node (lf 3162411) (lf 8560172059089269456956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841543503883) (lf 7527172381168909221904) (lf 25841543503883) (lf 25841543503883)) (node (lf 7822338331541218279556) (lf 8855355989767643299894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474212521) (lf 103365904662576) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 8855301930079440338968) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 6493893499862860808200) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107185) (lf 6936777502612443775012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408787) (lf 864791194952532022) (lf 14295408787) (lf 14295408787)) (node (lf 7852040213) (lf 8855355976573503766558) (lf 7852040213) (lf 7852040213)) (node (lf 64327135043605) (lf 96766418878476) (lf 64327135043605) (lf 64327135043605)) (node (lf 1949886) (lf 8707800044979138199594) (lf 1949886) (lf 1949886))) (node (node (lf 104464276209814) (lf 6346364587667236257808) (lf 104464276209814) (lf 104464276209814)) (node (lf 1423172670715281452) (lf 7527136367765052981292) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1925349) (lf 6936768483318561112078) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 8781695128555888640080) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 7822131135164449013776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638307647519) (lf 864793387331960878) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 900809545336029200) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 7084261376612771282968) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877828) (lf 7822347331036307374138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 127555966140476) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 8855193846986918133790) (lf 62126769446957) (lf 62126769446957)) (node (lf 113813078204559) (lf 8781388844198808289288) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131123) (lf 8781713118765142343716) (lf 8121131123) (lf 8121131123))) (node (node (lf 12282224791) (lf 954865386523361338) (lf 12282224791) (lf 12282224791)) (node (lf 12953510057) (lf 7379517376979811090472) (lf 12953510057) (lf 12953510057)) (node (lf 1777863) (lf 91268860657676) (lf 1777863) (lf 1777863)) (node (lf 3293455) (lf 8560226095687728234544) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 7600833256674315042832) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028284) (lf 1117002666804314158) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040927463) (lf 93469494558756) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 107212584632344) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884139) (lf 7600833261072361553944) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 9150512907644345892928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 134155988795496) (lf 15906676941) (lf 15906676941))) (node (node (lf 97316511015053) (lf 864785697394393132) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751733905) (lf 918821190502826014) (lf 106114751733905) (lf 106114751733905)) (node (lf 7583965263) (lf 7010555456314998652936) (lf 7583965263) (lf 7583965263)) (node (lf 16712130791) (lf 8560145025396877279270) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 8855337967672552390696) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973286937) (lf 7010609501709550452748) (lf 5973286937) (lf 5973286937)) (node (lf 3522847) (lf 8560145031993947045938) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 7084387473004291375120) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 134151559610406) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11610988683) (lf 1116999920173121560) (lf 11610988683) (lf 11610988683)) (node (lf 26941189349391) (lf 8855256894083166552088) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 8855392030659290234956) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856913489) (lf 6936741473815424745508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 107215269134382) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177395601554) (lf 7527136360068471586846) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 8707800026287440527368) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114393) (lf 8707664936990316838954) (lf 16712114393) (lf 16712114393))) (node (node (lf 12617728148) (lf 954876383787122766) (lf 12617728148) (lf 12617728148)) (node (lf 105015911276715) (lf 7527091331768779194412) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 91268994875406) (lf 1663131) (lf 1663131)) (node (lf 3359023) (lf 9002947960054632546364) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 837764100167843978) (lf 9150485859658302554128) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 127555160834096) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863536651) (lf 918841536971112478) (lf 43433863536651) (lf 43433863536651)) (node (lf 91277957943850287122137102) (lf 7822320290746845429784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 81372987424776) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856721) (lf 97867541135396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 918841538581725238) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 9150666011339979096094) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 114358605185036) (lf 134704738771141) (lf 134704738771141)) (node (lf 3195139) (lf 129753781469226) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 7084234350616960499728) (lf 1335331) (lf 1335331)) (node (lf 12685107373) (lf 9150449846254446313516) (lf 12685107373) (lf 12685107373)) (node (lf 1925351) (lf 96766553096206) (lf 1925351) (lf 1925351)) (node (lf 3195197) (lf 8781713156148537688168) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 756683905322778640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 954865381221548078) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906709733) (lf 1212436) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 954842291477176336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 6346436649659320827928) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614661) (lf 9150666026733141884986) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016382146554406048989228) (lf 114361960628286) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854089) (lf 927833893154439208) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695639569) (lf 6862963501421172195358) (lf 62125695639569) (lf 62125695639569)) (node (lf 936862535504150670) (lf 6567788562548890320904) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662549) (lf 6936741474914936373286) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261021641035644936) (lf 1116994973108994106) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711606441) (lf 7084387486198430908456) (lf 16711606441) (lf 16711606441)) (node (lf 1630359) (lf 7010528436916257636364) (lf 1630359) (lf 1630359)) (node (lf 3522833) (lf 114361021104176) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 819734300642885648) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575613) (lf 1117004865827602478) (lf 12953575613) (lf 12953575613)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 878304192119652376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 819738698689396760) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 7600977402648716738632) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1933420) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559503) (lf 918828892922937388) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446778294416) (lf 7379517371482252951582) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 8781442887394336833544) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023655) (lf 6936768498711723900970) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 927851487487967304) (lf 1269899) (lf 1269899)) (node (lf 67624059232307) (lf 819749693805674540) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 104463000387596) (lf 14564368537) (lf 14564368537)) (node (lf 3260709) (lf 114361155321906) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 8855274904083629555728) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 8855301946572114755638) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404873) (lf 103365502009386) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112709673787525) (lf 878296495940796446) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637904994319) (lf 7527109335172172431384) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551661581) (lf 9150666037728258162766) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 8707628904894762926116) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013756563) (lf 116559171977262) (lf 12013756563) (lf 12013756563)) (node (lf 4094058517) (lf 9150449838557864919070) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579089) (lf 78074720927756) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443613373) (lf 8560136020396645777450) (lf 16443613373) (lf 16443613373))) (node (node (lf 1302559) (lf 1080980469741125716) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 9150404810258172526636) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820749) (lf 114358739402766) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 8560172060188781084734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92918464454791) (lf 734170311808974864) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 9150503874056812068880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181639) (lf 7600923351756606799930) (lf 13893181639) (lf 13893181639)) (node (lf 9150634525732254580904) (lf 1441840) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431691) (lf 1080953531370700830) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189365777) (lf 7822338305145354944536) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062963875027697804) (lf 96766150443016) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1085498367919587536) (lf 8707709969688055742500) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080579607) (lf 1080963977066709046) (lf 2080579607) (lf 2080579607)) (node (lf 11437512780695877238806) (lf 7084324435803647606824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134154915848388) (lf 1146892) (lf 134154915848388) (lf 134154915848388)) (node (lf 3350935) (lf 7674647272159237783600) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 7822104113566684741648) (lf 417827) (lf 417827)) (node (lf 1581245) (lf 9150503889449974857772) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 7674728318260832927758) (lf 1990891) (lf 1990891)) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 711647909048991760) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 9150666019036560490540) (lf 35738356244511) (lf 35738356244511)) (node (lf 1597603) (lf 8781695092272004923406) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432581) (lf 107212047761424) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416811) (lf 9150539902853831098384) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 7600959380553625829434) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 127555295051826) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 878296496611885096) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416622097) (lf 9150666008041444212760) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920481182758551622) (lf 134149546344456) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085497268139327664) (lf 8781532974780047196196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893331) (lf 864793393975787578) (lf 10268893331) (lf 10268893331)) (node (lf 16577388723) (lf 819747494782418984) (lf 16577388723) (lf 16577388723)) (node (lf 729159) (lf 6936714439023520940044) (lf 729159) (lf 729159)) (node (lf 3227913) (lf 8560136023695180660784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 7822176171160722800656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12819325087) (lf 927847081589604398) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 7674638249566820237332) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 1116982327450206224) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 7822176175558769311768) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035269) (lf 9150485886046581620800) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 127557308317776) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398541) (lf 94568939110444) (lf 44533509398541) (lf 44533509398541)) (node (lf 91882494649641645356941328) (lf 7822194193255813709854) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 44535523156041) (lf 7010528434717234380808) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027414004498644) (lf 7674638259462424887334) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261056275853246472) (lf 918841539252813888) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16711491737) (lf 7527136365566029725736) (lf 16711491737) (lf 16711491737)) (node (lf 5973385289) (lf 8707655913298387664908) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 129754184122416) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 11879653543) (lf 1116971880478523408) (lf 11879653543) (lf 11879653543)) (node (lf 1597507) (lf 7084387493895012302902) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1343524) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 918823944382414872) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 927825091356901400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 8855365006862502707272) (lf 15772262603) (lf 15772262603)) (node (lf 16040943823) (lf 6567788577942053109796) (lf 16040943823) (lf 16040943823))) (node (node (lf 792713258540826760) (lf 1116987276527599660) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 7379535385880762466334) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 7674692286165279014920) (lf 5436416017) (lf 5436416017)) (node (lf 1693419988264583272) (lf 8707655929791062081578) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12550627475) (lf 1117002671837872200) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 927836086473179180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 8781713105571002810380) (lf 761931) (lf 761931)) (node (lf 3227943) (lf 8707718990081450033212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 7822284257551779889168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 8855337975369133785142) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789388489) (lf 134151828045866) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472325) (lf 837759151492251678) (lf 13758472325) (lf 13758472325)) (node (lf 34637770743823) (lf 7527136356769936703512) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114897932) (lf 76974940848136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312604388730732592) (lf 8707655926492527198244) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182981044251920580612) (lf 136352529055790) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4093943829) (lf 9150485867354883948574) (lf 4093943829) (lf 4093943829)) (node (lf 1080978823360086160) (lf 90169349013516) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16376496316) (lf 8560172049193664806954) (lf 16376496316) (lf 16376496316))) (node (node (lf 10551816850382935736334) (lf 1117024662070427760) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738222026797) (lf 8855274919476792344620) (lf 35738222026797) (lf 35738222026797)) (node (lf 23623041104) (lf 8781388847497343172622) (lf 23623041104) (lf 23623041104)) (node (lf 3424567) (lf 114362363281476) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 7379409277394614468624) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148527) (lf 918834384642424878) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047258181) (lf 91269397528596) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 878304191582781456) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124898317) (lf 711652307095502872) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120437257) (lf 7822338323837052616762) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 104466221613116) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 878301994170105896) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 26941055115281) (lf 7084306415907579953182) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405666967755) (lf 6936714436824497684488) (lf 131405666967755) (lf 131405666967755)) (node (lf 135256306770098) (lf 9002947946860493013028) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 10671546515) (lf 918836589504331834) (lf 10671546515) (lf 10671546515)) (node (lf 12282290327) (lf 1080956277062221864) (lf 12282290327) (lf 12282290327)) (node (lf 581655) (lf 8781388846397831544844) (lf 581655) (lf 581655)) (node (lf 3195149) (lf 8560172052492199690288) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 6862963493724590800912) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356260913) (lf 918844280247222318) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369543845) (lf 129752305074196) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 774708756306296856) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 7084324427007554584600) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769540) (lf 9150503900445091135552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177933) (lf 1704016) (lf 16175177933) (lf 16175177933))) (node (node (lf 10035389090457605750792) (lf 837764099630121004) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 837756396002197534) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465225) (lf 93467615510536) (lf 5436465225) (lf 5436465225)) (node (lf 7986896951) (lf 7010564480006927826982) (lf 7986896951) (lf 7986896951))) (node (node (lf 14563877013) (lf 954870336271843392) (lf 14563877013) (lf 14563877013)) (node (lf 136351657033880) (lf 7527172394363048755240) (lf 136351657033880) (lf 136351657033880)) (node (lf 991321) (lf 7010564465713276665868) (lf 991321) (lf 991321)) (node (lf 3440927) (lf 8560136024794692288562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 15637749927) (lf 7822239221555506102288) (lf 15637749927) (lf 15637749927)) (node (lf 1614019) (lf 7822257256844736544822) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 114360350015526) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731940491) (lf 1080953530968047640) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 7084369463003828371480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246155) (lf 9150666034429723279432) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 91270471270436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248256136) (lf 102265520603182) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213631667) (lf 8855274911780210950174) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 8560145008904202862600) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130805) (lf 7010564482205951082538) (lf 16712130805) (lf 16712130805))) (node (node (lf 12684845197) (lf 1080976073842098252) (lf 12684845197) (lf 12684845197)) (node (lf 103916399648939) (lf 6863008545114027376684) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 6493920524759159963662) (lf 614427) (lf 614427)) (node (lf 3244331) (lf 107764756545596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 7600959357463881646096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 9150503894947532996662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803273) (lf 104465416306736) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25840603766799) (lf 900809546275553310) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585039) (lf 9150449835259330035736) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886871693) (lf 8781289765007005958152) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192074449) (lf 7010564478907416199204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268876933) (lf 878307492667850806) (lf 10268876933) (lf 10268876933)) (node (lf 1387172460931465252) (lf 9150503881753393463326) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 12544308438262711230532) (lf 103363488743436) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16510730430) (lf 8781587021274110623786) (lf 16510730430) (lf 16510730430))) (node (node (lf 104464276209806) (lf 684626311284719632) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953559227) (lf 7600923344060025405484) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 7010555459613533536270) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 9003056057440805912656) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 8855148803294062952464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 900822184887795758) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315693605) (lf 103364025614356) (lf 7315693605) (lf 7315693605))) (node (node (lf 6198790635083801870468) (lf 900827137522073616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055082509) (lf 7379409281792660979736) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 8855364999165921312826) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 129754989428796) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 878307491728326696) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695672337) (lf 9150341752166807830558) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405532717199) (lf 90169080578056) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131109) (lf 129753378816036) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 12953510041) (lf 7822239234749645635624) (lf 12953510041) (lf 12953510041)) (node (lf 2023641) (lf 6494019602851450667020) (lf 2023641) (lf 2023641)) (node (lf 3375377) (lf 8707800048277673082928) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 7822194185559232315408) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702576) (lf 927853678659469358) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 96768029491236) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 819744752580083736) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 7822194189957278826520) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 8855392024062220468288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 1900648) (lf 15906676909) (lf 15906676909))) (node (node (lf 114908697059469) (lf 864785690951942188) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607913) (lf 1080950779504082974) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465169) (lf 7231916385199915925512) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 8781587019075087368230) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959676955) (lf 1116999922857476160) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 8855355982071061905448) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901657) (lf 7674692288364302270476) (lf 8120901657) (lf 8120901657)) (node (lf 3178789) (lf 8707718984583891894322) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 7379535378184181071888) (lf 128104984289445) (lf 128104984289445)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 1359910) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472331) (lf 756694358199435294) (lf 13758472331) (lf 13758472331)) (node (lf 34637904994343) (lf 9150404799263056248856) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162629) (lf 9150539935839179931724) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 7010528450110397169700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 109964249595950) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376418857106) (lf 7600923336363444011038) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595473) (lf 9002947931467330224136) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712016089) (lf 97867943788586) (lf 16712016089) (lf 16712016089))) (node (node (lf 12617728140) (lf 1080977171206242382) (lf 12617728140) (lf 12617728140)) (node (lf 105015911211163) (lf 7600878308063751618604) (lf 105015911211163) (lf 105015911211163)) (node (lf 1654938) (lf 93468018163726) (lf 1654938) (lf 1654938)) (node (lf 3457327) (lf 114361826410556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578930204834) (lf 7600977371862391160848) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302198343) (lf 9150666024534118629430) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052579048063176) (lf 129754184122416) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43433863667727) (lf 927848736225869854) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 8855337958876459368472) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 90169080578056) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 7010609514903689986084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954846693886673028) (lf 927848737836482614) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 774711497971826728) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307415701) (lf 127552744914956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 134151828045866) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 7379382255796850196496) (lf 303139) (lf 303139)) (node (lf 1548475) (lf 7822320301741961707564) (lf 1548475) (lf 1548475)) (node (lf 1990887) (lf 103363622961166) (lf 1990887) (lf 1990887)) (node (lf 3277117) (lf 9003083094431732973676) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 6715371526736136437776) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575607) (lf 1080966172666970158) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 90169885884436) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399558) (lf 954852740864573456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416781) (lf 756688303369289752) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 129755123646526) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 954870334661230632) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446929) (lf 7084324430306089467934) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071971074416656526) (lf 7010510420318724866056) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712114405) (lf 93469628776486) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330573011789929414664) (lf 1116999922454822970) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711606425) (lf 7527109343968265453608) (lf 16711606425) (lf 16711606425)) (node (lf 2023575) (lf 7674611223571009454092) (lf 2023575) (lf 2023575)) (node (lf 3178773) (lf 8707908134668730171440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 837748699420803088) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691421873) (lf 1080977167783411758) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911015) (lf 114360215797796) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 837753097467314200) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181279307) (lf 7822338331533634011208) (lf 7181279307) (lf 7181279307)) (node (lf 62129856700463) (lf 1949806) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316510998665) (lf 927848737165393964) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080969475564863656) (lf 7527091324072197799966) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7583965261) (lf 9002803816279254106120) (lf 7583965261) (lf 7583965261)) (node (lf 2023607) (lf 7010555475006696325162) (lf 2023607) (lf 2023607))) (node (node (lf 1532059) (lf 954873085252239432) (lf 1532059) (lf 1532059)) (node (lf 34638576115755) (lf 837764092583591980) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 107761535320076) (lf 16711885001) (lf 16711885001)) (node (lf 3309861) (lf 127555295051826) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 11879653513) (lf 9150422809263519252496) (lf 11879653513) (lf 11879653513)) (node (lf 125907840344261) (lf 9150449851752004452406) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404841) (lf 107763548586026) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11611021453) (lf 89620801241118) (lf 11611021453) (lf 11611021453)) (node (lf 61026184060943) (lf 7822257240352062128152) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 9150666041026793046100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722499121) (lf 93469494558756) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 801725406134829203) (lf 116561319460910) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7852236851) (lf 7527172388865490616350) (lf 7852236851) (lf 7852236851)) (node (lf 132505178546321) (lf 6051171644292049518604) (lf 132505178546321) (lf 132505178546321)) (node (lf 1999084) (lf 8707709972986590625834) (lf 1999084) (lf 1999084))) (node (node (lf 1288046537603203086) (lf 1080980471888609364) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 846779546229620890) (lf 7084387488397454164012) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520221225040) (lf 130851414065166) (lf 193520221225040) (lf 193520221225040)) (node (lf 3211569) (lf 8781587032269226901566) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110510650499207) (lf 878285499884830736) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 7822347307946563190800) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 7822284280641524072506) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579047833768) (lf 103366038880306) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365063) (lf 1080971123556745246) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695688749) (lf 8855355973274968883224) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062962225558880396) (lf 97865662087176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085498367919587504) (lf 103365099356196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910023) (lf 1080971125167358006) (lf 1677910023) (lf 1677910023)) (node (lf 11437512784544503480342) (lf 7527046293573482151976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118761551593620) (lf 6125057699778824273932) (lf 118761551593620) (lf 118761551593620)) (node (lf 3514795) (lf 97868346441776) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 8855121781696298680336) (lf 1351843) (lf 1351843)) (node (lf 1548461) (lf 7822347323339725979692) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 8781532962685419290638) (lf 1925315) (lf 1925315)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p34776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c89887590ed61da431a913d0ec20fdc3af868b0c3a1aec30480e10e1e0e041a880150036003468f513f9086210289ec733170644c489dc75922731da4374875ea26f05c42c0513582b20d42898cb830b862a742dd8b810b461d841fb8b7b02ca44c4584817d220a44ce81881a0a263170c399876b085a10a41d4512f82fa44125bbc42d067a286c5bb8e7ca1e7064c050c4810b41027e04f80090141199633290f2a25b162c2f14b77860e2dda893c0ef16ed444e1848438a1ef1ccc38d871f224d2e0e87b8b8316fa43e45bd839916f2103c5bb50f7a1ee444c584512b8e6644a6210876aa1ef2e0c5be90f916f606dc38887211702176487b83a51539449e3b490f18d821b0c3044b83885a1ccc8788905120e1d8c3b4868b21de1b0c5c18b76a1ef16940be816503c243dc2b951138e422e0438885d921e206e4889512590f620e2891c7ab03c1107620e819503d92c560c98b14a243070c07d81eaa1f716ac87d511fa01a447621a911b9082446642188008f4716ac0be816503421e843d1887b10f21eac41281e10b9615ca88bc711220544563578762a2274404888c16103a9443e0b881d4a21b108c0ca901ca1e343c43908b80a21716c42f150f18bb243c2884c16f02d20092878d10910f2209438883e307fa2df42d2857302ca2a7480688411086200487881892016100421a50f196fa43c4584510990764032881c5ab0bb2440a883d0430ae5441620381b703c1440e0b290fea203169487fc57321fb410c80650fb8ae6068441288790f4543e6399841b0ed543de41288790f5943d631a8768a1e71ccc32d86090d821da2878c3e3073e2de420584350ff621ec3d59013036e0fdc5bd50ef8e361c7c30450ed90861eca875c74921d321044218870a1cf10d4872c7ab10f61fea5c1cb83067e0c2473e44cf899e175a105c0390415438e2dc857ea1c311742bf50df8b6e069286ec0af20e11f0e03b87c310ea1e0a321c6430c821682858c73f0ed542be10086432161019e10090af072216843218066a15f080411283ab0e6a42ba86dc8710f4f210c3d350d98c3a19e286bc61d0d75435634780af056e09ea850d0a10f71434e05c85d6a1a31a3c13b4857840a215a867c68905d602a4137424b8c76092c851485980be16823fbc8590fed433605482e304dd019e0338226a19702d413c50c98f9a1eda863c2050e160d52406c8371019431610285ef06a9430e27785d6a183091c11450bf89da175a85ec441068542ee2408024a17311242b6845aa16f081400a8354a16b029408c80c4a16716e42d050b180ce08a2857c6430b41412e025904aa15b07240e380248f1f21dc3c750ab8c46424a429c87b10cd1f3e3e7877920d91dce3b980068eeb1dd400347dd90ca214a192c7dd064911ce22784f708e53ff60ff8ffc8f5313ac2eb4781834a1e043d4421583fe188c10a50a98c52429e0ff8214a14b018c2d042c1889e11ca107c1ff008a0b0410750a380c2089a850c8770fbd427e316821183fe084283ac1ff20e941be0ff906e90af056483f477d8efa215a84ec8750f851f1e0ff804d0c5e08523bcc7790f8d146622880630a3218f4244509b8d1a175a191c3230fbb1f0c43a87dca133114c2eb47f5890e00923bbc7df0eee1fd41f650978d1e09e210bc1ff0016085a84ac1bf07b5424e0ff8216a123113c026862f08dd423e0ff862304211f3643a87cca11b113c23980252117132427e5089802a12040bb85c1096d421e82281d88f2720dc3c950858b721602841c79121032194405507f8e160d5a83ec25320f707fc107507983fe013431782128f7721943dd50778d2a02ec13d50758c5a1c2c1ab800d042d41ce05a90718d2609e2837c35106a600342f78216a0db07ec02a82e3043541ae43d87aaa0d303bc61541118c4e1d7a087c10f0026044269ac205037606fc1ab4d2780a218c410d4d1f840a4114012815903a5346668f8d191a4a0b5c6934d1f9a6a347c1698d1a9a6b0b841688d34a0cf06f4832c0bb0bad418e0599061816e175a82fc68b08a613bc30486c909a1417605a868f04f9416e21c905990d621b43ff46818d022c445b3865116c9415e3a6849b10de205642f8814962f0064004862b08e12c5607f904e8d031a0458b864f16291a06329865516e919fe34085eb0cfd415618f83071595414e18582fd17e5414611b822f1a25413e0dc81eaa09b1a4c36544b983860092259c4b90b2a12ca825c44f0af618ac239504983fe18bc10b50478d22175a822c1bb037a0092821c83b208321e4412503f9c7a094c738481f9ace094c6b6477f8efe207a81ec47d098a153428e503b88fa148281cc4c509f140de349827ca06b0ffc0ed5033834a40c63d5887b0f4140be3a08608a05b09d413c81bf0d2a175a1e9c3d3017209ea815c18f038207ca814c61f0ced409e1f28434a04b17d42f5902381c2037c35d50218d4a1ad4304501f8d4e1adc304501d838a07b280dc34906f540662cd8597202f025425a437186920f941b850158b6e1d22809c40b201140460b8900f8366023c1d5500d8b4a17642f1500b837207b2804c18303c113862ed854109c1401e2a590058b62179a801c5db0a8240062d885de815b02b405885d69fff18042f68ffd8092085a7fdc15906a936260fb820a99cb3624018802d19c936266c480291a21) (ReplayFast.packedGroup 6 0x1e048064075a4662abc1f890f317d601d48e685b1033a1e94436883d0bc6179c2ed85250a8a151c2978bed17e628c45bd8beea46716ec5f88aaf24660ea23c0c781108945260be9148a39b05840b291cca47b16fc8d9c66f0eb143ce2df8aaf0b620fc449a893907521cdc9198bf10e4246cc8a1816102ea05b45f685db0bc620f443687a5034206740bc817d00de2c7c51890f32477448401252338b6240340b2883d10da1e940d0817d246548de3289236a1eb1cf487a52398e4a1c7487852378e321d3291acbd12467286c58f523181b205d40e9522f83aa075c0ba816d245548b63509192a457033c012522988fa1682913c53717dd48963f787aca4471154258522183022f42405c69d0fbb1f74405521fa3421d3207fc0fb01fe009290ec1892039486e2af80910366167425b521982fa078290bc7290d7a1da290ad0590865484e0b08580a423162c8f5520f900610ca409c86d102548368ac819ca4131aa4904520b8f4a21b43ff8434a4131a843045207880e101458c520586022efa901c189012206ca793cf27215e16828e6d1b317e11eae43d91ff0f5647345f752018d7e2f028e6d1cd17a21cfc3b58401239e078a8ffc6c523fb1da43b6873f085547ee396874aa3f30f8c8fbc6970ec547d618182191c9547ce32a807308ae126a8f8c0bf09c947be36281030ed2166c8b440dd81ba00928f6c6af17d9118e2be914308c61aea8f5c4390ff61ffc8f4c87b10da1eac43581e10b221d2a3ebc68b23250bd642f87d705e9479e0788beea3cb05848f1c5bb2365478637486baa3bf40248eec4012369476e29f85450a6a2fb45f5877ba07a2fba003c007106e1dea8ecc3d9039241c61019070a3af05f40d051d582c215ca8e9c0ef178147368e68bc0a3a306cc0c683aaa39f03dc5e051cd882a40228e5c47d120d20a62ce81b2900b210c414479d900a1e7240dc87b1035425e18d83191471069e1019096833b069c2c5819c9a3301d468c51c98e6643dc332c7590e1e19928e3c7e30ff547168ab87fea387162c2c4837ea38319542d9807308ee14cc24c51bf908a46f6401843aa3770c04204843090bb217c42e51b98d5e1d7a8b2c5d70ebe459435784d0a36f19443a551b58e661daa839c73f20e645128d9c7210b0146c618d830117951f6e40287daa35f200c21c51ad84320dfa8d5c85f0fad46a610c8bc0a347101c0be919b886a4394882513d860e03bc89e8436a0e710940e2907317092c262db8b08a24f46843a4441f883e42c287dc161033d2e160ca81c503e52e06327849896ff13142eb4b7d82d600925bdc0e1098a1abc27e48418b5e2102584c1a121b61d223abc17d21f50fc61f890b10eae107c1f84a9d884a42c250dc1950852402a3abc757170a2df42d791a316122e0454e817d224e2dec20391052292454c21a84390f5605841f1887b03b61e8441c81a50bc6179c2ed812916fe038450d5127a3462c245c08a9d02fa1d5c5c285af037e0fdc0ea81d702c206843d087a510f621b43d5883d0bc6172c2ed81df16fe03848938a1a9703468c5848b7d23362dec20381b7235216f45c085d9225a409a8d4c1b716fa101c3ab8b850b5e409c3ff9153225a21b42c885d910d62e043a481710e2216028cdc1bf07ee466a8d1c3f1032a468c80551a783c246968728438a34710a41f851a1a08221a28cfc0e102a14676043807b004945f60dc81eb162a03ec09d91090365451e3f287ef90f21fba5bcc4570add2416429837a8fc721ec3f143f1a2fa0ff45bc8e9b0ec21d8c8c78625161224140eb81d5233a175c8618161153a1a348a386bb07e22dea482c905037e06f40dd8b7b04ea39a41dc8e8d0e160d628ced17d07fa466e0ea81610eae2e142d7910f170246662ec900d232f1c6488351958e92214e42987e2905721ec4158592a3271ce439e860887e3106c1f886ed0ed9464634586250d75463e8a7918d8842167c3b5518ba23610e28c4c3f707b5461e0b885bd0b0146160b091838bb21c648804803900a200a420d00d1082210c43891818e321d228bfc307087145f63ab83aa903b217c40e517b81c245e6357855d09f945de03881a4a2eb1cb480d43f188360fc42225073a0e60f7280ec427203945ce327874aa2e302fc096441d837210722efc5ad0a8a177a8b7c0ad004945b601e807b208a44248b5c0cf03ad45a62ab8520a2cf0fc43b051658d421d7a8b1c5ad0a8e178220cc419203944b63fd880110f6210c3d58841225a07828b0d10b02fa21140f087b5900a1ed28afc3fd0ec145761b48ef48fcf21b43f3515b8342456641e915790da1e9239ac7350e6218228aac3f70ec1439e87381e0a2a71fec400887b10861eac42081e122a3172c2f1512986be21ec3f1837a97071314483c6c50a351d5e4838b7d21f22dec3998b83074a0e6454e8b790eae1d642dd8b8102ca451c8948b08a28f06048a947579706241c5be83a5153a1d5c8a3839916f2060487c8b7b22a22c248a9c4112291451e0b08165228d4546483912b16f9448e0db85e1107221ec0be84132245453e210900aa29b07848a5c5e1224b44943d551498b6206dc899d13303c1446628986ca8f671ecc88c8436a28f16045c05145884e1dc28a1c45d0af945060708551098a13ea89ec80121da078a898c06b03492dde0ca900a920f2ddc3998b83120a)) (q (ReplayFast.packedGroup 6 0x126422a858f0b1a067c3a2816125014a7634b86e2a19b17643578aaf0b621934518853717de131427c85e31076410486652138e22484a28bd0470a2e134294dc47d0a39380e35f80f31c052f0623a847d17814a5e26484faa12f06040d24bc1a4ea2fba5bdc04108d920de5188bc1068220dc69c4191832e0642326c64d16f62fb429c8beb0a4a01d404992970ce614a45f78aaf0b6212cc22a92410b722fc45f685db0bc620ec8209096a53341ac41c85e296f7193494c8beb0a5e2fbc94b852516f54a6603a92970672193429286730d5e1c1a821d0430add1186070914103a6118482252978c9a2fcc8ed853517de14fc5f684c50a8a2fac08089351272450423090450bad4a5681881dea51b024c9465293a0d60792946c5bf0cea4902925c5d9232d143e28785d6a4772c5409b80cf01b2492a91ac571208220ec2f05221a46a0682860c1b903a51dfe3bf8860a11b03640ed464d955e43049108839103619340bc858f030205f45e88b1f08521cfc0f880ed02062fbc91d87708c9b2abc86085b1244220f48ab81a1155e48d40b0864d126a24e43ba8bf1211a2c7c58a81b92462074c09b80cf249549f60c78024a11b0584557864d2182488441c881b20d642345f685db251e49f2860cbf52526430291dc6bd0a1943068608aaf0b62174c91d8bf0a11b156c2a8908ca1832abc2d880750ba60e748d88bf117a21e840c0906b251a4302949cbf502c21dd48f18bf0a183491c860528d836a06fc0dc8bdf163e10440f0528ba08a15fc2c09247250718ac2375273885207b270cd1a10add35d6262851a8c9b49cc70c8d7524e62fd403a8115045a3404132825904be024c7538e3f1ce62fac32680350c9e42866c490a1064d49d625e85089aeb49cc6ba8e19a4ea2c7c9458bf1126a24e470c8b1502ea05b401283ad032a448293acaaf0b6205f493a81a09aeb4a2c5f89273126a24e40b08d75163e06e458a923103a6033c1d68025032a057c1c081ec9aeb00ac0b0806b022a01d4116928f17be4a342ed8bed01c235d40a880cd04a609843c88e3f25063a9a948c6111b114a3e0df83f703a94a3693d8aaea51749cc5fa87750bb22abc2d89197a32e1782883d1070bc14a260c7815ea50f18fc1155285a08e1b2a941c6110f763622939caaf0b62174c5f891e3247749cc91d45d3955e16c42ec81650bc245648d843bd877a174a24ac4950e894996419926524de1154940c7110b0942365f5908d17dd1e7e3b9879ea4ff05f4928527d97be49ee43a8bc0a4f31a4c13d5277a4e60692824c04d209149d65578bf50b6e49ce8ab926ca4e343a42f344958b1a1252937c64f0e9949b641e85e6a4d741ac934c8390bcd499e0df9188a4cb204c419864f092a16343a552218b6e179a90dc6c50ed147fe91c8768a3e712f428351cd8e3215ca8e5c6470e9946c603a8aaf073a4882891c04b08dd440633a84b2a1a31c842be50c1955e2fb42ed9001107a455c2d890c0a19b115484b50c18b762abc8e681a0a11b11dc846509782ca15c2846d1cf24891dd60b28aae82c700ac0b180770eea1e12844c47d095d417e01e80410afd414e02e85a08b071c440b0858283230644012505180964232808c5bd202140b68f791fe816302c482f4d278012422243dc203205921e62e0921a90ef169c8f948758b62448a436c5d9220121ae2a991ca90cb0c3484b485f861a46c2105c61b0415214610190d0909307e4866484784024302421c23520a120de1839052906b08e4693421b83f2086a137c1fb04dd1166224845888b7112422d4811908620423c3c8650f0d1dd643b8774901321dc40447b990ee1ee23cdc85f0f3520b6436882c8f9721b43e5483390da21aa3f0c86d0fc120be43c882e903321e440c45d390f6174a3f6c87b0fd91f5643d87d48ff31fe4428480f8ff2203a23dc83708f51e5641b87948f1320dc3c445e990ea17a23b9c8750ee517a642385e8906321242f445d39066174a417c8350ba5164e4178592905b20b42c948119062164a23dc81108f508760fc821ca4c71c2c0ad838506a9450e2dc9142a4c306e40c481eca4071cb480a51358b82480a86ec2052269433e0fd90cea197080c86550a38402428a83fc20321b94176101905ca09b081483f50378c7e41327fdc203206d11ae227846a88e3113c23843d384060f4a109c1ff042508a61008228845708041154275840609d2113c201044d089610082248447080411144d188a61342236c44f08d911be227846e89131144244427d840609f213bc20304ed09ee101827a84f3080c13c4357840a0d5a1acc20506b10d56102835486a308141a84353840a0d4a5c2c2051ff5108e2118b84a4bf1ce438750d584064352125c201049541de1019076a4bb0364067925b804a442492cc18703653b2e2e18647047208fc12084b3096e41e4240847f1dc63b2c1cf90c0a4af0244070833f02a147ce29e91f2a4ab03840eb5253817e04c2910d221034149460b281a0a46b05f40c09234a49f11fc2d0524d962a033c099924b804a49260c7904e80eb01d41d8524781c2074a91dc935127205840ba816d034205e40be8b1f162a48ea922c1df2487173c284524188fa155425b4825907621e4412856f0e221d6291fc01502ed48ce0c090f38b6206948ac90009707149429c852f17da2e0c5f747a58b62) (q (ReplayFast.packedGroup 6 0x209640e883e899f001c5f885d90b4a0fc441b882502c205bc83d8d570a4a133c7f7d19717e9133e292800702c217042ec85a5126a24e433784cf096a115491a4f278b1e1422267c16f0b36120423f923d2212411426790ee9aaf058400385c117e217642d28ecb17ea1c642b9904110d2472c6ab4f0f8a5247ca6abcbed000e170425b84b308fa412c5f785291aae3c3c11f8fee9d9719bc25b84b30b36412c91e482597e216942ec883717da001c2e081b303122c7c412855f068a28c241bcbf1000e24d449c86af0ab220dc0b08bc10c8e19bc5fa8719243e15ca5e0c1690966349c22f905101ae442241bc559104b17040d9859d096e19bc8e843458a8216942ec85e11072206c41d881920d60d142a98bef097a03c4284858f03be06d40db8bdf07ee076405f91f709c90d162a085a50bb2178441c881b104a20ec00385c109620d1422a92b517e90d1600385c10bb216943378345096e178423e9226904b11f48f38bc0868b001c2e0866f096e12cc2cd8455104901b65f980070b822fc42ec85a500da28c42a5834517ea178438a8839107a41ac419928f17be20dc0d98095246e0fc241bc007031a06245e88b1f0eeb1044398c1b720110d165f9806d1462152c003893512721cc441b808d012a020c82283f1068a0c743ba8b1f031207ac7658565020a442407581d29d9724d449c9045000e3c9c49bd06122111dd60368775146120de3988bf300da28c42a580070b8224d449c8775163e06e40c481eb03660e9c0b7907b106e1594082810722111dd65f9854b0bb216942f0883920d61dd2398cbf300da28c42a580070b8224d449c8937163e06e40c481eb1d96015c046809507e20d1418e90cd094206b41cf928f03a6035c012815f0b421cc41a950cd800e24d449c8f2722123e6e26485d69e4f001c1cf928f1c4e2f445ef907b06923b8c7be836d06a61c6c7cd4ecb800e01b449b8b1f031206e40f580ed17e628c42a585c103660e9c0b0816f07e241ec18e88370a9a2fbc90085d90b4a178441c883b107e206c820885d0a1a15c43728475255920de5f98a31000e0e9c1f8831d068a0e7c2e08935106e3b8c76582311f2a1d44793493797e628c42a585d90b4a178441c906b126d42260c5925a955f11549594775a3a61dd249bca310ef61dd2499c5cf03bd1dd68da840103c607940db818317be2a745e8407588fa1592036cbf3000e17042ec85a5012201d40368bf50bc220e43f1871503664a3c89a8179031a2f7c58f8bd10e2f10448ba47158b4a0584925464d831245f2036c06d000e2fcc03a85c10bb216942f08839107641ac820864d02c215cc0cfc711033d19360038091073e2f442e08935127206cc947913502f2062c5ef8b1f074e497420881b703ce13860768461867e051a0cfc7330ebe1d643b4861d02f71a2c35d406d80da001a03ac007126a24e429a91db0a7e2fbc5f6810101fa4424230406d8ab60e9c92b400782f6001c3268a31155e24d449c819f00da165c2dc8beb0a8e01d40dc81bf163e2f7c3b4927b2472176c8f6875e80eb19345188aaf033e01b42dc8beb0a8e05ec49c8935000e165c038876924721b143af91650dd6004c00580991a0101b6270819f155e05ec0038935127201d403681b9037e2c7c5ef927b0bb62fb4357875f24721da434cc73f075901d63268a3100ea14942a385410a6e2fac5f68bef0ce61174844406d955e1934518806d17d601c40cf817b000e24d449c85d70ba605840ce9157107a40042ed8bed0d5e4a8a2e9c5d70afe074c02384ed255101b60bd800700ea19cc557819f0c9a24d449c806d02c2174c5f685db0bc220f48ab92208ba71abc2ac914324721bf2036d0e100d913860cf817b000e01d433887210b761ccc3ac419f97e21934518817b000e067c2928541219a2fb20cfc7750bb205ec2f0883b107a41042b991b102ff1c645fa417b8b622aba060d1270ae5001e5f992cf0c9a28c455785d3033e2fd42f3883d1066204c8ab800717d601c494040078c9a28c45578bf3259e174c0cf8bf50bce20f48ab8833107241ac49b893325722fb496385e7107a20cc8ab92b90b72175c25d80070e224ac40b0806da1c6074c23292a8800f176c2f3883d22ae20cc41d88190b0215f40b08455256206840ce84e109be1c5c38a859102f605fc03680c10d321d2c003864910614ae62dc92b8833f19345188aaf259e478c390816125922fac038926d1026455c0cf52c9955e01d48a1839d17da2f442ed818122b617822e9c5d317e14b1e0da81b9163e05f496345d397e6174c5578bf3259e4b222e9d2cf0ba54b46023846ea59f19342a58a30a59b041c82752a588aa05842bf4497a54a125a965c73f08521dc2964d2b717e94b1e8e981de8cd719d4335846ea3632abc2d5915723614b160df83f725754b0e0789244a583109c3b552bf8ed61da420086bd03ca142c95ec81d0f61028602f80a0a5771d8c3b085d70c4a1a3435d52b9a1c2450c0b0871125614ade2d8816524954ad682092b38e3215ba958c1a1255f16443a452ad88aa191c25a52ab898e1822954c0ad01d51dee07680f10ef54a5e06b9296a54f02d483850dba12e436c9015223a44615ba952c58f03494a8e3af84c70e4a48e4950d1930ed14a063279280833f16ec8f1872102c215f40cf8455253f163c24b52818936) (ReplayFast.packedGroup 6 0xd7c8ae52ff8c524bfa97cc3a102ee0e5496d90dd07464be297fc2c321254be61fe876303761d843128727002a17dc11592f903ad4bf62ec80c0a5f706048ba52f9a1aa110474d8e691cfa3a3472b828307720b445df82c325ef0d6c72352f5a2b6400a970c18103413a6674c92e11d154b6e1d083a325b54bce0bb804303ad4bc638c85dd01814bbe22b8570a5db1d24975d0e90bc14ba62db883322ae1d2c2c881a0a5cf1c2c5c252e5801609e2971c76325ba0f7a970c35b1c894b7e73f83631c754b7615b81a6a5b706fc1f781d7008605dc0ac92db0ec60adc1ef52db837e0fbc0eb804302ee056400d92db07be09e42fe868f0e4e1d7a96dc3ef037e17b413c83dea5b3060458452d789223a92674cd5d19d2048c6ec52d588fa154c25b52d38a961792967c40b03064b268a98434a58f11940ba90e297831abc5e052b9a24a48b295ac06f03394ace35784f8a55b455c41e900ca54716fc33784aea53f02d4012528b8c3a1d9a940d2bd0a1949ee3888833240549b60578278a4af0dec3f187a0a49b457c1fe87630c4a06fc20d876d07ba1dac34582032132464a91bc45509f548ce422879d025d48b62ec85e0a44f4494806522181de2efa90fc415240303bc0f251ed8822479e0db883920d640228efc695017609e28edc41303c519b602290928cc7198c33686088faf457c1fe87630c4a1dac3eb876ca3a71c448af51cb8c4a1c9a82bc831101a1162793c00b01ae421a5fad08308b124ce07889330a152fce078812a97db01bc91947c1901e1f025f5cf930ada38a25efc6c90d8e18225e8c5810afa1d7c0b98b838c4e11ba437c7690ed61af4200886f0a19070e0e1810503d528c624485a092731afc371493590661d2a437c8210f6a078a408c81110e1126e79381de80db18ac235400780da001c2de81710b021c442bf8455251e2f7c5f68beb127224d45f98a31074e2fd42d7839b09362f44433886f0e5a0d243f1881524721da43b6859f0b3610040d98b8306f601ac94f4a31800e01b42de893512720fc40b891e30afe16045fa91d108aa1c442d7806b20be474c5f591cb0caa28c42a39056a3a701b400385bd02e2478c8e8905f126a24e487080910106411495481d2a39f44fc2f151cb82e216f403d928aa3631abc354846e97db01b4003817100da478c5fa85af000e16f42c0871117e624d449c90e117da176c91c85e30ed220f439488330e912fce003806d02e22fca24dc49b000d45f623e851a97e7001c0368bf30b7a478c2bf858117ea115438885af22fa2fac2a2864f227649b28d4c081232f062c0d9517d97e601b48f18bf50b5e001c2de85810e2243845f6853f0bb6178441e883322fa0fc424dc7490e5a126a8bec6510e9944ee41988130929449e354922ca19b165c2cf81b2a1171abc2ae8706a0a3011c23650398baa13f25f8c47723e52fbe2ec85a50a72115c91a47cb820200920cfc04b08e105fe0709141098a11c431384fc80db01b45f58bf10bb216943e58bed0a72115c2f0883b208215bc0bf8bf100da2fac3e58bed08ae17642d285390bc220ec820856f0e22067c00385c30e6644ea3e5c19f00da2fac35787cb0a4a151c2978a3117de131407084fc9d97018411547cb833e01b45f58bf10bb216942f0883d10663b2c81c87cb17e940e649a89391fdf43dc8dc4ecb833e1c448dc4d57a08a07525e0c54f20712c7e21287708f97001c3a687490caa1cb41f8849b87362f420cfcbf100da2fac5f9819f17ea17642ef883d1066169438c926e833f01b45f58bf317e2067c3e58a31000e16945f985d90bbe20fc42e88450f3a20f4409854509360e9c1f847cb82c2001c49a89390f962c7c41bc18922422c5488447cb97e216942ec85df107641042b8845717da115441c881b0a8a45045f7847709c2473c28644e18d7a090e3998768833f2fcc5f885d90bbe20f43e5883920d6001c2e1839f17a2067c51884e1163e06240d983a700d60fc4329831d2352090a270c007073e2f448ef81b7251e2f7a0cfc0070b8624d449c819f163e06240d9808700f6411492681d2833f001c5f98bf10bb2177c41d9041107241ac2e185a509c22fb422b819f0add1386003839f17a2060c49a8939248e038494781b5037a06ec5ef919d0822079c1d384e08e1f0d3c387449b80e6194c18e849b093204bc372845708ea11dc07686bd17da2fbc3bdc4c50a45133e31782c0868b1cb4420406d80da2fc42ec85a5000e24d449c834500d602340488095010628c441b8bf50ef6058488487190ae6410441d84cf0f571abc2ac80d721151dee49a8939208a28c400381d3251e1dec5f680eb0a8202ac5578bdf0bb2169458f81b70bc21eac41c477b926a24e482281d317ea001c06b8025030e057c1d5838124c21dea41bc007011a020c04a8091035a001c1cf8939126a170482281d3251e20dc075801b06a24722557c189209d20de33786af0ab20cf4383477b963e28c435785590ef620dc29b8bef207a131427e80d7021120de2ec85a50bc220ec42290410f3a04ac05f8aaf0a01133e5f685410bc10d165f885d90b4a001c2678673068a058441b8525074e3fba41bc939126a001c267867317e20d1441b8bed0b823b2c25b8bf508fa2fbc2948714906f1abc2ac8bc0868b001c2e081b310f216740c48a31096e2c7c2ac834517d9)))) (q (q (ReplayFast.packedGroup 6 0x4461a383fd0eda1d8c088930b055a47649cf4111883e46d43b5859707fa211c8e5834707b23b5c3eb801d002e463c08887630e7a36d43588ef7130225a4444897d11c6111419481091296436448680ef082619446fc4ef787fa1d8c20f8847068e0f648da876b0b2e472c76b87d71b6a1ac48c7873d06924efc4738445133a0804194894f21b2244410c84150ca23cd276bc44f0afe05c422283af065224c41a4892c9b6b24ac1a4892e82230ff40888d9d865e1112088c76b0eda0ff43b1868b0b2e46d48e581110ec21cf42cd8d9c908f0ff43b5873d0b36165c3b691b504fe472c3b1876102221a2c4238d9d888a1bb435d86cb0aa2131428e813509f615ec0ed48478ed61db41fe884704fe0d1c8ec87630b2e46d48e5811127521a2c9cb93b7277236746da8f610eda0ff43b1868b040609ec00f87d69b3b09fc1da83b91dae0a849cf8d9c9daf09fc9cf8ed6908f09fc3b6876b07fa0d1c8ec87632752107c77b87d7040225a4423835b1e01211e1a3827f23b2107c77b87d712d21db43b583fd0ec6165c8da91cb02224ea43459397276e4ee41019317002e1cf442390299b760a2c7b04ef7868e09fc8ec83fd0eda1dac3b18597236a472c08893a90d164e5c9db9115277e4ee43b093b10e7a114c22784fb277a1b2c2a69029131a193c7ec48479dee211c1ba8ec8a77b0ff43b5827f0eda1d8c345834723b2007c13d93a906b64ef41478e34a77f26644cd87d6a77b09fc3b6876b07fa0d1c8ec87630b2e46d48e5811127521a2c9cb93b72772107c9dd8171088a0ebc17b8d6f06b6207a9ddc3fd03b54ee61fe8763236a472c3b5859709ee430c0e5857ea76f1a2c13f86bb0dda4e7c9549316a76b4a2c33c4fc78512359a6dac27f077e36d4149828b1f8e4ea477b53b3854a3b529d8d1b5083e4ec44c089830fad4ec61a3827f23b246d41a4899d133e1f5a9d7c04520f54eb673f83aea3b30ff43b691d907b54eae1a48be8a4f302bc93c53a98d1618a49cb909282231c94088857ca74f07fc1018ede9ef709ac7bd4e3186c638c29d2ceeb1b220a7c78b53a384d639a29d0d2eb0e954e7e34982769e033c041ba8ecea73b08e47624f7b85f23b42779c25520f51f960db871708221f926d8cf7b1de60a341458db09de73bcc1498d849ef73d5476982a51b313cbe1358e5a85a73cbc16982e11e413cbe7bd82d11e5d4e6e3148ffca73318a41085397801e00448c947e58fca1fbc1e04ecb8c7e3b2a9cad3950a82152c57f539593fe14fc4fc53938b5e178a9c8d1ff0ec54e3e35487250ebd4e36285938b8b8e17829c4c16126c94b5633992d4a70f176c2f053858bb64e0e29f85e0a70304746f1537f8b62151c03885e722b2425a9bec84f0cad4dee10081ff04cd4de63239342a6ef0124026857ea6eb17e42ff86caa6e717b436553718112099c0228150a69f153c9a752d9a47247fc38152718ec647fc3b052139066455c90950e18b5e1514938917286fb16e48a190e10e22058496c41fd83f207f41be536f90ba1b8a9b6c5b703414dae0df81d6a42716dc901921303414b6639692d8a6d3407c3b15367899a00929b2c5b921c148be58a922ea6c71a3426853618b7212da9afc2790d261a3c3814e5385b2394a9aec043008e15fa9adc17521194d660dc81d681ff4cf407f51ffa24e47fa25cd045245d03fe07f933d03e207bc0c984b8a6af402c99e81b90b32064c0f781d30afe02ac0238024a6ab06f40dd9353811201f401252ff808a4bfa9a8c0ab0219467e2ad919ea69f1b14262851b0b361da2418c6c50e09014e25e84bf105620c4029847aa69b17bc1a9534b8126053a07dc0fb1ff54d263398704a68f0ee472c5051829e051c279855f20a14d160e281eea68716642ce84b4a44f489c804531f890a040428e530d8bfa1c9a97cc093263d4b6e06f90349cff4b6c1ca92f92619385e73f8e1706c20d7471d4e7f9c2a39fc1b38e38a5f310f494781d503b606ec981835125f14c361d1930ca607011498150ff8bb243fa915c0d924551f063e08458a683157c0a8528983824a2299fc41103061c5c0db87eb21da079a99ec18f20154cee1fe933983720752875d0eb0bc54cde35c8762a66b195c03b8789109d4cce2898564a66312f4285532f8d621d8a994c71726521dd2894d1290f4149f60c9927c902320443a5532d8c9e3ada38bc1830e2d4cae0dd84d10bad4ca687687eaa5034a040f3532783760752992c1bf07de075270bce1706b63832991c0df059d4c86162905d059d4c7e339855f09654c7606f9092a62f4c5c98f931d1e7a0a846cb531f85020a5c14a8d9aa63b0a241458da4a62f4c5c7708d83051e3b4298bd3171b020a6c76a531b85020a6414a8f5ea6330a241468f88a62f0a141418d86a62b05540cc53138bee1c9a91fc009247d4c46024930f8c5a424a96dc3a325b64c361fe91cba2be1dac3b1870923954c2e1fe84448eaf17643ab52ada55a0682984c6b1058d44ce0be9132a60f012c16046398bba15ca31bc6390c6e1682982c5d90ae54c0e97f8762a34346842b9528b8c3e4a2a97cce8d25ee3a6a96dc44107fa4b6c1d1839525f20024005803d0086012c02481d70baa1d843b186250e4e17dc2fe8709045609f43b48267058a1ba435d86cb20524c062a684fa9d33457474c52df8d5e1ac4075515da5be) (ReplayFast.packedGroup 6 0x4aee0e592baa6470cbc991540d8bf217c433e8d210cf1502e05f81daa81316ec2be5407895e12c40498678a80b156c9f45403889e114c07084fea8033fac7ca86d31fd9492e2d7924aa20f156c27d502384aa084a772c5ff0be2408a766c5db220d34862af93e89087343477288431d9a08ec69053ff889e11442e084b4a7fb11443aa874f0b4143ce03790f2a7f715749594207840e4ea4151939687af0f5c2eb50178b82113c2288673202d4fe622893db8e7e4f6a9fbc45327eb06fc2eb53f38a9e4aca9f8c52525464acc9f7d3ef0a5214e44de53ef939214bc4dc52b3889e114c95942d38b7a0b4a9f6c45327d706e42eb53e9889e114404885c109614f9e2ab8f28a7cb113c22986af09fd3ca62298451120d3b966868d3b1dca08c479452a3889e114495153e384ae4f129f0c5bb0afd4f7e97f8e16a7bb170c228873727b706342d04847908e07829ecc0f11bb54f5e17f8f46a7ab03f4266851ca4a7494c84353d18af611c21e1c72122a90f061e185d107812f1e9e88bc701de28d29e8c0f727a14f4e07b81e2a7a303c451551618b9217448b04473808e189c23953cf84ea09dc00593c8a5bb081410183de906b02bc96e41f983f220d29e6d15308714f2e101827b0bfe009279ac0451e694f262f68212a78f02bc13a53c58c46011410953c3a37e40329e0c05b02914efe0db9218a77b188c12e93b3807e084a128c25127654ee603b93b78f121efa9dac5f50d754ece31d93b180b608a29cec63f04494dbe06f81d6a617018411146838d061a72916c05b044d478602d8222a397045c06243bd891615821ddc3bb077945362d68ca2a2331efc3c980c4a033014480c50db8bda09f2124c24900b6434631f8226a193014410e5029822a043a80cc63304353ede055810a9f6b02d47fd4faf8bca179c2e38fae9f6720e47d64faf8b0e14227d6c5a524593d8e10d87f98cae1f263fc87c89ebb18fc8514f55a19209ba7a9c0b506f30184089437786f216441bb40c78066116484180c69e9f00b46c44f3b8d1e0ab48654f318d1618fc37591189e5b037c0ed4f1b81e214dc93581e29de311dc29785089ddf0fdc9b54eed8d7e14d42854ed3939a272c0124eb99d7233042978cd2997b14fc29a854519793ae62948539198d2fce2dd90d08a5b14b45f94eb38c3a18943ac4daf8b5a14bc2f0415782ae02cc0124dad8b5a179a6cec5870b1e45326c2c0e903b1350e2de808702e606ca3ebc1710b7a15fc2c0862b2462074c92380cf08de024484481b28957369477082a51f110cc613b827d015e0b3a194c0410c4212ac23741f59d7239e436e8eb282230ff43b181f50fae113c1fe876b0b2e46d408891cb05a705c42bf4111822207d43eb85ff0be21db48da841f26161bb435d8329075d04460fa87d70bfe007c35c82790d7207d43eb80110be2424c35c93b907fa07d43eb876b0046044439c841f05a60cc46c242d78b5e0b5c2f3494590ba20fa169c1f50fae1dac0118739083e0b4c198d24d06b10b5e9b7883e85a707d43eb811107fa0f644988f571f620edc7dc41f582220ff410281ff040607d4169894505ae36146d642d7801e007407584f70ec50b4e08891b505ae0b4c6ce896485af0b5c1fe876b0e7a46d41948331276a350a6cec20307fa08141ec8111083e0b4c8c7894f12964ca446f42d787fa3672169c203040208141698f4f1e360b5c79d41f587fa07d46ce89459b5a249c10183fd040a18040ff85f3022236143b180e10d75249e1fe833b088907d61fe876b0e7a1db48da894503ea3d8c3b141f5928a080c1fe820507b218040ff81f50be604443b5873d0eda46d41168ed31dda361449789271dde3ecc7d68daf0072186c10587bf101a3bc449e84dd23c23d52778c4d3222a116424586769ddb003c00e93b901d536b610281111f72249e1fe8203040a0f64497841f1256103c493494584060ff410283d903fe04446a18dad1da625147788faf1f6a3d4c14483b7125d3b4e1fe8329088936b61fe83370889251630085f307fa251435d8762928b350c10181ff040a04441fe876b0b36165c8da841f0ec21c449dc8d85128e24ac4a2864f127612d480c806b115e16bc86d4d4387fa0444101820507b207fc1008dad1a863b4c7768eef1d8e0b847db894e9b5b080c1fe820507b2107c48689111b5a08140888fb89b5b103c4844d439e62003c1008205002e08cc6a18f2d012e06b46d64f31840608141ec82011e623ebc7da8f53076e0b844a74d1b8c4e18ac3b34d0d9a1a08f411b82411a153436686823f0466346a7a2cf451eba3e2a686d39d1a193d7677582a11b553d167a28eff052e36ea7a2c2950536364276dcedb1eba3bec1408f869db73d1414182951db53d1677282891e8936b61b38e209b331ad43b14d439a8608fc1198d1c9a873cc41188d429b0b36146d68f4d054236626d6c289051636b26c2ced31dda0a3c6c24fc79f8e3b7c6d182a11ec13f1e814828f1f8d40a68148efea7534ea49d88d9b051a361a9d8c29327654ea66dc8efd05163d7a9cbd397051e0a8476e53979b420a246c64fb79dde0edc7694f559f6e0edc7aa52b985263f4a8ecc13502861472883c5af0a7e4bb27b1c6e921b13cd631482129e030ee47b14ef79dae270c29f89b89daf151429c89ce9bf3169488348898f3a2112423c5a52571)) (q (ReplayFast.packedGroup 6 0x528e15587caa943413470b549f8c4a189c2c2549d8322411406781d2a937120425b54998e761822a4bc529270d52561ef88351ddd524e411906b03cd52463149092a91f431c97147cb815e03aa07ec0fd0f95523613883dca91718b4853546ba10a51aaa44cf611e960a5476f537d8e5a16bc3a4444b88964df2a43c5db0bc53cb61fc8f2c8f4f16bc2ed87a6a907104c9df547f86ce391a991c3f9264551760c89228a5d71c6431c52c38e221d82898c1df01da44c40a7522f8a8214a453f52018d8a1da48938762a0d305f49004193a0d2064c8a789b1136648bc0b08171106e32dca418a68a45f16bc2ed9261031206e42698743245e178441e88330852317439691810e9a509c65b522f8a721504652913514d1453e0c4914ea1d720dc89a4193a0d2064c3a183ad143641a24ebc5291965064e0c991d313ae4b0c1fe872d0b5e06e4875874910e244fc9c385390a8227044e1922f14e543ae2d785db21d54b0e99d89d7083a25f44bf8c7302ea0ff49ac8421034543ae5828ccb240614e497549d7883a15ac99d816117de51fc63347a78e32410a0c9d1d30325068e0dc945d2015064e2d785db0372134c3a190eb26760584961872d0e9221c489f87a7270e14942a0852903462c541fe93590086033c0c994070972275c081842103dd064e4ee89df19b6064ca42c103209d068e29281610b5e2a149ca8a810b7206040d1847d00d612c4825915ea8bb07bc0558192a587107456a913b8b5e178c41e883322ae4ac2875c1b90ad60ff49798421267941a6a2e8b5b290a43ac834913b0e22522ca2e948516b643ac8348719227716bc2ed8ca50a72178441e9043196e44ec1695069a90a51745ad90eb031a16bc2ed87430b8241a40b8913724a61c4453485410bc620e441e906b103620cc3a487290b22163491492c3196541a6a2e8cb70e325214a2e8b5b21d616bc2ed87430bc620e441d883d108a41ac82088330f3a18e42b7816108aa1d243a385910c8e41a4929c39b286541a62e084d314d2150403a806b011a020c04a8bad24a632040db906903bd494e4d889b314d20fdc9298303185501d625a8075096543ae62e90eb194a521c38894892917461c65b548998ba43ac65285af17de0584a4454878b5e176ca4350eb8b8243ac38891370e3232daa44c5db0bc620e48358775251e3202875c72d21d544ee22a913b0caa0e6c5d654878a72178441e883328f943ae2d785db21d55216a2e85af16b62bb4a308839107a41ac8ab91d702c22d6c576928f19024efc2098c2aa907150492554818c4e4c1aa3fc72d0b5e4bc4665547d8e5a1d22821c53908ae410c2f0547b88fa48a49ea8190a8f32b2c2099464a8ef41941ee547580b608aaa35d0910b095176a35945ca8e750a492e54718a824e1aa37c53914e551ae20f946b1686176c2d7872d0bc620f441988410e922dcca36c711230d51ae2ed85af0bc620e441e906b106649348af81110e2210043a485910e5a07840db8c50a8cf03bc0f1545da8ba176c54d9467083e2d0aa34c4812859519e2db85e324f749ec41e546584d60f1aa31c161251d517e3b284638b72118a93dd27b22bd517620f924d28ba457c08887110802517ca30c5db2215517e41c883d20d620cc9df920318a15176570932915a9516e5c290c70bde17f435d8764a8b34564885545782e24224a2ad05f0365514e0df80df07e6075aa28c309062a2aa2a27c6bf26614696077840d234a0792908c1b7080e4844a21544d90ca0c4c1f8544ba57a1422a24c31b062a0fc28e3c439238e0dea8d1c3e52345511e1f58313087551161f391a2a88706dc20391a6a88305b40ba8024a063101c0be93bf2062437a979d2f303a950fe77393191e8d50f60de80d503ad50ee22885a0a657006c99554398d361b8a9bdc5f30bf619dc9bd40db8bb6177a068c0d101b6009292cc5bd02d64962844c2d30b7a4a0c89b45998b324222a1bc4850ac1403e2cb859f0e7e403a0afc18702bd50d60c58068a867170404891d0a8634e64108862d0ebd02f60de84cd017920a62ca8828a85f1204034540d812250349ff542d896e12c4a15c6210581509e2de9426a447015c01d809aa30317040d9809507553f5e7b88fbd07723f5a3a6c5a9230116762d4871925e21d240b08869036641042ce92228e8f1d1c2c4874c9c3317742d4864f08ae38643a651958e5a465438b4d4385a644dc6a19282a6f311549bc48e591c6239401254298316020c0d9542785a605c489b862b03a64d74237530d8bda4c3294dc555253550961ff8760a8470f9c18a8432a697157c9a5542186260f9c21953718bba4bba0c9c19302aa009298ec6510c9e2a92937c6730126157c97c826702a24dc4317931c8fcb0d243f251738b5a45ca89ec5ad24dd3ae6206913c997b32f475c4df98bb237e298cc2812631487e0c1921ea83f16dc8fd447b8b6e425a225c44b08f54f4631593d09de700fc7795273816a09d2105c19524e507de0fb820aa83b0ab442853678e1a17f42fb86cb0ee148d62d285d9246910660c484188a43148428f848526cd506e2ef8545107e217437354198e7243c43b654178bae145e05b8516a82b017424f84889de312f4778541388a2170c39985a0a81f0cbca075411880a100c4a6536f87fe4dbaa07c3f901be0b2aa03c44f08a217e42f885b9280d) (q (ReplayFast.packedGroup 6 0x2bdc4618adb1dde514c1fb80e115622bc41f583150a7e39b40a18e929187230c46281b7080e0f94aaf90e70ff61ffc400912d0b2241ac419913f0bb61d2c0f185e715e24c7407685250a6a03845798149098a4d542eb4c2f8b5e2414ade928f1dde058407091d722ae1ffc41e94611982475461755bdab7a05f43d7906b22ae1fec41c91d7034a51842f3816100d61494ae080e103b605441f182f7087557068d18c84ab7b05f48828c8b2b82442c2e595bd2431570641e884522ae200c8eb816125b6542c5f051d5881a444a482c5af120a17648068839107620f4835904122ae49fcae0871923aa4a3aae0cadb036e101c0f1902d2b7f2b0c07b8af2920b16bcadf8af5234624146448a9d18c956feae095bf234614942f3883d108a455c40191d702c24b6c9478be12a12305aae0c8c5118657049c88adaab83548c0db84072abe1c4489685db23722bc2adfd1a32b7e4a3c77781bf07ee058407092dd23ae455c41e946113724e42adfd5bf0d5e45ec07091b90baa1404923923127a156fe642902d1d5e14a4643513182fa44c2adec40d182d56ee1828c28ab731cfc2128771072640dc1f055b7831a515aadac061045146b60c1841523591dfe23b80f70efd56ce91f81128eff1afc3bf55b190421ed40ef55af84ca09840a844cb8996146aa6cc59b0b2e19cca6c55ad8aaa2ba4ad5d4e5158156a629480f72661569e32786551759325ead385450a5e325aad3cc870a6a322aad1c1bf2b4556862978cd0a46f023cad04805a27e20142f0856f0a4a48daad2c0df06650f4e34783d2ab470fbc92a55a186720542a3cc1b728f22ae2acfc5d503ad56763e384feab371754822846909f540ce0be903303bd21660318858ab2b261c4c48c7b173a56546405225a44a0f1a8d3c40b0306469a9e4c045015e0ac49e48278ab33151c0985597881a3022acac55d2b19564e2338584ab2310ac750558f898a154427e544d82c24ba2432c865289a5124514558d81c20ce4923935502a147168e2843aab1702b426855898f6607825f8c52717e1415682a89ef061227faac3c6550e8d561622e82d2ab070fccab851978fae16f40b882d3037a06ec2348025233a465aac0c45d0b7242ec03f84b0aaff48543a3557d88ba4d94abdd29721d955e60718150aaef44b41848436a9ab05c416984ed03a5454612c820ea1db4b1ca6a94408fd71cb40c1837b0fd644fc8769150aaeb10d43ff950f22a555cea3e886710e241ac89f9151a2a2404aab8c0e903ad55be35980e909f94bb62d792ecaadb1c64a93556b8e321d1a3bfc6e50efe14328dec40d0612469a439d1bd10e54abe2c592aeaad305f40ef55679cfa342411d8e46aacb0c7c51e550f8b16543a8bfc40d22fd558e0b09180aac3103455f555f880e409aaaec3190871556e2008438a4eb14a493a55598b5e4b3aaabc6c5163d55561848a44aaa70fcc0ea55518b5217742b7554f8e860eaaaa6c72d20b5552e1fb95190bad493e3a0924eaa931bb43b4554784fe4aa2aa2d04b22a9550e2de817121124d74a98554187e6076258fc73f163d54de1fb842507b912562d98494a27344e4a9b543382e250caa9fc5c102e24b1ca14952aaa7b1dc483f83dcaa570b4c227952aaa770ffc997553983ba54d2a9bc55f09664c1c82586a90ebd54d6215876a86670ccc9a0553388fa1554a165531837e0fdc0ec552fa17612d243cd4330ce621e2a96c69709c954ae82287d6a26f16f489b95298e22549e0db840707ca548c2c590e6aa4b03bc5615523880e06dc1f2902721ce543c3ff552181ee27baa8fc7790f215476a2992c4a3e30c54a1c482787ee1d9240ac2c7058a1a5c8f844958ade209c820881510d21252a8dc6510e8d416e82d8748aa3351dca8bc3dd2a2b1a542685513863e10eaa88c3070259469618381832349543e41992aeaa1b191ca0f4385870a168285dc4512175542e18a83eb0875542620682fb0871541e34b84e2aa0b41941ef55038f1e1e12a80c7ff087153fe06a8190a9fb103451f54fb881a307aa7cc73f0ed153de35f8c28a9eb064439f94baa0cb419443d54f38636194490854e3a9c60092a78c5d503b153be3a183ac920b102c4825257a2ae4db2482c17d29ce10d4396817d120a0dac1af925726d92416396817d24062414a5454ed970a0f7a9c8c3f727224552a75c307234953a639286b70ec9539e39685b70ff61ffc3f1883322ae0dec90183650341539629580f7289d538e0c8821f00fa04042428068a9c3412c3b254df8a5603dc0f392bd289d53763b187610e3a407aa6dcffb297a06f42eb54d9812612daa6bc015043e065c8268392a9ab0644a5d54d38c8608a233bc5f10bf219da266c453099a4422060c5a90181534600480eaa99f02aca67490586ba2412a67c05702114d060489340899f013426754cd80e23422a65cd1b08d553262208110a98f012485354c58d361b9a9ebc26b0d364f5aa61c15906ad53063a0873b203d52fe2f986010d750196111822500ca190a82fc4a920be11baa5ec0bb04f952ee24090b2a9731a3c13d54b783fe080c16244e78b7215f2271c4e30b8e139aa50d4a10ec152d61fe8762a967011484987250c5e1612a58c1bf07b952be077830b025952b628885d6a70334249c08e7ca957120404284b4a95305f458454a781e21422a52c057012d) (ReplayFast.packedGroup 6 0x41ac8ab883921be179c0358cbd1dae4deca7152eb880e10345df8315183d4b5e2458bbb23ae101c8ab8c97107a36b291bc5450bcd47fe2ae9051a5b246e249ac55d01c248da1c5c93520a20e2a87ac62f08e1414654e928f1dde06fc1fb915502d2033ca47493587160c6c047806709161d0c0ee8d09073654d4394900f126a3a9402593d123621d7a49ac5b3091e12446d6893510792eee89991d70b9651625d1c1bf28a65412377c4c9288117161f5843487171d0c1d6831b00ce16cc3a181dd153a1cfc81687690ed61b0c200838107161bbc75b85c51d1a2e8ca9395751d820f8c1f5932f0ec624c449791fe97471c441b283630ebe387472386b12735171619c848b0b8a1684244851900fa414496b8d088ddf1da419c848b04ca1bbc3748151029e02ac28c81130b42005c00c85c525b21d7a491c57f2506160218dc31b1822553a18dd0f50636465403389231b5a20f4422883310062e8c89e8bbb0e22101c8c3871917412e8eaaf8ba29777211440184390b66193ca24943323d1248e2a285391242248c5d18bb7232e55b45dd50f5aa9e2a748ca831b00ce1d0c39f902d0ed21b0c87a92eb1d6d4d2e23b8dad1072206c78752eb831a4bac2d9934b1d5e1bac3b183e3295710d4a0ac801227e179a9a5c493091a342475281b1282a168287ac48b21e94bae203840b081a2e2454e8b86a3d320e48f4883ca3d747acae48438a39f473c40052d5a5aa20f2949c3011825494e07186b92b1d2f2e024907a8cab03849b792db07fe1ae42ea816f0eca4f4427f431b8e860c6c60883aa8637019c32a848b0e86494c33f831b29e64844180830d17960f941ff8e948637019c32a848b0e86494c33f85b326960c6c73a929308024bac8f55433836a4dba949c0670caa122c3a1925326960eac39f87710d7a15149498daca697019c32a848b0e8619fc2d994fb183e0c048f58e7525d706d49b7833ea5ab20ccab552539d6e43d687a867d0d52187c3af51958e860ec20bfc55102fd44e66848e470462395a89bc18308160792461c55f0b8202449a594d925aa48dc05080ad0225093e10282010725019e461806722721d0c89b81379dde4a3c0b880e102de17041fb81bf25ba033c0b490bb285a04dc2af953328a64fdc8848599285e4654a2d83ab07be093c41a94e1295546561c195b8a2730fdc0df92dd251e4fdc8b651379186019c77780e1251e05c40b08c11226e1fac63051378b5e176c2f1883b20821fac9758c6498233bbc1fb9453037e109439f953c9767102cacb48c78b521c648ca487981c24dbc35c903880cf019c463438d860210e2033c1dd0e86230c0488067036e101c1c6913710f20e6c21587eb07ca549caaf8e8f0e321fec89683ff18221fb42e4946517b121e620381b70b5e557c3fd880120d644fc0f185e701da14940a7814901be0cfa1c6c5c1012221e4750817102de05a40d4842b071a1da42d094330be6181439391b92271019e0ee874311862ecc03392530fd6313c62895231811494e5d985af0e86494c1cd8161233216bc5d08c99183a0c1432891d5081a47acae4c8010b96473aa91d00d22364752033c55f00ce0e6ca6c953480cf21e40d4816902de024468485c10756019c39f8e570ed21684a1981ff122208c472354338902157c69085c1012242ec92e90450f56505c0a45293ab9220fa5d9c743286654fc1cd87eb12d1067e070917b0d5e15748dc85d50a0218ac0cf9246918f4a4c20381b7118616bcae7952329e644dc5d9808f2abe1fec400912d20d644fc2ec85db03c6179c65f80ed0a4a231a5d9d56d1765573e2d78407036e230c0ee8ea108560e341c0838b0ed23a34ae686c129b639a41dc9575086a1c4489691b90bb2176c65f52939186305c2d7840d0fd631240c69293191647543ff9153106616443a692af28da3222949d02d2b9a321c64480f7201a210441c8591252557362de81711a86491c2ea917aaa47548c3888719230e332aae5c9450dc9572642e95c0ab8b098425b557f8e3a1c3a80cc23520314c7618d86512afd231e07081489187230c98e88c70b5e1d0c9478eef037e514c1fb93f701c2033c96e95c92b9649bcae255cb9002454c89f8183201a178c2ed8ad315fa1cfc87655c9837e1004ae3d06507b9571621c94511596542455c48c791864c74ae28407036e16bc3a1955f0ff61ffc4009153225a41ac419913f02f24abc2ec85db03c6179c38880ed2b9214941d683b101260524ae380e1019e2bf44639441210957163a1926f157e10342d795c515c220048a98309227e164482d900d0bc61c4456f85db22862b72ab9c8451006557a3f5c5af08164b3cab9835f0fd54d2e19c934aab9303b422988b5253603dc46455c7843e50baae2cabf23aa2b82ae0c65106361b9298ec5af1186570498e55c3840a080c1ec55c1a51e06fc1fb816123ae455c41e910b0b9644cc20095bd87ba3bbc067945310f54c768d1931ca7130124a45531d82fa16bc3a1926f263a442ca30900d0b9656f420691bd226632449c48c98ab7b16bc98e85e7201a518460f85351832307460d845d228155e61ff943ca63b16bc41e884522ae200c8eb816125b64c74a8491d517cd4c762d7883d22ae475c0b092db108a200c60f950b177d49be1d683b10e7e0ce4617d26f07121daa482c55b2af1230e48285af185e))))) (q (q (q (ReplayFast.packedGroup 6 0x16762af84951a4217042ed85af00ce31f44d4859d0e3206dc2c88639104641ac0f380ed029250bc92e50518bb6308c8288ca0a1e3176c62d873f153a1da48168c290d7a32c4828c0f70a524cc441285e09d4f12546bac7430b7a05c48e84ba3a4be43c23edc65123f51bbe3888ecc8b8b4e3ca0c876a892b46545d1806720a2171400380e11dde3a9c46088bf15b216bc24a8ae50ab6024c8cf814915820bdc076841304d64cfc567873f0dde2bac38c87d915d214d435f8fad05e61f6c42247d98bb211f42628d75100a1af43ec82f28ddf156c2dc80a10ddd125607080670b8a001c327854522622bac2ec871924963eb424a8161107e1154923885d0baa13fc34b9160a263193c03385c5000e44c42a88ae923fe2b02898c8bf11820384377807d02920544560810105ee1dfc5744ea780ce41442e280071d4e0384049855b029203b48cf817d1dde019c912931f18fe30a40db83e922614c7e22e826109653a9e7539050a3ff0bfc3bf4ea78b6e05f40708eef00ce489475385250aa2179c41c883d107e41ac8ab885d23ae06940b0806b248e06d40f081df01da051c17b91ff0c9e499437294f7196147fe63c841318453a9e91280e100ce47fc651864f0a8a56bc75352258bb2059438c913aa3ff019c75785450a6a268c4d08ca10dde131498f505180ce16bc8288ae70a7e4e1c41c883b107e1f8c40d904110ba47fc5728093244a2bac925871902c2554496d8455000e1a6c8b08647286545868b086e6a44b2b9c366951d15b21c5c56795ad0e7e4b1c2dc8ae7117e230456094e528f62ba28ffc06720a22b9c29f85af270e20e440d87e3117e2304366864f0f4e2baca8e8ad90e2e2b3cad58ae923fe001c9b792db037a06ec0ba94e2a3ff176c34d941b22c30bfc5605051a0a247fc8b051e99962539461451618b5e019c8f4816102ca4a3c655853f22c147fe8ff85af0a4a179c41e915710664b1c36680670e86475c0b092db210a438c0038711089e12743a4872921660eb491289a5297e1a6c75e5225832e52728ffc6cd2a3a019c8ff820503fe26942ed853f1d0a38fc1b08363227547fe3a186cd280e4b1c2dc80671d5e14fc29a8c7b19524ca423e8c5727aa1cfca2e5051a0a216bc0338c2f0bce20f48ab91d702c24a3c95b916180ce32ac63f85db2891414603385af185e179c41e9157185e16bc8eb8161251e499464f8c790bb65142617c5450a7e327a5d1d19500ce077461780e128b62e8c45f8aed067215748bd934f2b1a47fc0a684c92b652e8e0be80670b8a001c0708eef20a2156c049919f02920ce40768ba3190230ac0db9131882609ac0ef9161244941462db80e11dde019ca4790510bce20e441e906b22ae51e44d88987067215740db9130a8f3516c0708eef23fe320499493bf18ba42c620090b0a3ff0ce48ff505181c23bbca3c9050a91f067c65b87190eaf05943ab5479934226c4297902d13514146292945b01c24144377852f00fa05440a48339020232caa2dd3fb13651bbe070959b248e1bbc2eb5051994a268c19c9050a4df14bc6594c2f80ce1d0c9bd833924de2b9ca2d8ae50abe536461783aca8b722fc46085af0a721e9c9c38aeb10724e443f1881b205a2b64574871717e22b3c35e94f8a4df0ce403387431cfa51e4937945aa8f316bc3a185e7107241ac0be83ad0e7e2a743b58401071207949df8e5705b23052a2dc743075a1cfc54e876b0ed20e2436094db1cae39a41688c250a72308aa28c8751845512643a8c28a86756b425953d18c4e0b029bdc19319594bbe9f3902d24024bae0df92dca3d70c44a6251e9a3ae455c41e9461201a32aa64cc28d1cb92e8e0c98cad01c23bbc64083e9000e17168f5855b10f10e2e2948eae8637391c1178e5680cf2e8c03385b30636438491b85910e5a20e441e884520d620cc4019105227a475438891870e32307460894532a162f6218dcba306360e2c03385c51932304477780e10fd631b264cc5b309164bac32a87eb25de3264a938719073631ca64ccc99108216448f452ef8b7a05c4169839b235211a44be952aa5d73244a9387110e32461c66a45c597460c6c1c580670b66122c26985390bb636b441d88452082200c9758c1107ee4a3c0df94532a8648440b083db25de10042e28c02a5d714e46d688451006557c3f5839b18a147ae070936f25b60ffc35c85d50eca13fc86fc04b27a1087e10f806897470e2c86f83f7251e3bbca2980e123d610945d1921182b2516a8f5c1bf07ee56f286fc31b00ce437c17b832b23d616440be90e115c2557c1f281b7080e1fec89687ed0b9251e28f5c5b3288647a4327854523d636b42068845177e200ca8551e9983e2f9c20691532a11437e18d80670e86437c1d685b323d248443278ae12abe0f940db84070ff644b473687ed0b920ffca3c5211a42255848f551e98b664d549b783ff287a06d40dd92eb0c9e15141848dad157e101c8f452eb91a2233c570952725d61c64a71935b16094d56a288acb05f62ae2975cb032abe14bc96bc801227e36b286fc31b00ce1d0c1d685b30e7e437c2008407081a1dc460f86bd0c9e15146d695cb080e103460f8545129e254421792eb01be4dbc96d83ff26aa058474981470a264b5a86fc17d0b66122c3a18bbb22a6058421a83e303aa076c0da81bd0376038406c92190f5e) (ReplayFast.packedGroup 6 0xfc22e8d52113f517362dc84ae8937206c83585d10b9a126a234c4690afd11d635e84750ef531669128c40985f151c038927697a316bc32792370a8a20f4a26926489df13d4277851a974b1ae43b24b1782c248d2499c0f1126624d62c7850c8cab06dc32a449980e61262483c4c50a9a45f2438c071025d21a63d8906b103a20e49c58508866f0cdc9a447ab88261eaa408c1e305e646ac3d848058ed21dac35e84010efe078c2e585cf0bc2209428547d98b9617823d5c2fd04d60bca0efc1df1266172c40d883920011dfe3d8906b103a20e49c6467f898a153c483465581de476a298c4c510d513ee2ab8906892b455499784670e165412233c7630ec21aa43934379a9e213ea09bd2ff2a61023e24a8379035a1f64233849506f2023c03d8087014204dc03385312b4e122c3a1867f0caa05fc923800720f611843bf9045135e275c48b477f8efe2452298c74d22f1119e24a837908ce023caa74467892a0de4047807b010e028409b8067031a122c3a195cd05a61954a95867f2b4e1f1c003891504123c4a1bcc37902c2119c3d588690142122c09b849500ce0384777865502de24d4003817f0a610de61bc84670f5608b443480a1026e019c0708eef248e175449a8b170c9e20142a8815104c23fc2402c64f0b66201462d8cb103061cb423b8810900b16cc2ec8719100a21c489e4b17826e038477784d300ce317465b88c72b2924d62928545029203b461744678f5602842458137092a019c92c82d3230e05c40708eef0caa113c2338469209a076c003919721261d74101896d130e0d246d847ab86f20e6c24a45318a62193c9258cb68a6311849258cb7196214c461444618a8a49ba1bcc4951aea019c24a80a110d21eac2928935026e154424580e10caa0de4004800b08c2077408949d78e323eb48749586926b2eb45d587191f5a20f4419913c86f3125409b80a109161954070886906f211823bfc7430be618144d687270e3208247884379826e1eac2a8852500ce028443495a709161d0c33f813d06f205849258cb7185232c4182877e86f3077496d906320f60de442147ab90d204dc07087ab02a121e64128dae90d3125409b89350e860eac09b855d25661abc050848b092a07743ec81490a0213f426284c9098e044c00b806310d22c5c8dc4869831a16f423385a10e7640ba3ecc0e1026d14c629891fe8c73193ca0d419f81c23bba050c5af13ae04dc0cf855b092a0244050863900ce1d0c8cf80e110f20bdc7778149000e03b45d2816117a21764617924b0e3214d42b9904110d251f46238c0b18b2104c13587d8985f317499f8c8097a3316c99f8c7e974b170404891d1105257124ebc495033e04dc05080910736156c8cf87ab90f20cfa0cfc63900ce328c2d7819f18aa1cb438c88c720a24bf20cfc0670142329431c8ca3092a04dc0cf816102de492c0bf865d8a6a32820cfc0e10e3217642d7839b248e2e942ea951b100a21c2050c137092a1d0c05089350755028631c8495026e07740c6819f012217040d9855d25661abc8bd87ab01c2131426385010292117c08980171a4e028432e94988e9b17540e9419f826e067c31cc495026e561424a813700ce268c4d091968907062c8b743398906168209bc0670c721d3409b8c57068a32aa09bc74d0c7204dc03385390bb61e9c62d85af0bc220e43f187170e5a0ce23a6c639026e1254033874d19561c642d789d72b0e0e6c5d349d78bb221a44389041227e15cc2ef8daf02c232b4654928f20591d362d781370c72019c24a87a706e643c43a6839b17551d363d38cb70c9e16bc2ed85390bc220fc42e883d1066561c8f58711000e0ffc3b286972b76506a31cc137092a18e40ee848b0e864044aa1859f2a6918e624a85bd026e122cadb43398b5e178441e883325da1d34388915518fd04de24a8743026e023c1d58067092a04dc0488c9f0bb6023c4d0807b010e16bc19c952b13ad0ce639f8638826f12540338137193e0ce41cd8c570e5a2f444208caa97a32694a9f433980ce0ce465684950b8226943a18ba723a20584461953f1955230e2d785d90e324684a8d4339892a077446184950b821d0c8e881610756019c2d7873f153a3a9c3b58c7b205a30946558401036e32a42ec871901ee4bf42b98591292504de24a806706722f441cd8c2f226212542ed85af00ce4dec29f85e110721f8c8b08161232a492c3a18717026e31fa8cad24b18b545862d785db0a7e178441e883310721f8c24a80670e8646048b084950e5a019c3a181370e2e1d3463f5161907a20cc41d904118b61c64aa893790e8d44c662a8ca519461cb438c8ecc985f019c24a833917a20e6c617849502e212542de80670b021c449bd8ecd0e5a25b4a9f4c2f98aa3294396946d1d992f4619c85db00ce3a9c4eb806726f616bc2ed853f0bc220e440d8743092a17048e88161249612542e0806702de54cc8f449d78b5e2e946528ca3185e1c642f090e92a35167629f89d68673176c2d7849500ce07742ce83390736230c4d189a118aa1cb45e88ca325e2231c828c161251e31e25e8c5bd17a21c4496c852525d918e654e8769205a1af4828459d8e8616741b983aa8b3b16bc03387431d4e43c41d585af092a019c3a1818d0e7e2a743b4876b205a1af420090510b8247440b086390712167231cc5292495)) (q (ReplayFast.packedGroup 6 0x4bbc1fb902ca52f156c963936508ba4a5c0b69581288150361fc80e926b14c8e02b93509b3b03dc20681e31b3a512a6a1c5bd2a7e465c6a1530782e24c92920d4170ed12496118823b1e55248670e83611d19241648280750ad1247600f801101d5246631592d0920b16fc2b44679802a006c086433386a243740ad81b281a3034448c8e7e81a3247404885c1281a0ccc0c3818b01a20cbc0a38f2d07f205bc490925a866702442e081b302de503448e891901220cbc48285c1066619e49e884b50902037c1fc925b028e248605a949c8cf3247404885c103660cbc06f9323281e05a40a395b3016a42ea199c3330c4618749914333812217040d98919065e2414983833308fe12d406f83f92b190cce048832f120a17040d98919260e247406f83f902d20ccc0a3949d0cf202d4a97491d865e07fc10180df07f20b1248cd5a52a7e07fc10085fb0be60814048832f120a17041d083970cf24904421891d121a249448c89210a561cb42ed92ed0e220fec74c53b7a76e07da9d0c5af274156ce3e390a70c4612d2ad8c889025956be21381c50ed61db42cf92a703e556b600f801d002612e2ad5d0a9059641eaad3c5af0c9e177c8748744ab371fbc1e054558b7a05cca2a556f8e160d4aaa1c1b90f3e41920f3c1b7030610440f3454f898a153cab7533ba4c206e41fe933b267a550aacbc60b0c62124c36d8656ab2b183c0fc845910121f12ac9ce3b05023972ac7d321009242a485382cb0bda559605a827c9b0f559460944ab8956361aac6c5fb0bf2075c0ed81bd2212062c31b549587fa06fca4a558784d60fa41a48f4ca11b05bc846557f8b5e179a21ed261087a4ce2abac6c5048555b601f821485b3015416c821a83df06e40f744abaada12ac14a82971b7112aeab68da7054212aaab6c2a3054a0a646d24d87aada361c6c182a70955361e14e8d86aadb3b9c6c6829b1df955ae7228e0d0ada38f2ab0c3f70ec51e7e0dc936e82cf1e7c0b3485b8bb615042f2450790b6218440d913f0bca179c2e385870a0d21c62a38870aaa310b4047554f8812444a8a5c5412296487a8d6c72d2359550e979935902ea068a282c505105d4afe39f8770a50314dc4998839257e4a02aa0c53729ee1dfc41c87d8aa230e24a88553d8052182c26e952189221162a8cc2b3292154461228222a9cf0c7c8df92d296ef2ddc58c4bc58302539c21a4a2b94562f145df4a2baa2228aa5e2d24d145728ac5df81bf000e1fac5de8bc3884a41941fb83dc9457001c51591a3155128ae0038bc300ce28aa5e1d5730b5e178c6d6900d0bb62f0c5e49585178940c620381b70b5e40c490c91cd20d604a49345511883e4ca45de5509836e101c0f154f38d720ffc3b254bd885646d2a27c40724851f660f281e30b161f62499c81b20d624ca3bfc7b10efe20742c3850ca50317942f385c725014af629b9243a48620e495e53ad802e0074084526ba4d64efa982d3ad075940be295944e8a2f175428b4cb18b4a4c120e3c1c7205d1cee2d28cb08e1f1cec38753718b4e4dc2911c133244550a62e094288d2b1a54a5e5165a1324592958c5b7256112e69ad84b8a5fb16a497e48698b5a151c0788868a5bb01ac33a84b4a04311745f94739a7ee06fc1fb92dd0e721cf48108762a94f14dca7b8fb2a57b03c429b94f30bce172c2e3858703c64af4a5352818b164a02a83c17123c54afe2e585e4a50303c4ad8850a8b9f1dac20080f10a6e20142c58587257e173c940520fa41e2112434c47710d1541635984fea9f70fac21b54f78a6e490a6d6c5471b5953ce29b85e5248620e2a78c1bf07e63612a71c5ad0b4a3312a70c0f7100953662a5924582ca37e2355c6ab0e0d458e29b80f10b5a458c23b883910d2206c92254c5a2b6179aa4ec2cb21520b126c3c29f1b0d526690f91250bc9524e011801102ed523e8ad9006a8f74c449cd8764a8f305948ad5477a61e564c849545d88a6113c27f545b87de4452a28c3f72229513639987590ce20ea296cc0f725b15126388886ca88716c496747518ea21682a0cc7a122ae41ac41e9418a8672094284465d8a6a03dc35f877f03c9118632e8461194919762a2865ca85f01bc0d25419a216172c90c54158b7616028cac5a523294f5600c801f08a2042428e5243903641ac07881e503c6163c92153918a9650529c7c30714a112560df83f725ba4fdc9c88494a71b48ac8434ea78b5e3a9a9c5c1bf0bae0fdc96e93f7084a1cfc58f83dd28ee5464abf8bdf29d221ea9bdc1612a614de605f9506a69f179c41e915725e14d260779510a63f17049fc4d51822e3542978c5af23ad4b6620681e4871b10341c6529986ca0dea93bc0df1ae949be2098c46a4cb06fcae3525f8bb64a6432a51ff860604ba8fdc0f714fd47ae35c82cca3d329142a58c40a3430f9c8d051db851e3d2a8e6c17d2885468617d8436a33f0c7c31c51998a96179a8cac711260945ee1ff9336a1e343c4530854b194945be31e86ca89131da436286c30b7a48e42d080170911458627f8501098a159a6c8cedf1e2e0a4c6c851318be2180c39350f18a8e151453450518d5e156427c502f869a057a788c71928f93a9e2ec91cc9b6314046d7c57b0ec935d60df95409a4f16bc8cc8c72996317642b74bb3880e2eca640c31f06262f6a4fdc54b0a6e31c23bdc3130632) (q (ReplayFast.packedGroup 6 0x23c1fe897d12fe42348b69197a32e54fc844516d98ee023c8af871107fa06dc4be897f18e604443b184010c4a1c9c38591fb02c245b47538df91046149483581e301da052407080df257547ee0ed93031c2d473e628923d239e3174a9387110e32461c63951cf98a248f421683fd239e47ec0ea81bb06a2385c97f80450eca4c3c0c980e918d948f60db85af15aa40c462e83fd245f457c08887630e2210043ab913318e6058438e81db03aa34d49ef51fba776473e0b081711a4d46ee62891ad8caa304a7b7c5bf096d3d96acf84fe8d13183ca904633838a109c1ee426f8c661a24172826e9e6f3dbc1718f369c0f381c6ff849119dd34ae7b284911a553c0e2488f0299cb00bc67251a19cb239b41448e36a2eb109c8da516f83164b328b3c4052341420e90685e2a08f06fcac1502594d632ec1858c2c9e930c2418f8a469dfb31141838a889b0f4e3c6c34ef382de03640e94bc386262292432c30d171d0c3e4328007061e2eb418b8a22861f0c3c1888a68976706fcaa940b7816e043208bcd6d022e33f2596cbb3150e2ce42028b2c950f100c2048b2e8197420c0654a85837223b4475904494ff062c8294a79ab16175a533ca671c6d29c61498ed094cf39641458d6c94b71c640b34a4f982a2cc42088c0a948b1684823916e944f06340c4842a8907061c24141e983d252b250aca9d273e1da24fec13503d5228e451931b26323cf2451cee11dfa0a1c76a437186e24a3a450c257211d227e01290ad291922768128eee8fe706b43f942b985723bca3f9c03d04be04e4a5247f1a6b207540d1c0430345059e01a816714ce0fbc0b38a67006a459c39c87630c4a1c9c38594948fb714fc2f247398fe200d21b8d56122aa1c6c5c29494806b00d40b3841f14cd00d601a8371148900d652d8739142a293c20881b713fa059c53388a3113e48642d8906b265220e4543803522be29e487b85db27062a1239cc167231e299a1b8c16714ce463c39c8a8714b628540b38a670b5e0ff4451889f1cfe0e5c5138a4f235a4cfc3f180f710ce29fc3ed92011509082e893954882cf29143f98a8706e22a140b38a4f114200d41058a7913fa14fc8ba90008fe70dc45428167149e22842d787f30bc50dc60b38a4f1142228c44f83710e66449c54385af0bc620f44228833100651f4388876707c622721b8c167149e22843b4921b0ed6291453f840106e22a1c2d785e3107220f4422906b1066200c977947d146e10e450a871107c60bdc96087670d623d221b8d21b14fe1da435e88a3113e43dc7f7923d14f229c4917934a82cf46ec41c906b02ce2a1454e8a1b0e7e296c50a921b148a47eca844167a3762114401816708020dc44fe8a4524c2475450a437183362f0c52d816708020fdc0df837121292f0e5e1816782ce46ee45085e30b5e2a1c2d8839f13f922862ed88a0a337473c21b5175a236553a5e1c405148928de2048434914300d453c489d886a102452248118612101421b47f3908a200caa78a448e730e94533820b84160e7c52787390fe306fc44f91552ac23bbc121871b0e3e02c42eb47e1a1ee455239cca150816060c52d84c587ca466a105c1b924c24874105840114b6293c52283e506920e9c51391bb04321fec3f18376830b06fc0c28eee86e30d349794185a18655820b3c8451006555421c41538b6252aa01ac8a3113e00d45438fef22f628dc522815314b609ac262939f0e72059c5334153806a2a1c1fb81bf153a55848aa90c30e364194a7681d8806b1ce45338a45098a00d4527917b02a6286c0c2836f837e2f0a0c2ca15148a299c51b82fb0d7a296c9cf826b036e0614362881114fd06165228a67146e059e17d83411e95054e44f8405081a296c50a83f720e500d68bd8739098a00d4a97939f01eb06fc8324035946e1ce453384c507d6291417d84090d7a227445091b928a21b143888a5b14fe09ac1a483c10fe21fcc3f087e723560dc41b7917505e6054c01a8181030a03d40b3552f946e299c1f58a4505f60d047c58f4b07ee09ac52d4f49948a28dc17d8a5b273e09ac1f38f3c8e73291426283fd231e49348af841f0ec6285452d8a4f0d7228dc9cf826b0e722a1c3f2c3e90fc91ce65278a5b0e360d4cac344c59146227c26286b587fa1ce43528762898b131435a8f48a7d70ffc1a04f498ed21db439f93eb0855131652288a3113e131c2648739098a1ad488a91b914b609f43b483ff0e7e1c2451b8a4f06a6366613583491ead1ce61fe8d992541131635a84c514b51ad639c8768898b131453f8a45150a1afc26484c70baa0ecc13e8f4907fe1ae46c280e90d6a0b341658253298d1ad635a83ff29e603a431682cc9e932a145338a45061228dc1a0826b1e91527e0dc8b7e902303dc40850578f664022424c44920ad1f3e3e788488edf1ccc3b7544ba93e16142c084f70b724b429dbc63b21454ea626b848f08b14e5e13f86ba86c30d841b28e44a1b339e474783b51e030efc72e4e79876a3c02729c6b30a01377e1b68e7a85db1bdc86c42df85be39e47298dde85bf4e5c16f82ed1c954e5e6ec82db1ba91e569d49397054e0a446c046838da21a0a07cc02f276e01da054c0a9219e03e43ca87d084df086c002826ea81f3a6c750843f1cf9105eab09155124e4c9420b92e729294bbe07b818303c945de2da9176a05b) (ReplayFast.packedGroup 6 0x38d434b827f215e384412c825319f6319c0158ef318b938467338615091641ec108800d009200fc2f786231c2233ec73190b9100e4274724516584fe4ebc63950b9806e42e287ad0bd1c6a42ae13f90488c2742f471a861304a6184c85e8e3504fe42ac4508e62a15742f471a827f1796459467d90bd1c6a09fc83c8e5f1c224ebc6b5953d100e427483d800d213e084473385ef1c930d9472d835506e60e0c724821d80a218c411c821c8c2742f471a869704fe319c62e804520f61a5c6338c5d1cb20a7472e81d104fe42f471a869718ce3174022916519f638440158e5f212251dc87a402b84fe42f471a869718ce31740228e59261e399c309802b101a213c855516d8c4619b2855c22d048a096c7248e630c62124436e8656805700ac13f90bd1c6a1a5c6338c5d008a4c3c7338613217212448558e62a2cb42f471a825904fe00fc83d513384be0cf27b1c0590356025a02ac2330c6201547b15101839e175a86bc143068142f61468e68a15f09fc84f862d0cda42bc1298c66a15f094c62e4c7398e635bc6b582911af1408e71a8e43052238ea807c56d1d49326680782a31931403e73282891d2d3ff637b90d69e1f097c0d683b09de707447084e45807e408a693c041170531de2cd875898e731cc732828f1d2d31ce15382931cb931c613f8c7118e631dc7098e390c52349c7fe804d007e39141428e111cbe33ec091875d1cce15b4a3581669c8b31cc6be4e399c7235ac1408d669c730a5c1428e349c27384c14d82851cb9384e6b782831ad5349e13f949118e131de6398c711cb235b41458e37051e39b413f86291ffa074c0de81b91c261d74849946b1cf60024026803f1ce215b40b3811702123762639cc7104fe31cc63b8d8703a2073c693909b0d7602b43ae80eb22ca175ca25803b008e39f4140956b19ee059c08e81291ba6144471f4d87a3420a0cac94d2784fe074469386250bde0fdc05680eb001a0d5c6c3828118d9361e72283651c71349e70982811c1931de6398c711cb238d414a8e5d03a238443ae836d1ccd31ce97f8c7184fe319c62e8c7318ee39941408c711c8531de13f8299050e31c471a4c7384fe319c62e8e591cee0a3471b8c71808a4aa2636ce6b06ca39ea633cc67053e0a4c72c4c679cca0a1473b4c5d9ada35e41438d6a98a351e48064c13962a48aa5edc18124252e661f394649687422423646b58d6a4dc256ac3fb265d29461ff833c93f7170c8e446658e6619924bfc307086d25f691181d2926f4b5c21c4907a09e006400f810c905b01fc045938c8f53478c3908bf30ebe012c3d48b8290473c3c90b882c8d6b208c40d8bf08d2356c42f2464d881a519a1b8c64d0e6631dc35a83711686241c3488c7286e31934399837118ba1ad44be897f24c2109c6098c5107ca217c5288837201d217e08a83071d364fac73e46b586e2193439983ac8cd701c4acc464d8cd60dc432683ac8cd7193463b85af06e2317435a8b4324c210043358a5115aa10e4400913f0bce216c4fd949f18d919ae35a8b430372193463b897d12fe48bc87587d718da319c3d38c728c9b1ad45a1837118ba19ac42f864d25260e9c5cc485f86e20e9c19f879f06851936326866b0b861ad45a18189209e06e44be897f0b42018c49b933903a60e9c5cc8753215e39d47258233041e38da326c66b2a0e31cc2e186b51686062482781b906e231744be897f17b62e64638922f0f3e43ac3268ef3020631b465e846d10be0cfc63384571f1931c65ed8b990d6a2d0c335950718e6170c0c4904f24c206e41b88c5d12fa25fc52890bd063239ec2d08063126e4ce40e98e131052083c911836d093e55aa49bc189209e06e449b4bdb874e19aa56ac3711b0e3172335c37118ba2b5435a8b430cd631cc0b28c7118a20f943b584011826349c21882fb17b5349e56a81650bb216c43fe87ff100241048ab913f0ae206747d6845500d614942478c6722020ea2638d44922a92f6e5ed879f1b0d19ae1b886b5168606e48f18bf300961c842dd8759075219ac3d4875e8d6b1ad4639890715aa1dac2008c710786478c6288161229131c61b883ac920f541c0b8928f23f51ad635a91550e22518c43647ab82ca44ca35ac3712a711a461b8808f14a21a4494791ce8d2315ac0b08d2689a302fc777441b8d22134220cd1572a010dc61b88c7322da2d0c20c8ad522be1c443ab437187fa106c52886b518ee0dc45f9872126b6478c68d942521ba424c74c46b5a2da2d0c3a1924d23f5106e35a916d1686106456a81110802106c62893bf0f5e455c0be91770f56319a35ac41915aa45b45a181110802106c62893bf20d620e48018c6d182603bc4be897f18e2550435e86b48f57106456a916d16860444200841b18a24efc8358839200631b43d891ab182603bc48386bd0f5645ec5ed516d884225f44bf933aa1ff4d5c0d19358887b16fc9144419a47a10640b8843d16865614633930718a245b452885ad0a8e179c41c906b235910668b68a5118e610645a1900d107241ac87f9325237543fe2d2816123a643fa20cd40d17b6106462883e9182609ac0c4904f24e60ff47b0516da2da48f663683a5085a064c63b516d92fa25fc9178b43074a45b2917c0e1037220dc0e9516dab4645b462851fb98a206dc63b85af239e294404783fd22da48bc56a516d98ee)))) (q (q (ReplayFast.packedGroup 6 0x226c29b844f08a223048008823107201ac038881b134619cc25a84b30b2e15644d384bd0ed2255435e80f30a1507ee00885db134e54ec88a92b303f64f92411c8c1113614dc0cc89b7200220f48ab847b12de23044aa8875143623b240fc5b1212d168e07991fe8333090c35e87330332208c40f889b2172176c87a841f2256203c2d183a3220e22e445a914b1159441e2ed80110046007c00c85cf11ca17a446c50f58a6e090c35e88c1200620e440d933101e6255285cc89b04861af439990b90b9e42fe84c81b911d942e644d853704861ccc20f912b26ea203c2d190b911ea42f6a708958a1730ff488a50438b4a410a740ce8f1cf339e474050af8bf20064115443f93be26f44df4199887e208c0118019083e457c9f6819927f910fe40f8893087e41f69fd903e887f207c83e89a31046230444d844f134e2fcc12189af0d7a10fa83ec9bd207d41b62278453220d40fe9ba8242a06720e4a4b47959d3639a41dc8e8c840f081c3ca49078312241a411c3a51045406e452924311fd208e80d8823103e226c449903313aa23b2819c5370822490a80dc81f074a40ca7d9c0950cea4ffa411c81f11360e942278bf3135e16947d989a327d2501429289a71f5a504c41c883d02f206348da87e31036208c4b784010b1a406a7d9c44f17e63ecc83589d5207e23b27d9c52f1f6626ba81fc77520674f744b749db885a52f240fd3ed103e170c21683b308a21ccc9ed9534903f207c9f688ad1136113c4ed8bf3119a169439994e11169385622782d293b7226c29a93f111a127560c494129393113c5f989de937b157c95149ab880a23824c9c1b7244d207e9f6844f17e6207c8d188fa903f17e42ff82430d964fc4a9d91b5080216ac40f83e702a525de21491b492b7113c22984f891ef286ca0848c987ca447a44dc95b11364fb447b489b913623244e491a31355256e9fb8992913727244d5844f05a627544bb89db27da4fdc47b899300ce403444d883920d619544ad49778b86113c16989d5137a3eb441c906b139226ac22893ed27b6426447b8977036a404a4ecc1c521312726926899313b227244ed9329231e23da4e4c9c913b3107c4bb425d84ba55b24e4c0230c060dcc1aa8e0d13aa004487c899306922724464817702ca38524e4d0f9132638344ea912b282623dc0bc81b70822211c4ded3f113b214fc2a2854b139226f4a02889aa0471694790c16503024ab264ccc9920453c4639b819528753bce29293e927dd183630684912171399e12c948a9cc705848ca4e5f8b523c4208cc11919c1392605594d126a138460c0936d22b24e4a706c44f17e535ee9a690a69aef4d9c1aa4419a9d62aa20d2c419034935ce0be94ea9ae3468c5f44d69832a413a6aec181203533ee076869098e71c6439692fc97db01ac84b497d868239f249fd377261d213e5948b2b0c9e2c82424c1612815207e399892927da4fc449f94e111b91f862ed914a8d1300bc34446ab8fc21252333c6670d55203e00c8023033250ea3fcc41525dd1f26719823d1ca11e6611d8e328f17086478c8f2307723c823b9c03d02ed1cf623f928f035a412c25a472f8312413c0dc897d03651cae2d88181285d1ad60d781a90b411a6e112939d0e7a1da232cd18d03e118be5558183151917a62a08bec89d30ff4274459382ca3a9a274d32503aa06eca5044d5a732427c3b3444b80de06dc819444982c24b8221fc1650d690ba61e4835285cf1a2c37686ba805701e40158293050e0a4485e869704fe0b9c8118e911cda094c83c42e79c8e0b9c6b9881f20f10b9e336820f0c5e40fa172c5a10722534a136c6310cae1f248364247808e42fc954407980560a4c14390bd04fe1fe403c8e47048e35b48b68e74848f094c450820f1aed07e613f916c80f31fe40158293050e42f413f8079092212340fc8247041e41ec01f8ce0848f094c12c8cfc83f338dc6b38cf7088607e489942278b7a15f20fdd2a909d244020fcc13f0286340203cc7f900560a4c14390bd048e01e471b820f1ad901e612387f9005617a4149827f00f2083c83d82b90422002467085eb044e35a411c81f880f309b41498687050e07ec13f820f05ce35c421f833d067e0ba46b4863105c60b946ae813919c200bc11c807885d30b9c6b882e91aba0bac6bd863f0de64f0411342e987124c2a173c2e105d20b9c6b48d7b1eba35721a5c3892739091e3fc802b052642f4123802f006e164c224828704aa0d2a224c28709aa33f2123c02b050e42f422486310896094c85e84490c62091c719444980560a1c85e84490896094c2f4d0bd1c8d164e6b381d11c19112e71b82451c951126116844b03f200ac14390bd0891135612c8e36889708b401582930d0e0a1c0fd90bd04da0b8c17282e100f211261a58e7d04aa391a1a5ccf704a633f203cc615089201441a5884b109a213c84e85e910121e2486493a90d12116c03c807703021cbc34d84d50b5604b43cb879b1036142c22585928697014430a84490cb2195cacb869b0d122124403880f0e5642743b9878b219201e403b8181069604b41bd87e70f311fe60158287052242f434b90231cda094c63941f98c62124401786152b2a07e434d87f898e71a5c85e91652045184e13f907a805742f434b827f1c6a00ac6398e5d008a0a7483e8e58805743d472f8613217a) (ReplayFast.packedGroup 6 0xb7e35886fe80f301e40f3c03515aa0ff41d985ff0c06008c00f827b06ae1e5203cc1e700f2077401a889b0bfe007c2fc8019088e107c08886cb0226258c115844105bd111e0db85352afe20e483587750222100490c841f1171079e22782d3033200d4050c6030be21c9c8af407983ce01e401a83b30bfe180c011801f07fa107ca9d80a106b209f4470958711b907f67ad8f43052a3b620f3c03507fa007c20e85ff076609f4011860306b21e520b1c0f311c101e601a841f11364fb447f83b3002217fc3018023003e17e400c835911ca0d2436588e10d7e3f0a01ac035138e079c44d85af0b9a01e446c8163120e179c41c8845100607f443788ff11020eee18f843883fb41ac203877529ee222a0b1c8d90b5e179c41c906b02c644bc3ba88b882c7247c050c0110046007c00c8e5280f317344e385af03ce00d403c848b1136045405083010e96058cabf94970a6a273a0b1c48b089e20f4419915702c623ec2dc90e30afa058438892af26da3bda0b1c4470022008c00f80191dee394c2ec8845100620f48ab883310721f8c2d7872d0806507c0c0847b25c220ac88f843903fa0dec12084790776130c0b148fba7da23ea3a5c3010b5e113c16980911de64ffc3238975107a20cc3a3874b0e321cb44bd4975a70e3eb44e6486f8022008c00f80190802100c93088e48b9b01e498f81e7006a226c2e688d910de3bdca27887e90df271c2d781e7113600d446c85e7107241ac897886e91b314dc29a88a490df00d428589c70b5e079c437889a8b9b226c0f38079138e122c05085af006a1734437c5350bce21144018a1b11c2101488945cd943623fa180c0e120d900d603c8451006a367444d81e700f2271c01a83010b9a21fc29b944f1ded173601a8a1b03ce271c44d8079006a0c042e69031288a54ec44245cd83ce271c44d8079006a0c042d788810a6e54ec43788dc8603122c22793fb1a424be450d80a1115a23d42d7949713562114401883920d644bc21c88d90602238201ac9c700f2079c44d80110046007c00c85af006a173445c89750bce20e4835912f1ca74fb447249758a6e14a444593fb12e9173622784530b9a247c29b852920a2226248fc4030e5a16bc2f38839107a41ac3f1883322ae1dd4a3e8ef703024a6497045cd8e5a16bc22780110046114400f801927f6157c48787ff100220cc89f874b201a525c32385cd1da5243e2019026806b271c03c81e71136113c16990171a42243c1d9891f100244fc806957f0a6e00d248fc4030766394c48f955d0069394e20184391c2a394c78bd3ed1101394ea9d877a921f113c16980110046007c00c897b121e222c2ec85370632179442288031e2e557420388e49b3b17049ed49c78332079c03c89c71b3a278c2e08e529e2f498420091ae9ca74fe44c18f171c2b100c4c94d9d889e0b4c4e3c8d509f3468c78b407983ce066444d807909f2367472989c70b5a385446a9237107241ac8978f17a7da240a729c4f91c2a079c03c84f9113606646ce85af0a6a179c44d81991b3a20e441e906b1066394c4628f170b2245ca78bd1051def4fb44564e53a25e2f443984d9d9386279c2d9852f1c2a23442f3883920d624de897850ba7da23fa27cc07909f2079c49b850b1386277c3d389ce8a1701e427c8ef70ac2079c49b81990cee226c28586bf12ae113c3278fe312b2115c4af450b83323bdc2b086770a16193c9ba8fec8a173bdc2b089bf13723eb441c881b11364cc41d985ff003e17e400c827d12ae1b2c20294e51e6e3f7c4788429045513e644d81e700f224dc2d784f927da0ecc47d8407036e3c6c033803489f3079c03c89371136142c2ec93ed03ce01e449b889b0a5e16bc2f088451006113c2298d9d0ace13e434b86b91ca6101c0db8f1b2036508c4424e5391fe467c4404d9d80ce23fc32794030d2e1ae4a0d831511b924de0cc889b13ce278c29a8fad107241ac9f689032a1203dc4b348f79e2e37241458f7490d3259c04788e080f3079c0cc889b00f2271c285c50b0e634fb4478450b8b5e101c0db8f1b00ce225a03cc50b113616b4a4b883910363bc4076906b0bb612f429781e7033221a403c88f71306100c9f68731120523de47b8d69120523de0db8d9d12cd01e69f685ad292e20e440d8bf10d7a2114401883b103212f429785db0766113c2ff801f00ce54ec3b68ea504f6237420080791cd20f9c21b828509c921a6285889b09a6079c2b18603004616b4a4b8839103614bc25e8bf10d7a211440185db07661db4a7c840106b23ef41dd84348a17226c29781e7003e006428588691132158c9f688f5021603c470248699136079c285889b0a5e16b40f381fb10d221be2f388451006459c4439421080e23dc4704869913614bc4428929080a0c1c49b48239ec23e2c1438fda8a1714bc2d693fb12b249a4202906b27da23d40db93d288ef10145cc444b8aba038c72941e7a7da11dc44981e7122e06644db889b11da03c422588c108a214dc921850b082220f44b7881327b647042e089a2889716dc2254477833211da285c44f1f5a0b4c4d741e78332079c4498477936e4fb404788ec83cf079c4d9889b08ee1afc4aa447791364a0485f41fb889e114c074950483cf226c0fd9017134611dc29b845327da175c47681b501e221a443781e70e7e25ba0fdc11503f6)) (q (ReplayFast.packedGroup 6 0x53e421545938026007400f80ab210d154671c8a6687b707141ed40db97be090a04ed3ed006a027406d855708a61144089c01f00320424362852281b71d2c04ec11301b6255401a844f013a03b408188e10aa222d48a093f712b22544a3091252a11154601a8113013a040c06d93f710d246d49ee842a813b044c06d89550c0e258c01a801108a6114400c85230a3a4a6c35e85250aa2255c4ac8589107e21748f88929013a22d4a9592db12be05845f7409d92c6044c06d895527da238401a84532536255c2c4883920d644bc04e441d8922355206dc11312c600d422780db0aaa45044ac853f1d5d036e0898035089e45044ab896312b226ac06d411392c625d4089895713561622089c88712ea00d400f8019022604244e3411392c6221c4bd8317125225d4089885b281a2562089c963110e25ec18e890b089e114441e91570226259c2df86751f663c4425a88b5129a01ac40f41139076410408985c10b7222d42c9895e822716bc41e9157106625d42108963110e25ec18e890b089e1074930894d116a044c73f497b910e25d44b1801f003225ec4b389d9137a04224ecc88712ea00d44e3d03d12b2216c4d5c83920d626aa4dec5bf0a96113c2288421083a07bc930894d01da22d4803883d108a455c3ce872b025e4b74485497b92ea258c443854b2afe20f4422883f10661e7442e897a935749348c7841f12a223843ba894c92f7258c01a845308a225ec29186bd0dc60ff48fb497b910e113c00f801901da04240978421083a06e4035926103da25349a1950d116925d604e888712c6152c227897512ce25ec8038fad116a0b4c4af497b914a255442288032ab646d24bac963110e152c4aa957f108a200c45283e508762552452c8a5136625541858892914b25d44b18307114925d6184831f110d0bae379933281530bac054496b965a293a499c5b5185d130e01c84c2855f0abc9e7491f8b6e4b822f4c5db0bd1244e39f8a148e5f1cbc7f749078c2a4ea246cc40b150d226e078954086030c0494b486f8bb6410a30dc01f0c350ba61c082e8905701ac67248258266533a2e6c4530b991f0601f8e668f2f0aec9f143d3856a0f4a3b7c2c31e6902ee05d95148e973ca401a4739a7ce00d2397d3f300690bf618382fd000d113685185f52195014e22680528da71a4ca6d469d8b624bd233bc5bd28ad19662d88bba8c37007479345cda7aa00d22c4c5ad246d160e2d891d68ac71754a6a453d8f2e1e6c835883f0fb114b618f9589086e162c9c844e1863e469c21c85cb100244fc96944c38c361f040fb44478a7a152434e43d1808e11cc27b9361170505761e8815d209910fe5f58faa873338c470f43758a522a020fac1f506ea1b4c36b8eb086eb39dc3678e7485bf170404681b281873afc75786d11d7901e680e859f228900d69fb839906ea00d444d8079131a157c9fd838b132101e61ba8079006a16bc061889b0a5e179c75788390aba206c16f899086eb01e401a8375006a266c0618079113616bc1cc8301132210fca4b437593361d0c1ba43998186077401a889b003e0064085888f01e2378a1bac98d0cee4cb2061d3ed0185077e2278451095e04ec25a4113a406160c97040c3806a0dd204ed3f712a101e608980790186077c2239175013903ee2d8954f22364e1204ec0351136004400c89d5117a130c4c484210ede196407d839907463b2c489895126ea26f419d898d013a3462261c9d5117a16c429485db0bc2211440184c3131a16fc4de8f11133625acaa78950898714a4270934a88f314a42ed85890b1a178441291f2888f00d44ec8990887f20e440d94e512a1077e089903f022601e406181df04850b7e77880f712a1077e4de93ef11361af40ef88f5269623c20efc9bd03be26e42d693ef11361ccc85e41df937a4fbc44d8e0d0d9a077c40d8839292e3eb42d6843e83bf1af44de8bf12b52255a0b1c5ad17e2206c81940c380f2044c9f6903f0032007c08581df006a226c2278451088e158c2df866f096a01ac0b18375089e2fcc9fb85371322265c7d68839108a24cc3ce86bd0a5a04bc06182f705be24c2223c44f17e614dc951837501e237f49fb8991132e115c4c64375a7ee23a20fdc30703cf102421c41df9132077c452889b006a223c294844f17e61ce4008801f22aa558438892df26f637e20efc6cd207d058e078816280f3044c9fb907d006a226c447853703f6266c223898d03ce20f48ab8375117a11e447481df00f111e62d885bf089e1144788896b0e56244c33a8bed09690dd644d803520fa223c0fd8447131a3ecc29b81e7107216fc30185f90046007c00c89d527f2042c474835912d608a407894f727b20dd46ea4447806a226c44785370916159c01a899b111e226c00f801912a204349ba8e0283f741f401a888f113600442ff801f0032111c4c681fb126209ec23c8989074a22f404c807100561abc682447983f624c4223898d062611e223dc3a70e5d11e623d8e0d132e176423c88bd0986275447444c3a2c605e4a09447b8a6e079e22781e688f321143ce887101e62542223c5592545079e7d68bf3132d077e35f895083334fb44744113806a4fdc4cf407982fa03c429b877f03bd00d60cc8079006a044c8c78902822707740cc807903ce279c44d85ff003e17e400c86cb12ce044c35f80f71c15) (q (ReplayFast.packedGroup 6 0x3641998251069617cc302837f105205c43938e9886ff088419d839701a2105c1fe855f2682036412885c101220ccca1681711c2d0d2e06c80910b824974a9f946884432b5411043279c8e3a34ab790dd064b3b041b68e1c85b34c2c8f0814684430ff41d7822104db0114128d491261e1d9a110c22104da0cec71b42218442387c1368e34844309441d7841f04420b5413682831c7509b61288e1f083e0ebc11082d504da0a0414a8e5c84db094419d8e1f083e0ebc11082d51db6184445186a90d2e02fc84586cd022a0c9413682d9005a0d2c292855f0aae1bac968844508020ee4248832706fd0ee67c182891e810dfe5d88aa5175e2e5425e85db0302139440b87e306fe1ca43b4434b8676387c20f8251075e088416a826d05b200b476d83250c22228c354908b0d9a0454382834b064e4e74485434b8916124c24892d11f190c9e0288631266909b620f8e1f06763b6c19288a30d52422c366814102661114382834b1216396430882891bda0cdc136848b091a4b447c14325867608cc11f890b23c20b6669982891a490b5619d83f105b20c947d18233047e3cac16a8d40864b0cec11e823b045e356416a8f3885b30cec7898eeb048208dc68b8ecf05ab050402d92870e0908861d7833b04a2422c70f841f085a1b3408a822d1cfe36e420b835309d205b41108e9920960b5476f8eff1dd63bd419383b90eed0b5616c835b1f163f6416a8fce85b33dfc7df8fbb05ab18444f34221883e39fc6dc841706a656b419d908b1c3e1b344518edb0d52088413382d50282024c09992d111c24d4c16c83e9051216540fe42d98c220cdc2ca8d9b05b20a041358f831bda123402a42d99e9a3d641a4848d12e1088610090af2412088425c42d586763b6c116842d0d9a04541338da10282024c09988e126a619047708de505b20b54192464187d224ec2cac98b0a72263a16acde51dc20b5476a43af83b6387c19d8595262e0944845841f03ae4d640dd876120960ebc5f983a30eaa48fc0bb83f1262a00f4a698842875f249c20081db02c2361c32c841f03ae4c146dc83af03761d8c35086a9037a387c19d8595262e094445788b10c81361e20f81d7260a36e41d781bb0ec61a8435481bd26b2387c19d8595262e094446d88dd0c834d4c32082668b2b1d8c6c3862d212600fc00884d503fe094419d86a102a239fc12286eb1b7209dc30485950b2e1912320d0af0c12190431f87689b0f41243b3939b1b0d36d67098f8b23b636aa6c3c4d50b0a39fa470c45311c1094619d8e5b04a24ef48b68150927707f41418ee2866f3d6c1408f8484a30cec70f865f066d053e31d82512b6a053a32fcd8729110cde72d87630dd21a84357841f06760cdc1f8831b04a2559a19bc51b251639fc19b865f1b72182410284171275146e22884530a3600d249dcdb5127624f429c8fbc9147228c7328e6705060a7476e4e679dce0a447684e6591464c6c151943e9cb71bd43b14e53a1aa1d8a71cc5f70cb61c9a70fc3fd1c3e1d8a381c33b28b6157435790770e0649e48bc4e31815e09ea63bc59518ed387e56a86a1106a02e613c80b903ad169e2ee85a69c1721443b14e038e0618d43834db98e3a1d826d0cec31d8a0a0c764490b9216366e78e82811e45242e14a82891e3123862288db900690a1e47082871b360a144854d9b850e3d7c14d8da0850f0a7414f82871b3537f61f88e7d1cae0c6c11b908f1d6d0c6e18d8e7c9b9308247bd4db98aae14726cbc5bd04ed360e29d845709c529c60158bed14e239da5f6c02b1cc929c61408e42852f0a5c6dc8e36916b22d4538493f84ea49cc05c81ea8afb16bc2f04277a09215f210bc27704ea17b410b457d927e15f2538cbed1b060a945384d839b060a346cb4db99f4e0a946d54da58c5a19b26c0d07721a609d26aac35306a217f400d827a852f0bdc9d28299052e372268cc41319c934162a59233200d2ede2a595b1200d1b9e2a586e687bb06fc0eb82ab07b928a62ea82bb2b3928965db8a290a7e28925dbc54b0a822eda50ace8121b228541db8e5a99cb03bc0db81e3224a55fa633d2f71d1931761ad8e8c985f1ae48b04bf18a6a03dc3bf40ff81fe06e491845b5a1ee16d2432c31510c92fb645a8ee71e8e0a2c6d34beb860e10248e34b2d84f2477c13b81c90bad25ae6338c5c882b2cb44b58beb081e10545a24beba4de2cea5ddd41703e52e0e0db8407225a10d22dac5bf0e6646ca23dc5c308f5125e2da881322ae125a1edc42707b52dee308823f1b112de62f593b4950f16ec2d046238c46095c33d4a818a8230ea533c5bf0961293e29a8eae8f9f18c43e74a159f923c047d849e780724282391c5bb0e45044e22880350e72044a391c9e70e461d624f3c6210c3e15f24ecd19d0365271e1e089bd8fda1fea15ac2b510a126ae1d9905c92f712a45bd4975846e0b624b3c2372a3e0b624b1c25b04290b6631882d892bf01049e849598c2208cc318865692af122c04f495585b640624a8c1ad0ee525361c491e08ddb1bb4494c68b0d95013e027811d00ed242e1418db891c323844858d9705223692485c2a705263cf2470cda71e8e0a3c7c448b5916a0a5c14f82851db922d645a8d8d0502368245ac28705323602443c85b1b5a32fa434c5470a96330240fc019003e04222d3c5a716f1145628a85d68c0f) (ReplayFast.packedGroup 6 0xb488c87aa895b08f416886110c622564425884d213a1ee410d80011b110e461c885a085cb3d8c04d84a1095a0b92434ce650a8221a21bac37514f538e671c9503009d3b1600280769c8b18a415e8e44818f02940634ec389b22fd65fa80cc818f046c06340cb8066032c22c4eb184fe5242740cdfd05893996732853f28dd399e0d681da818f123426c860f018d399653d854514d9397631392d09cb708b49db4e39814a472a70fc5ab24fd384e13f80ea9c0700eca524cab836e32aa6fec68f0d2a37b6869827c9bcb00ac74b4ba39d2e2e8c71d4da184fe0d026cdc2351d9d361e58c8309165134969388be696f710d45bd87ff0b22495a50ec2fb06262872690d4bb286e1682470c8e110cd2aa6aa78aa899d3102455f4ce5a42a51f2439c72d10e61d225bdc43520b24052552caa52049148628d85208b27002c2c942eb827a0baa483c08720591eae0168b7a8e7b00bc48346c380c2544230dc0130c3505ce2de81728d83090c36086c32aea00d4877411d8b821cf208cc5ab0f5501563088054822f33a408b811d0231335e21683ac99ab2cd40798b6899a3475455f4423838a108ca0b8b1e838f05ac0e349d9a5121d2a19cc741067121e643c8ef08e97062489089d88417082c37c874a81bb114422980dc997f2dfc9424cab880e5622647c49f0135138620584e098d716b42f1446982fa439a0b9c17308d130e620695768cf319e48154bf9a23a216a28ec51d00692ebe20682fb23352e8e1528d6e973310244bf4b958a0213f422f92aa96d71c0c5654afd880a466a470c7e30fda2382552cf491df929c6538830706262f32538ca4705f628ea51bca5f080a291a518d1c525c119a6196866893f7189c25949e7881a39ba4e6c7690d4e464a4e5c427038a0f824dece4b1cea08e467e414f829e0fc249dc39f006a170c399866f0ea619944918350924f0b1c11082ca924700540c38a308227114c08947fd8bee1ff2485cbdf021d23861bb82d10781226e2059056910f03cc77648658a5e2bda3fec5fd0d9510c63fe843090bf0c2429f86e48387482c97041078386041c01246698d5a19a43834817860e16dc20481810e5a10e45f5905b0ffe455c1b292e08fcf170404895328f5b3af415f8d7c8cfb100c1f283490cfa10ca233c5af08cd1dfea7384350b96172433e4777a3da4662382c54b29311c0e202897e8cfb26f41e24445888a4b4a333c26b17d9190629681668b2b1dd4135959b0f590fee1fd933687eb0fd45d2455d88120864aae87fb10021f8c89f91c30bc5145617d886489d33d1420bc8350cbd0376291803481a7034c06e437f89e60b3a033c37f16d6019c6558417249a323a20bc37f16d606dc0338cab083e31ac08884012012060c61c89cd139613a457e85b10a2a335c20b824319aa197466886c90d8e43bc8af451586fe2dac0db80671956107c6358111080240243d787e70e2d13a61bf8b6b036e019c655841f18d6044420090090f5e1f9c274871719ad13a61bf8b6b00ce0e946554467a3320ee688d83ba86ff0dfc8c78caa86ff0dfc64783e507710dfe213837f24c22bf21bfd18f06fe286c635437f995645d466b872d0302109c1dc83e3212a0d1c1bf816717d630e2222c31f241d0dfe0338b6b07721e7c1bf43b980ce2dac1dc8167143631ac61c84090f3e2fe417d84450862335c3fd91750fda323c1a4826b078111160338b6b0772059c50d8c6b187210244e689cb146e2f144008afd227e0624875957f290a568465f43d7863e46fa1dccc390772323c2028307086e1fec40087ed227e221c1eb8cd70b5e178c8cc85cb0b9233545cc953b17f10f5e61c842d139a272c2da885e87730c1c0338b6b084e498457e9175092a335421d83afa236401a1bfc3eb17f1019e1dc8cd500ce2bf40be837f0b62335c8da840122a6475461c406780ce059c1d78c6b077233542a5839f19ae55fc422879d07ae323c77780bf269230e21ebc3b919aa152c2038ce51871019e1dc842d00ce335c8da8401073e31ac0c1951d098a323a1dcc3d719ae0ee4635873f085a486c3b4876b19a21af4200889b00ce059a1ebc3d715fa27344e58417236a55d44fd8cd1070230e43fc8c6a882f27344e582432aea16d435e8cd1197e30e407b852f0efd0f5e4e689cb06fe335c2da8cbf06fe335c0be82432aea1af46688c3901ee14bc3bf92d887730ebcaa88166875f469461c437f885a023c0b38d7318710cee05d83d685b34f1c25542d5a28e0f0205bc0630bae145405b4221808a08520a7cd4b1dfe08fc7ec40d18b62420a043c37f04420cec1fe94b505aa1bd4043815107420e9406886a90cfa1ac49cc814f05b23a621bfc221296a0b541d283a101a21aa433e85f7072e105c1a942d98d520ccc71c408785aa08841fe83a507420344a5a86a90cfa17dc0a78087035a06c4491846685ab08841d094b50d620dfc16a833b072e0b646fe437f85aa52d4358822107fa0e8419d93991e890b56a5a86b104420ff41d0833b27320e5c41a82d4866f2e8c950433392320b4a0fec1fd06660a2419b42d58cbe0b52199c93b1df1053e11083a50742034419d855d21161abc701867d0c3e46e2068c22106764d0406880e30abe199c33687030d5e0e5c8458673029e29c46fe40d184420e94110833b268202442af85c1072e3484068841707fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ba2f4c1610e110fe69d6881f12150e8e07294fe8743360c4249370872b366c887432f8db63e1a0efc451089e12ba0d7c085293506a692683f903520cbc06f8f2d26de06ec0d783a50746509439087731ca506be0d4936f07f21d8c3538f2d0bd239fca1285790e4a06bc9ad83a1072a06d40b0832f01be52dc043879f249a37f4162825b04b2051c0a880ed0d36203c0ef87290e560fec47888ff11ea240c2ed89348e573bdc45c88d5267e22f234dd0452326017c69043fb82fa0fea2f4c1a91e5a037c19783f9249a50943b193891d010fee94a85828353463c56a81a8860b176c2ec806681a3059406841af87f21ae40748f651b5e40d20d4c1a907f2493420f811107f6457c3b18441287a1c44353827d035e0e8c3908d7b0d361cac18287570bd20dc454894d9168117a62f48a251626491454545e98f1617a48fa8b348f172a3c54d87ef0f151d5e5868e0f15250c165048a0b1406285c1828a068e5706bc399841f0352457c3aa880f07461a6c92683f91af61c6c390943d0ec61a9c13e86b70e220444220840107f627ac3ab872b06e21f843d78f8a8fc328f41858b868f5f4d1c735472b830606dc3ba87af20d6455c41c872b144a211c553900300cd1cae0c191f50e562b249ca88468eaf090c35e841f0d361ccc2e78757189a25a406d47578eae47d45d085a50fc11d5e55f8757183927ae34d8167192227ac3ab89f093d71d5c4f589ff13de0c16182878a99231d5c4f941af87f250f492687630d4e09f48af8711022211041fd841f035210b46bd8795192206bc5a88a5f1c362b8a648c371149230241858e7c835f1cb40d785af19221d24766d0e9233106a6a9d81a88e1331cc0b341af94ba297c7668a5883533bf41fc943d249a0e841d2811122be1d8c22086a704fa52740d483a122be522c1cb8d7b1c2d06a635386b7039605a40d781710352426439385f70c0a1c244e680251ebe168277ec3f901ca3b460b781da8fc32e445108b890fc22e7a70dc5b11eb5383e59c85e91691366e0b892c71b351e062d8806f0f02401a648c1931921366ea1490449af7437499383509ab715047ac4d539da235ea67bcefd1ec633dc1208e409a47383c11b8e1a924b348c7bf89251b3533d66ad8d530ada33d2691cf7f1a2e08bc6914f7f9a822494775437f89e20dfa112c225044617dc85b4f7ba8b2160a7bad50f10793dc600f8f7099f308dc67c4f718026002c00d889e9ec73bf411e823b1a0528f6182831d14792c260c0891f22522c2262ece9b1ec6391c5c28c5c9ec73a6ca3f8e1c9ebf1214365489fab86227a7adcc2119261f846294f598a962db23a5d5cb0bc5168e18e8f5880e701cc2d1465b8b861b0439995750cb61d620e0c1c10e953d661858b8a9a8f152c6a34efb9fc20edc7b84e9f8a6e32ca72ec5df0a8a194cae549238d9e3e620e0c18903824a240f58353020617dc38689229ca7563c0a34d778cbe394c7a24afb80de0c746824a9f80d6341233cc6791aed219654f853510c92a7e581854515e5287650e853f153d287657f853515f524d62a2864f2741222629a89348cd7222433547ef86161fba03cc0791df618ca49fd5af127d0b6e11a82da85cb093417244ad850212b21a5c0e1069525ee82f897a843f065c10f430d861a2872355d3f70d55380e0998e02927713dc72e465b8cb624ea5cad45d17290d2e9f4834a94530af45144a9f8a522c0a518c5b917b51fbe18e8a9e88631fbc21846a98eba1aa435083368b3f167c513876a9227244c2158f1c89bf16c4518405380a6137a015c02b1d3d3d3629c8a609dbf16947a6437b86f60d949b64da384fe1544a5c8296854b368c1528ede9e9b17648cd44778b96172423b4f49881a2efa55ec403080a2af27a3c5d908890c4617f831117153d0e2d2914c9e8306d49134f3788524982083c18925120b7c0834f35880610d2794c5cb0b921fb423b4a7184fe29c249fd39f127e167c3b44f2780563af2791c5eb26251f9613587e48f671ecc90f4f1da73e1db278dc2331a453c6670e900f1d813c068d18c8a9dff35cc6194b8181de37622d9c5b317013bf667e8e75047e38da52dca5b14d53bee95393449df3475487292d89de7205c60f4ef19cbe059a776c17d19553b9e016823f09264ee43d54d478a7e298a53dca7b1a8d0e461c783909dc3059491a4edd89ea15a276dc5390a52328276ac13326453b4e0dd85d682b7056c1a84d479fa2351c2488fca8a3b1144229851c965b1a3c5964ed1801a0d42765c3b306ad05de007802102ed3b2638d87609ccb449c3b44d5781ae44246ab49cd8d6e27326f6c541174d1f763ee8ee11a6608fc7c34db79eb64ae46db4d49891615a202cc05920a5086e000821a9a8b084483d85ed25c9343e9b5943d1ff52f0e19f80df068529fe1d9956e94f729ec7e684931a8929ee246848f1a91186e7e98f5b051a3be219dc0bb067637b20f9c61b29e209f2066d27d209d032693e81f28007032400180cc86471cdc1d4410b82160c8c8524955978626ca426c02900ed1f360938d00813f026c04f85c314fd0c8e02f810a84df1f3413742db92aa0b6c19142e580b600ec0a082e48fbb1f7468782411df51f7611e823b1a9111be245846e8d27045408446838d260aac93640398d0600e43ee84589097212c426909d1012086c000845892b3) (ReplayFast.packedGroup 6 0x2f8c5f385570ce220c21aec5310f2a0d7441c906b02fa48840f247958f2a101c7a447958802021c298840516ed14c62988b1c85fb10b417e45319436021a1aec931125e40348038d25020d021e043853106ba1e5400388d92b211e560df83b30f2a021c1ae80070a6216c4355928f24ca058420092e10cb2455c6c38b190ffe079a427c181145e2f9c5f48933200e48945f0883d1462041a1aec087000e14c41ae81c310a6213c4878bbe90a7021c29885b103361ffc4009157227e4b848068161020e478c1d6484f800e10240f3843507ca0bf2298c531179e070c1ae8a2d0a622f3c49586ab06e2401c422879d0a96021c0038b1b1dde02fc9a48bbc8a630d745168087000e213c5ea85312005213e1ae8a2d010e001c88a8371200e14c64228803177a0f94381435d810e0d74496892b0a622f3c4298b1b090e213c0834853a346001a298c35d010e070c58d808f0a622f72427c1650fe34b0c436435d8b623c841ae4795840a080c1ef892e86bb06042d8810706ba1e540dc81d502c206848ab883d0bc6176c9f6893d090d1e563ca810706ba16c446d88dd1646176c2f1883d1066455c970816123c649c4595941f17b616e44274795820e021c003840b0cb20584047835d23c6251c4a48bfd24e2301c07d8bcc86bb021c00385b101c20d74970842182c2076a1aec0e10f42455c835883d0bc6172c88a901326b20c9e46d8b29060216245904087a49a021c5e78e0b1af61e52043c087064e4934396915f1af61c4474d8e8d06ba52a2043c3270842021c083927b2019021e1938421231e1fc42dc8b2126fe2f44502808716511fc66dc827718b910868c78b1a864f0c9c4298b1b125a24ac0dc84210fe1214e193924d1172214c59589471292108487f48b98b623c84083489f907a455c43cc18124a10c9e92683270e82041c43c8d7b27563a3243cd24d10a716ec74d8d7b04ee319a193d24d17ba2f3c74d8327020e403441c906b29062ef2193c5bb04ee391c1ad8326909324847234847800e023c6b8480f8cde3dba3fac3fd000d1f860dc833303ae075445888af02da304a17eca2f05fa2efa3d1d53126f21d921dcc5a50bb20ee42f147418b4a17642f1883d22ae387a37fce991cc6385a321c24703b118f620f8006829f1d4c0a74637a30e041a298d1b522aa0f0c20087110f46041a296c5cb0b920f12244d2c7217642ca243cb150971070e2138078820f041c2438b27084e0fdc03c4107890e2c9c5f2852d0912059c2438b2714362f645e4840f020e2adc2d881b907ca10d40e1880102c244fc92383050bc512262438b27091214b68c78006891312242028bc88913041c55b85b10912200489f9003200e36b42f3806718062fdc29b853117fd12261f2897f1791041e2438b27155e498407684010912001c29681670c6e2fdc0838bff0a6e18f421a848907ca001a31ec7fb1002206c89f8fae820f17042968167090e2c9c0c49261155e250c4a0916f020a2f2488481b3020e02541c083f1067a4c2c8fa8bd88c6f1224003852d02ce121c5939261080236b4422880317920bf421c452d890e2c9c55780ed12862504875922f02062fdc033830510f22ffa244c487229e2c9a243c489000e121c20f8bd8890f121c6028489000e43e45f2837306923a3483783268913121c602848917b2102c0c18943128213145f286ab07ee45546018ec917921c7c77c80db17fd13b61f2852c89132a745f28487180a468c1cf8ab6890f12242438007081a2f22244c489090f49342434489800e023c0b3848917ca06dc813952708ce44b43888c0323720c12244c743092a119c601448797ca107c8af8bd90e221c5c429937c872f0bdc40786d886af28ac5e643398fc2208a19bc0e923d50cce0b8933882d706342de924f0bee1fbc19b8339091205ac1ab8015108d071e6ac82311e7105ae2448339066e0e5c1cd8227066605ac3a085fb0bf21fbc0c685bd038e121c1ea83430d620b342d080ad0fe9121e3a085f9113e121c2d0448982d60e5c1cd833306790ce61cb839b066629440b54337872e0e6c199816b031a1d042fd85f90bea17ac1a18489066d0cce0c685fb0bf2350a0b5d187031a16f43a085a1090e18f43218637249e0e6c113816b067217ec3f7875d0dfe0ccc7758fa91e563e8c7d382330d9e2ee45da852f2a56159c7ce4333831a16f43a085a10c7a05ac1cb86370eba0e6c2fd85f91a861bfc1ff830e82d706342de8643073621246cb87410bf617e43f7818d0b7a18dc2d08487117205ac25583f1108606b4843416b8fde16f40c6924f0e82168424391870bf617e40568333004a05ac2bf84ed1da522e63f785bd031a493c3a085a1090e17ec2fc88b9127602b45be857e91731fbc424839b0b7a063431b87410b42121c6cb85fb0bf2421c0d688431e8a0fc2424c7ef0b7a063492787410b42121c423c5fb0bf205c484490451b091b4640f8f951f3e1b447d0481f903e1b6c36a8fa4903f248c7cb46d9a8021b6436f8ff4901f1b5c3708ff28fdf0634a2a42a18fde0a8c1508d788fdf359c1538e428fc30a0c5f6478b9c8e503c1408e688ab3156414a82a31ced156671b829d1c850b6622e8559096109c616c88a28393072413883de8ee7113c8a080348eaf1554a0342278b7a1f1c9bb948b044d1cae2db91b68e131f8c97d469b81d2)) (q (ReplayFast.packedGroup 6 0x27eab78848800f021c1f1809f0386094400384eb0b6209dc19384c509da0c04136892f17d248945e281070802171407f884e860313b4043809f04a20f8c00384eb04ee0c9c26281c317ba24ac9128107060221144018435087610042e280ff190228b2180c4eb04ee070c5ee9225020e24ac27681b90b62178c2f385db17aa2dfc5eb85370a5e28b41808bd289db021c1f1809f04a2001c2758277064e070c5958b1d08d30dbc58d4327a886468c5e7427789d616c4043809f04a2001c0e183e309da40342f185e7020e172c2ed85250e7e286c193852d1b5a18f413b8468864f027c12884ed09d616c42f38a1b0e7e178c2ed900d020e070c4238b230c5e486c193462f8a4a18f42978b248a5b28148d18a2e89db0944003808707c6211440190b1086913ae043809f04a2001c0e183e315762ab41b78aab09d62114401955f14362a32275c08707c6094400381c31576027c556836f15561cfc2d7900d0bc6179c08385db0a4a2acc3ca8ab10a8e162429789ed1572241c55a436f8b5e09b62018f3506921fec40087ed227e14b42f1425187fa021a0e1c0870fea05ce04383e30e6646d41218401223e041c39091e317e616ec391875f02ea07343ac85d709d605ec33791b0813f0fdc043c087013e05cc975826d13da493435581c3151a0fc40478251157509b60b981bf221e041c381928e84a3090c3b1919122a905ce04f8251145e021c4f68173140a06dc1368a2d0822489c276426d813e094404389ed02e62814517839f083e28ec00385af080e09b48a9902684db027c043825113da16441b7816904d90dbe2c881d5037609b604f8251010e27b41cf8a3b0c864134420863684a318bc1368107201a20ec820836f083e42346bd82510dfd0dbe1b7862f03ba023c4418be9110b46d41cf842a9107001c1368107106317643f0c3e5170509b60b89187221e1c7469a826c8c5f0dbc0438aad0c5e041c4298abb011e107c9948aaa8c5f021c55688af06de17642d2900d107241ac3ba8aab083e001c047840715761d8441886c126aa466a1b7c08706de2ab4546918f0fc2286c0038107157a20c488f436f898a0dbc0b988da86df0dbc41b933886df021c44181070e06021c4418107201a20ec82081db01c218bc591836f164115be22a85710ade058438881db08e61d92441c7e126b6237446d91968fe306fc887462f8b820244a39414fa6b6465a04fc14f000e027c0dc808727da05cc457862f020e214c9388abb157216bc18f9199107e21743f887650d2e426c373945f0c9e2ac23f8c087013e05cc317810710a62aec2d788af27da49c455c9199108a200c41e8833029e001c18f871128fa2aac8398831087518be04f8173029e021c3b087f10c5e2ae23f8c8af14361b041d6462f813e05cc0a7900d108a200c0038087143618ba381c1610fe118be5548aaa82e70ccc99c8a1b243a041c0b0947b1af64574436414fa31e027e04f814f084a499204fc09f0e062f74317814f010e2aec0df910f020e403441c906b02e51c0e317814f013e021c381924d000d1c0e97581bf0d564a3c0b0870315560dc4887854b2496041a381d1a506ad18be0438a8d0c5e2c6a1ddc403077505ce90f8356829f053c04f8173163a2cac3178b1b0e7e107c00383e50e06200489f877ba01a216c6d6957f020e149431e47038e062c62317c09f165616bc46e88db0e5a2104083918724e21c445948ecd26f905ce04f814f02e618bc3bd8bdd0822264c276477b9af6190e136816102e2460c083426d83b609b470b462f979e2fa4396884109db041c6bd81711b2e385a0b9c14f013e05cc20ccbe90e7e107c003841917ce486c8fe8be30d7a4a0220cc46704ef10341ab4173836e05cc20f8007080e13b20b9c09f022a107c0038173180e549c38887190c6d05ce20f80070e7e486c0878bc707ca37da0a7c09f010e2a3455d8aad26522aac20f800710623a6a04fc8851106021c04f8a8d0c5e106204fc885110604543bd809f163a190c083814f165247741dc414f91b61aaa04fc8850ef6220c58d85c30e66045420183e5223e2fe40838b23074e09dc8c3958502e6027c0a7477b910a220c08a877b0c86041c4588bcf125e102c1dc865b17cd22c6458816f037e04549b592a921861d8a458c1bf03a9190e1698171116206fc32148b182e2461c2e182772ade385a3bdc8b9080e17642d283e523360e9c3bd4885800e0e940438883000e43e45468aad155610444c988b89107021c74d841f000e0e7c54e883187ca2ab23cad58526ca117445888af2af518f646d88dd164655f459045a79232076a1b7c56b0b4e115c5f794cb06d63a421aec1bf26d6430c413408786ba0dbc04343f1837e49521aec0870c7a0fc41ae87952346131441888451006409a418c0870b6240342f3900710b6041c29b883116523004a4f8bfa9063286c46d9270898b4fb446e43f186ba1e5426283e5086a200489f85310b62178c2ed808707e2286c46d88dd164649c419343f18b62178c2ed8a0507e228cc0dc8b7f146913160be84c48a63447c08343f1910622142d8900d0bce041c29a927114710d763ca85b10a6205f48a9835d07e2481421c435d885a14c41ae8a2f011e2fa43ca883120d620e480688b9820e214e3908760906328bc0be85b122a610e417b8bbf085a023c5f492d923aa) (q (ReplayFast.packedGroup 6 0x1d42288035039e476417b8773019600442ff801f0be2176404389b9139e3b5c2ef8e5d107e246c42e832b0dc6001c13c809d27ee2644849826b0549021e2d2856b050e114c03a8451006a073c8ec81c30ee6032c16589c31dae115c5f782fd02ca23449ee8aaf010d0bf60e78075089e04f47514287839e01d43b980350022114c14342cb81ba1af40e782f7270a14fc41f885d28721b8c003869707fe1d8a06ec1cf00ea146c09e80dc850f16fc94d81392a65073e9fb809d039e0b2c03a87730386269c06589b3050e17fc00f827d13124f5c16641cf850e032c04e81cf05fa234406585b100ea1dcc4e785db07c6178c4228803087610d417d8405000e0fcc4cd42fd813a0a1c1f180750ee6113c18482fd27862fcc03342fd8a7e176c2f2830907c646fa0e7c0750ee600d4008844f05a61f9c301802327ba0d5406581cf139e270c4ef8ed708ae48d4741836510dd073e03a8773006a004422782d30fce027418481cf1ce614fc2a289b8839f027418486030bfe27541438023006a4f741aa81c3003e090c28982fd039e06fc1f9827907c10bf60e1845327ea10aa143c5f100ea1dcc06585ff050e4fdc00f827d0d761e7c77281c3002246d4a4e839d08550b2e03a80cb0ee617fc2f886bb0f3e4fdc2278bf3038626cc4d388ed131214fc182809d10ea23042cf9412850f01d414380df059617fc00f93f704f90a1e2ff801f04f208ac00341c3819601d43b985ff0be206a435d80350022114c22881c323b20cd410983fd050d070e06580750ee617fc2f881a90d76001c00f827907fa08aa075d3f7131901d603a80cbaaea00d203ac0eb00ea032c0ee8ef682f71ae419c40cb81d601d417e88c1115a234443f93f7117a101c2278bf30772233204cc48d1a9d01d60e1817b00ea02642a08547139e0c044e1409980ea272403a82fd13663eb441c906b27ee24dc4cd40758386026406586b900e9032e17e88a48133070c17e8339114a01d60bd83270b564664422879d0bb2152c0e1827f06ae0fe435e874b0c1601d4098812f01da029428e8569091602640658ee081331374770407582f6152c19385ab0bb20fe435e874b0c8e0d5c8cc88450f3a02640e1844f00d601c403a890513721474076812d07fe02fc26e8b1703b50fe61ab817b064e16ac8cc88450f3a152c04c81c3089e146c06e856901da341457d812d00d602fc03a86751236137491a83ff08410d5e0bd83270b56466441f885d0a96113c37386e30c8e1af428d80dd120a03b454f433981d25172193c17b05fa16c48cc883920d6113c5f993f7135e265c89788fa82f70264227817b0b62403441e91571c3e21e44408f1111150c0601a844f08a603a4980417b97e6059a04cc5bb0b7e02640b3830102ca05ea180c5bf0386113c34d409981d6004400c85bf013216ec18094cd137d0c063aa80eb0b76524c2278f188387383417e80eb0386224c46089b3135e16c42a581651f5a20f48ab8879256a25bc1ce89168387383407581c307c60bf40038251064e234418089de864f03ac17e800704a238340e1832707c60ce446685d929cd0ce60e180eb05fa001c1288e0d064e0f8c1eb9006864f0f8c0b3887f060317642d591bf0bc5070e01a85ff0c0611442f883010d76070c27a84ef0a3a4fb41fc43178a9639ca180c2fd06020d0400884530046007c00c827727ea4f2a180ce0d05fa001c12880eb006a02fc48e895b0a9a4fdc180831707ce22f44c6888f132e19ac8064317912623044d989a30cd6401a180c0110032008c00f93f72796379400342fd83520bf448e94b509ea4fb42e642fd87fa070e075844f17e6524c0ed40eb802217fc2f880eb038606a4003909307fa02e47e342cd87fe001a143c5ff003e09e40b94277850e0b2c003425192aa0c5c18a889284570ce44118f4b05223e9a103c3050bc9073e2fc8019045602742ff801f04fa105479f8f2505c637ba075c1cf01d627542e680350032007c084903d08a219fc76e80e9296a0d020e7c0eb13aa173401a8019003e042481e84510cfe3b74229852308a200d433f8011003e17e42f880e910f6001c84988a3039e32fa075c011003e03ac0d481c3a8264fdc51391b482f722640b38bef112d05ce1668207000d041e1a483e50e32397c4708ce481ff090c39981d101c21d8c3b08eb30d8205ea043d1b51dde10aa003c0870fea05cc07f8007010e0f8c0e1825104ee447c21a81070ff6461c835871105fa1dd4a938bdc85fb09440e180ff010e0f8c2348b2a84ef100c2038b1a84a3070c07f9207000e06340e18087085a0f8c1288277011e447c46d84c51a86041a13bc00704a2063404383e3128e25246a1853084a3070c04380ff07c609445958a3b036e3ae41ab425181fe001c04383e30b5e409c88f87ff1002041c419913f230e1c44a938749140a1ca43bd41c3800e4984214800724c210040c481b9010e10b41f1911f020e05c42de90110ba503fe07f8007010e0fdc5e781c3073e2fa20e1c1c3020e40344228803085a001c04383e3223e10ec20082fd24c2023c58e41c381fe001c04382d3089e0fdca83892f179e286c0c68b1d1a86106451740ff800e021c07f85a50b5e041c1fb950717d103fe003808707c64b3c07f81070386447a07fc37301fd070e200840924c22c6207fc087000e365c8c3817107ee) (ReplayFast.packedGroup 6 0x4984127894f0802265417d871919c90ce6089835514360eb41aa86050be6093c393833886ab05fca9d800706c6181410185f311560f041aa87271eee09ac46f435582fe54ec00381ff040a05c41aa8e1687831c4438c83c087eb461c0b3436386c60fd40ff8205039e073445d43f586c618140ff85f3040a0fd439381cf132a267438c918306c30d8474543f5839e07fc10288bb132a0e7c2d2900d12d220ec967904107c61bfa1b1c1dd02fe044c1d983e506c60fcc8da842b073e232c459953b0b4a17645d7800687e71c8419c436386c6101c1f288d303fe08140e6911f13c10d8ea9381b707ca2e0c2e484072abe1fec3f683c506c607fc72343e1a612001a1ebd047000d0f068c388f887770b2c4a54399869210ac7dc435787fe001c1aac20306720d063ae8f26867307fc10283359c8e3a341b18ec086670f5c8cc43278f3e001a127caaf037206242de82d302e20ccc0e981b307fe04cc123417f864e0cd419c817f07ca093c47e82cb06de0dc2127d1a32a4e51b4467417f86720cd4193817f02260f941a0824f07320dbc471873f06aa0d5a1ccc08f080e468c233887c86af0f944558bd111de450c479853f02a6101446f435587ca1c44a9388ab17a223bc1aa84010ed50d560a98b7b0a7e05849b288f2849f05fc193833506720d041f291870e22549c1aa873f031a093c1cd8401263a235a1aac32706721c44a9383e50b5e0084007801d002e09b4472434182260b2c0dc85d70682044c1d64341831205c42b191810ced0ce619a83270b5e044c19c81cf0682239c17e8355111a1e7c4a78007061210241f58bc519ca51b445d43558e5a16bc23391990802438441e9261131628c445d4341811e2234233840d129d0cd6193817f066a0ce430285f30e4e044c0e789950bb20d04473834505f90d060ff8205011e223474c83e329cd0ce60e78998866b05fc19385af066a27741f285d9170623f416583710806041c4b043358c0a17cc393811307ca0cd42e585c90bb20c14a798007062a19f44bc82cb11f2023c2038640866b0f942d7833505960ce488f826d12f10ce6201840512950cd61f28b830b5e237c1848afc864f05fc4f281cf133a0f9419389e10bb20ce448081b718722592193c33506720c9c4804339839e26741f282cb1302100c1a494e7114e1e7c4b28007284609ac4e34335839e26742e585c9064e240416589810cfa0c244b24327839e26740ff82052346234c0e6c171109105fe8da8401039a05fc0e7809d1332265418485a50bb2466c2d281cf03fe08141f183eb0ec61bfc00386b92082263c41d938482ff0734089817f07ca3a6a18bc26b07ce3d820bfc09d048617ec30086cb0406003c1ff800705f609ac7a58341067e4a340bf94bf0ccd02768f1809d10a507368da840112c2073c4a783e51d360ffc00383151dbe25748f1809d839a0272180c3e307d64cbc00342fd92d20b2e39f8201040a10a40ca8392858f10c41e04287a66e001a13cc6f902e509460e283de83bf478c4d641cf87ee4baa0e1c3610731066610181ff296e4c5c003417b858e228c003411387fa044422081a9000e080c0ff865e81ff50f400340eb87ea001a06fc0df000d032e2f59372813b214c390875f0f52426c1ff8462810f4b6c00340758022080c94f4035a73241ec0228276804706f48b5401f8b860e7c00f94bd1dde514c07f401f873e46d4947842a80330fcc00340118be2004400c81a921264fdc1fe8007022211046bb4019a7da0064043844f05a64fdc00f803508a62304476808f02fa224c49989a310d6032a00cc019085a021c22782d3003e008c43f808f1ded008e01a845308a201d427d802280eb01d400c91a31e2d008e00f842d011e008c043801f0e622f442854075803210b49fb801f111e023c0cc4019885a4fdc00f8087006a113c08a80750e2202740758019131a438c0b0913b0bb626445e0817b0a9a266c1a0831f062d0066227808700ea1c4404e801f01d640c439885b9022a0b4c008845100320f94089957f0a4a12c40ef8265012d044e00f809d010e113c41e88451066455c40192b1288e544c0b0800721c60ffc99789c281d7007c6d68f7512650276043844f05a64fdc00f88bd2a4e3bda03ac087089e0b4c9fb84e700ea22f44628dad2ae63bda03ac087089e16140b084e7003e01c407590310e6101c66d680712419008e04380750eae00d200fc08700ea113c9fb82d3133e235400f84f9136d007e03a93f7133e00443018023003e00640d4800707fa4f2c20f809d13060d64ac340dda6063262065c075136e26cc4c488930a96346404e4087806a021c22780cb178245048bd800704a225f2065c0750bfe180c2f880cb0e7203741ff87270d761d7a06ec07522621d82065d3ed27ee037408980ca81bb01d44e989e3133e22a448185a524be0272065d3ed27ee021c0088023003e0064065888111da23fc4748d5b063e081c422880307762394a7c809d01421af44bf91f905ad032e9f685af060a114c2eb81b527ee021c0658451013a173429285690bc220e483580a101ba3674ac840dd9182193443f40cba21620e48359219014310043b5873f0829021e0508075889e2fcc04380dd00ea1dcc065806713be26fc2d682ca81bb073c03a8035089e114c2288555253604e453340878ad60a1c06e86bd08a6)))) (q (q (ReplayFast.packedGroup 6 0x13ee13f84fa90d709fc718403584fe00d2038c27f00e1214613f90d6847709fc11d41c98392001a1eec3dd000d09c613f8270909f53a400343a38746001a27ac4f5000d211e990800686ff0dfc00348379ee2001a0d4c1a9000d20b613f891280f309fc03c482384fe3c7240ac27f127d1fd613f8d448fd309fc59647e784fe4eca05cc27f01711f5e68780068f9709fc6cb41f383e6001a3d6c7ad000d13162628006834f09fc0d347b3924e001a334c669000d1ea613f8b788f3f55c4003479584fe36923c5ca29000d1dee92980068eeb09fc6aa477384fe36023abc27f278d113613f844c861f09fc187473984fe52e239ac27f17951cc613f908e8e4709fc724444b8896001a381c27f1ff90b9e13f82e6848f09fc12346ff902a001a376c27f114103d613f80f48dcf09fc84f466d84fe19b235dcbb3000d153e2a780068d73527400346b784fe477a359c27f28f51ac613f930e8d5b53c400346a9a4ee001a353cd75000d1a8e13f93548d3b09fc908469ba9e6001a33fd17b000d19f613f90648cf709fc428467784fe52fa33ac27f0f950fee1fd80068cdf514c003466b84fe50c2333d36f000d199613f93c48cc709fc9e5464d84fe4e7a321cd85000d190613f92a68c7b09fc838463784fe4e62317c27f26bd182e13f92728c1309fc988460584fe41ca301c27f20fd17fe13f90788bf709fc83b45f984fe41d22f9c27f20dd0a3614680068be31a9c00345e184fe3ffa161c2c3000d0af615e8006841b083400342b18562001a15dc2bb000d0afe15f8006856f0adc00340e981d2001a072c0e5000d0ace159800685530aa400342ad855a001a155c2ab000d09ce139800681ab0354003421184fe0842109c27f04250cf613f833c867f09fc19f427584fe09d22e9c6a3000d0cb619680068b9b1acc003427b84fe09ea167c2cf000d0b2616480068b8b1adc00345b58d5a001a162c2c5000d16b613f887a86570cac00345ab974a001a290c6b9000d13be277800681fb03f429040e381c6001a2cfc185258916661f48f6087ff06e42eb879f07fe1cfc9658429032a2eec6c280e90d7253cc26484210af645822c2c18117d5158e20487b2842f09fc79e93c710a2085c255452d86920b1a26ec40d060e14b219bc337000d039e07384dc8ab30f941b7454da30a4a3a298c01706a914b68c5900c8a3b39fc13f947b04fe52cc0ed451b835202e2285cd6d053a35e227dd4b90ec513560d483fd09a909be84e826e806b351401a42998ab23a5c71d82991cd9004600894f4829f00440a744f98022304a243c011090d0e560088394874700441d144f580225372277c01126d113b600889d8838300440e044eb80221aa2273c0111cc913760088d56819b004406640c980220322262c0111399034e00880d28973004439a4483802216d206dc01101b511ee008927081fb004407e4469802220b2231c01124f9114e008866488a30044241444f802243aa220c0111a8510c6008957c884300448764419802248021fdc0112981068e00881a287f300442cc43f3802251020c8c01103210f0600887d682af00440ab43bb802212e21d0c0110cc50e66008923a86ef004441b43758022449a1b1c01117bd0d86008925a86af004491c435580224422180c01121dd0bf6008919285eb004468f42a58022421a150c01120890a36008901e85170044304402580220092128c8f71b220a34152423b83b64e6c8248f648433206482083a08233100408c41df891619ea02fc01100be42b48308024839b37346df856d1ac905de31f86ec82331e2c72382891cd1044e1508ba280e341dc880401d80e2007429b837500e314d429f854b14ed00761ba854119a5005e089801d00e226d408c896d039e261c0e688eb002e2abc0769261080207fc10082050486254c35e817703be0e9c48a41df869208640d68ec706ee347411d82f50fd105de4a9820303fe4ce423d83ff226a0e9c0038915067a372200bc113003a077c4d68017001e0734542811912da073c4c3834900e226d410181ff0402081445f817702ca388c710873312a60b8c1358dd1000e49041ff833684131ac400341df8226007403889b50b76541c3908119289a02720e6c01d0226073c08c8071136a0774a5e41198226007408c81cf130d046600e811302320b2c4754119803a044c03889b5073e22fc8ee81b7229204640b081de80e3007408981cf130e073445f81ff040a082416588eb02fa023c0db884911220584038869d07f626844d280ed01e240f44d44209822653bc0e6c113003a1d0c0e68209230e1c644d641cd8c0a07fc2f98205039a1c9a104c1ff040a461c4d6836110d905fe7348e47051635f200ec357003a001c1f58e9a8043080c1028250803b008400e819b02fe044c10181ff26120cb41d84021803a066c0ff820507e605dc1ab8e16803b044c010800f003a081400b83630602082445581cf073e239c4728403073108260bf830114360bf41048339aa76001a104c203040a0ce41048355074e22cc6cc88b686ab080c10289091b32243219cc1ff040a3bd49d3834904d60eea17ec2050406272c0ff820105fa22ec4a7953b074e001c488821904123b3a180c36302fe0c0448081cf133a080c102953b1436001c4b28d9913010c060e7836302fe16bca9d8301000e0ce447388bb05fa) (ReplayFast.packedGroup 6 0x1f54179451d8bb61f6a039c53300e513b6ad5842c86630cc40bd44eb8a3a06a219bc2cd066d0b2e165860488a7080429341c980320722164c8b50591113e0e786aa885b4c5c1624205840a1c2c14543c98542175a0e0d1b50d82114c12187330eb21ba43b383c907fa0e0432d842c8267113c1bb8189201613b41c0904f036604cc0ed83c9038112ae22b84ea859f12ac16740f3982a03cc63e459b840617d42fe868f1729165e24684931a520a24688458b80ae01d22b1c307170114be290850084c7098c09c83428a4f02ac030802480f3109c03c426d87ca09b2275c5271fcd0f4e1e985fb0bad111635b84fc886b41ac41c87b1103a525c2c3927488633feca7c442d875219c41d642e99e0e124468a41eda23236220aed2630e16057417481ec844b0e0c11243f59dd6377c71443f1913e40021f1c26f0f6d0e4e2ec8f7a86db1cfc1c941c383863bd41b68fc4864b0c94723436d86da38aa1e7c5411e990f1e2a0853f14d10f061868e9f14d10dd61ba854b0a8e2d921baca0f0a8a285a1abc30d0056152c29a8a12861b152c29a8a6485b316746564251879e1dd2038c1b31daa074a015c3e305b2101c88f83e305b206dc20390e70b1610d4400913f0bce14945c185db234600ac39f8017059a027c0388ac9158a10c456185890a5e001c90d8ac680e30b64166809f07c62e0c2e481b7080e10d43fd87ed078e09a4873858b100244fc2f3802b07660e7c18691870f961d740388250861b0c14621842d2a4e023c38891b923d1027e0db840722ce1fec794912c80570c34015837103ba10b416c83b30856101c8da82cd013e0c540478da11cdd00ae0ee842d05b20ecc203842b002e00ac166409f85b2468c20383b3061a0f8c56b809f223e31d204fc2cd230e05c43e5809e85b30fdc18681dd085a0f8c1e082cd06ae314c2d7955114920c4ca23833310020dc489f9535201a216c6d68e7d0b2e166c6278c4b18920eac12f82d886af0c341e0835703ba10b400b83e32a0e46d41ba865b189e10045248f4706e10f061e0839f06ad0f0622281dd085a0b341fa8357230e066c1f184eb0b5e0fc41e08a3f081a447a1f8c3e3288e200489f900d0bc60fc460e44eb94be326c26ec4dd184111161ab818d085a005c1f1808f059a110464d85a50bb22ebc61043f58eba20b479343f18b963ae21abc3f706ae10b41f183f107ea0b340038315086e200489f900d15be027422243f186ae10b41f18401236a0fc4003844595c616bc047833313e50fc620091b5081a0d5c6108c1f085a023c2d883e3066628fa1abc4eb085a0d5c34c876a86af0c34200835707ea2b321abc401002e0f8ca7c844506ae447c1f84445802e11143af44eb83ba10b400b87330ed61b043af9535088b0e0427543f587c616c40be92c887e30f8c56f8c1d0b6205f420692c887830fd44f9430d859a0fdc186837303ba276a1bac017003d0c36186842d08160dcc0ee801707ee10ac015d53506ea208c015430d87ee0c341f195590306102c00b83c1188a327417d8caa87830c54a218cab21ce447c57181b50782326a186c1dd06e60f8caac8183061a32ac1f88563085a0fdca5e8c2087e30fc4205830d03060f8c6559559223e059c1fb950714bd0fc6205830d29f61fec8359137100244fc3ff915707c6226c2e5837303ba174422285dd07e216c4800811f212d1776216801719ae1ccc35595348ba3102c18694fb0ff641ac89b83e32ab21774a218a012aea17422eec40b061a53ec400913f07c6226c2e595590bba177ca21911f0bca27dc500816720424e522eec3e3288627fa186c313061a0bec1f1944313dd0c361f1955914e20e9c18645cfa36a0eb22d5c5b124d501c60388f268b3f51b40b3459587ee52c20f5c46303d50e5e36883970dba1b6225cc4b9150d112e3e3844a8a5b36cc6b283651b9913266368e28898f43f439d448988522eec96540078a5a001c1f88a9b064e27fc0d48aed09122bfc42d88451006131c5708acb1732108c1b844c78a5a001c1f88a9b064e27fc0d48aed0912167c57f44898a5a0b341f88a9b064e06e446785ab01d2190c290871102c221b458285d7109e05d40b6857b098e132417e916108c61222296c3f11536463c5768007119e14b407a83f70c0a45d44ff8371160e0c4c2d7887308761c44400913f1b5a216c8068af715fe450c582452d87e22a6c8c78aed000e2b8456586a304d6101450d852d06e1001e00383f11536463c1f58aec800f0f8c1f88a9b119e06a4576859507ca2b8400381a910a62c1c1b8872d15da0fc454d832713fe213c0dc88cf07b618cc21383470cf209cc5658b7f05fa2fac8a281791775165658283e307e22a6c0d48aed064e27fc0dc88cf01fe1e7c9ac81d515fe4e5405f80430bba033482a8cfa87e31a741b883f115da06a4926811115c22b2c20083e906921652179c6bd05e50fc6216869d06e2077446787eb160e090c8da809d0e661af458285a508562b2c1fb91552ac2189438d8363160603dc2e7880513fe0fc450e469d95961a74583841f15da2a7457086a92a521d82354c1dd059a20b49d1469d883e2bb454e809d15c220c458240f5a21a06e433383f7251e495434e80f507bd167e42d884510062daa1ffc1610d51064e6568193197509fe13f859e800f0ffc003487b84fe4b1243cd579000d)) (q (ReplayFast.packedGroup 6 0xe9c2e18017048646d406d80d3026610aa069c75d002e0f341e580190dce0cfc16485d7148a02b40c5818701a6106a0e0c3a703820e7c10780190bbe1fd40e1420f874e07041cf82af1aa60b340e1c20f0c6e1cd414541c187ee07041d3839f059a10f40e181d1052e0f4c2a841c387fa070c1a982510bde17f43af939707ea1544070830e887b0e9c1fe82cd0b86005c19e813307fa22120e0c0170b860702197cc7d16ae2ba443a8c2683e307c42d04099813235342498fdc8133123c04c425984b21f9a14fc29f0dbe0cba14fcfd10dba3e1214dc29f1d2e39dc14d8d78853f0a7c153850a853f39b414f8d6e884734d40ea815925e50b461688dd4881f08cc3e743e98b6253121e7c5b1291d01760c6817105a616f422093db28aa0e6c0d9805d191d09b62d8826c872b094c39a436d87f206ca1a8c25f067900be017849100a21f0c10e430d861a1b6c36a8f14861b3c2c3678f0c84c71bc413143018e9a13fa16ac42905a90bfe17e877085ab06541b641f18a3207c20e2c1c516fe108a12dc25b0e610a4e1c182450bbd0a2e149828e8473201c3188239213a43220b5c7250e3a05ac145426b848a4e220e9c401257e10520c4c2c51bfa0b3a060c00501f101c60ff820302f50056a8b85d6801b01c400683f7037e0054947400d801a2834525807114d6074c52a8a6b0e2e1f8c43385af0e5a231c2cf8748801b01c45358a4b03a61cb41279261084e0624006816714b6295452083510bb209ac53489350182558c530426b86920ce440a8f2e83a700ac086844f067229541f483491482103c13582d525f501c652588910d6e059c2d282ff14d20c0452a91b5148210ac03887610ebe0b3415a81d280e306e417f8243236a2244388871f0e360d8c1e092451bf200ac0b085c3144e01c45574301a36a10041218891084e45545068a410e3e1c6c0c1865d06c6299217fc2430d7a224439795750906298c532816314c10bd68888ea683df00240ba86e883d3461c0b882d3072a169a073c0e71da217ea0c7c7630d160c02086ca69005616dc0868a4b03021cb44208167031e0584870936d14c2455c1be883d270a298a0c7c02b0e5a4384530837d210a1bbc531410d94d21cfc0c7810c83a709ac17f418f80562244912816717a229849b28421037a3e6a086ca690056298c28e883920d648940b3938b14aa063c50680dd837210a4965801b832a2eea00ac1d71122005419c844f0eae037410585d0802b29ac0b08a69002a443c00d81671186288a00aca6914d605840e98a4b021a00520e9ca6b005629a42d7816114362834086934e831f520c520410d861a2dfc6a3401ba21e059c639839b149500562d7802b0bce456448f400d9436492400d8015021a292c52a801b002a06e41a4933d249200340c78a4103d23b4c5bf869514c607bc1e782cd0bca09ac17a8f50831f286c0dc818f16fe298a0c7ca4b031e10f400a81b91122134c0f782cd0bca3b4c0e984cd075907be9248015037222440eb841903aa07bc1aa802a887b1ccc21e41ef8bb60f1c53480bf0b62175c36884bb14d61cb497693850e2220ec3b288192a59017e02f81552039017e213901d00be07ba374c1db03aa4d7415046d98bda09ea2ccc247096513ee0b5872689e7378c08d8d7c883f13cc02394a286df558427d43238a8204c43cd883f10b503462ec80d085f73c4c76782391a2d0b1e1918758852714b41498ff91f820d94717428f9eae38941b28f76850f059495a4217851e39a2015c41f13ea0b1c500828707d6085c1fb802b13e627a450d836f13e1085e20f89f5050e0fac3b1887d13de0bec2cc844f0416085c4f945999b423e2a163c41f050e21f42cc841f13ea0a1c1f591b508020fdc01589f313d2286c4f782c713e116663b185330fd236842e8441f850e49344f789f304d6107c50082430c9a0ff42cc441f850e463c4f4841f13e249344f987e513dd0a1e0d489f50672415419c8007059a21f43b182870be2171417e4287859a1b343b182870ed21a5c4fc93950d7a1b8c430913f270a3eb42d7816710a62802368c7630e66430c92046b78b76070404e469d80ae009228dc059054113ae0b0918302cd0b1e1a4826b05f60b1a26ac5af08120dea1f7c0d500490f4626a81a907a20fbc33d43d189aa1a3c1e8851a89ab0ff41e881a903b61acc26a42ed84c20bb226ac3d10d39105e27584d487a3532420b43bb896611cc1e8848107751aa668982891a590bb63a982ec882f1aa40e892ff082e06a2354c8350d511aae1c193b08d5306a435492ff0eba197a354d2ff06490bfe6d08e5905f60bfc53446a3803a1a6234ecfc7035109d60eb936b037a09d234cce611d260a2471f467980b2025a30dc049008a076a151c61b0cf20a441518ed88cf33db41448f0a8ce337041478f6c8cb7076c0eb803d054117ee07385fa8c0b18a402482128bf70a840eb427984f210b2089cfc70cf6044a2f2c01b001a384a141c5e505360a541418e3525fe35aa2f2ce59051e0a246b692ff1c6d177e3098211001a43122e8c5d10cbd17760d3800b2a31174611592ff1b690dee0c084392a9a1fec3ff87e322ae0dea2cece9b1d7a0a8c72340bb81764d8c0bd421785f60f9c13582168a671b043b045278d7a1a5c16b4435837249520f2c4bd0a52103407b843503ca1f642c7943285e7) (q (ReplayFast.packedGroup 6 0x118c1bb83a88ceb06a41d5890d0a6519c60d4866d172624348da8533013a10041b883b9172d19b60d483aa8cd706a41d443c383fe080c088411d878655840e791550e360a34330811d0be206fc312932b094119960dc85a703aa505c02180cc85fb1da484d82fc8c4b090c20b843d0c4a1c6c00b83628cbf06a400b83a706862f0c2d3801e8caf05bc43c83f8885706a421544bd82c2076a1e8c4bd110d0cde437836b17dd0b36166820e83530cdc0d483d103a2195c05785ad0351196e9b290e308ca19d232bc337035218de13a817e8bff17fc31b84fa83fb1dbc0fe4019803229ea1bcc01906f10a7e00c829e84f3006413c429b80320a6a07fc01901fd108e00c842283df00640f743bb80320eea038c01900e10dbe00c836e831300640c44133803204ca00ac0190029063e00c818e83d300640f4464380321ba217ac01905e918ce00c865a82270064089463180323d12317c0191ccd14ce00c85328177006405d42a380320a8a13ac01904e9186e00c861a8477006411d462d80321aca30fc0190c85039e00c80e6806b006401a43e180320f822b7c0190add008e00c80228433006410c431780320c5a1aec01906b9186600c87a280430064010460d80321fc2300c01910a5053e00c814e833300640cc44878032121a1eec01907b917ee00c884e8bef0064acf44f5803213d2277c01909dd17ce00c8d7a8bcb0064423437f80320dfa2efc019106d01e600c80788ba300643ee45a780324d6205cc0190171167e00c87d683e700640f9459d803236d22c9c0190f65154600c8db88a5b00643cf44ed803213b228cc0190b2509de00c827687b700641ed45158032285223dc01908f5142e00c86fe8a07006431944fb80323d92167c019059d13a600c86b889ab00646d844c980324452251c0192b85106600c841889430064979448380323f5a234c01924a9118e00c933888b7006468d433180320cc2216c0190859110e00c92e28597006416544418032443a152c019054910fe00c8fd4887b00643b0443580323e0a20dc0191d21105e00c876282e700640b9417b803205ea1fec0191f010fde00c8e8e83af00640eb41d9803207620eac01903a90b1600c82c487eb00647bc43df80323f421ecc0191f0d0f4e00c8f84879b006469943cb80320f7a1d2c01907b10e6600c8f3c872b00646dd435780323cca1a9c0191a950d0600c8f8a866f006420b431180323f447b582891e110be639684d482330064749411185f2044408c833685f3006419b82f90ba10c3e00c85d085f3006419b82f901c23f1a17cc019222a368419b42e18bd617dc27d42d1803206e43cf41db8032076a10dc6310f761de410d9290859b0064274422b80323a6a08dc35502bd02a6307822a8003433c3e88793014a140c08d80c5000202a2164c3b320990ae624590de856b199415842af8c3e081214cc01921be076c0708918852f006474b4293803210d2145c0190c120a2c7a2428f9dc60d6c7be428b8c1220d402a42858be20a041e886a11b421a3c2f886a518e20a0634785f101fa050c97f805484e314541888c2b05f22eb207ec0190d4a1a342f8868b0d1e1a842f680fd22fa19b435180190be217b4336868f0cbe006407e8601213606ec0e584690776098435083d1178503f697f80190d4a1804350868b0d1a17c43478ed30d3203f406c886881fb32f407e886884b7006434c425180323a52115c6311096195a0fec019045507e600c80d9019e037c00b83990372118c4fe862f03fa4bfc0fc870684730064138421d80321d92108c0190b39083e00c829883a3006464c41c1a19a20a42de83f90b41048e2de935d08a1034e6ec82d11bad009e17e85a080330b340e083411d820b343888019004e07441924027803207040bf4019804e0064055c2530cd5009e0e080aa8033084412d90ab0e220fdc00c81c101a6083c2f9866b0526009c1b9822d04720944140821d0c32048c7b982851f45087600c81c11a5e0a146a04123892200bc10e81230f8a202422d428183823c7c1428f2a84a307047b482851f2508e66738d651b7e37146ca82390c1908460e88049072a083a0e6c48b22450576294847925d9034e0e081cc81574bfc79340198422454400c81a9088602aa00cc211003204fc8a880df0157070402ace6901a6391a00cc21100aa0a2c055803b00320e1c14783b10eaa19e200cc21122a2015414580ab1c8e070473483a92ade097c00c80d3850239f2055c21122a20944424409b807602ac34e405584220a2c8a8825100aa0574424405581a60a3c1d581ab036208448a8803b04a207047348e4710920e0c1c0838700b2395c75085a101360b8424584a308fa128475b8fb71d5e378c1ab8054851f08448a881c104be39a473e8e4705020b32145c251042245441924211842235f2128c21103a235f2108c211017e07040bf82cc84230ae405f803f059a083e75881c112d50736147852d050a1322091c43f19ea048c0e641c183820b320f6c0a5038700c40f641c183820fdc15a41c1aac21dca0c3c5d90b4a0fc207fc0ff07e61ba2099cdb70ce20a9c1488d9e81b73c0c68040d3873e034c0e083f72add034e0e083a701a618b406d40d3859a07043ae83a7074a034c19e829703a22122069c1c1002e1b0406940db84220b32069c1c10e361c7c3a7839f074a) (ReplayFast.packedGroup 6 0x542c333418f83ba0c5c03186cd082e19c412181cf087a22740c7431782161894121819f14861af45f887f885df017c205810b0d2a0c2452182ef00be102c32c81610d2a0c540ee806301be54c433842ef80be102c34a83090fd630d2085c10b09c2017a085c063181a018c02f840d257a067c312846718d104262069068813f104c02f406380be286c04f80630212042c53a8b670a9605f414c844119190a6620385aa821718943044109813e286c02f81090216283c2ae8b468217017c0318109013e146408590311485042e084809f00c6146460b410980c6066c02f81bf084a46241a68109251e05842c184a122ae4e2c3ff950b07ad018e04f8a1b00c60bbc14c4109963e1af42d7809f1436017c3668a0f06ea0c7c8cc82d7107a1a5c419821d0e224abc220806305de2a5a04fca9d0352286c02f8317021246d450d805f16ce30d4646840d013e142408583f68213286c02f8401021210dc35e824316ce30d4646809f0d7e06dc0cf877b198614fc2ed85ab0ae630e2084c1a900be16bc0478b33168e04241848a9708721fec40087ed227e147480285e316be14d423b877b033d10de20084368a132be40be85ab0b62197429f819f0ef6330a21bca1b00be1424293843706122ccc61a8c17073e16ac5614437882e1a5c02f86e310c2218c283913f1006067c80284370c4a15ce0858af88a4f017c29f8535033e18945b38c35191a330c04f867e8a1306a450d805f062f023c5998b470612142429f8b5f0cfe1dcc18b451980be0c246b991cd14ad0bbe50d839f05de2d9c53a80ef18690bbe1cf8a1b0d9a16bc28c8a0f06ea4664422883f10062174599839b00be0c7c366868116221b94177955c8a33146402f80ef112a0174a9181668a33017c521831f0a96142620b852729f10a660d48a970532023ca9289f685331a84adf406380c6378a085c05f073e0f941f5866f1919042608a84d1073e403434e8719107a20cca8d839b1621018e0d48a1b0e7e1b340318109152e27dc0478af90d4202740cf886515ea169440241098212042c14c8895201a01740b342998212042c41d9041107241ac02f8895141e542452b805d037e0bd40b3410b8352023c2b981db251e021c09a860b061d042602f8109201a20e4835839f0d3a29d4a848c111919042639f85090b7a05c416991870212146414c810a8a130e7c666410982e24f6c28c8485002e053c08444d1941e23bc0a78b6280c7152c0318821108a40348cc92d32afe161c2e38509033e1344350c62515f113461cf8ccd138a0172031c54b00be0c7c50d87b50f3a04b405f84d10e7e018a2aec55d08cd16b62d783e5066515ce0b0817123062d8a031c1d703b606f400b835500c61ad2268c05f152e54247778ada88270c7c1848a4287e30c1c61941f987d60cca0c2ca6d02c21ab202fc185037207540eb804300be07e426495470671017e0d483f1194e06140dc81d502c2268402f8ae5049e147c65184612495017e0d483f1194e06144d081b903aa075c021805f18f2068c20081611436315448f87090f410fc60d48185143631544d085330d6e18942b98ca31e86118457285d907e10616209844f03521a848788ca5082629845a98185193e216c422879d18461344a574185830a104a06bc0d70b5a0442209c1a9184606a463c86a114c22d4c4d08655082641ac95e8839033e403420c8ca321e21804abf8ca68d4306a45a9808f194e170c61181a9011e329c39986010c4a3d0c0cf846129c107e60d485a7052607e464f91ef1db515ce0d489a10ae60e7c62a457383523294a838ca31e861a842ec883b20821a9453086a316a6118c0b085730d671c4421e46a38352176435146a583520ddc00f46a38e0a308a350c1a9201a328a34ecb6706ee29d2304c6cd033e159c527451f955e45bc231810506a912563a18494899b182410743ef8aae45a428f8485099a07520f9c20b082d07c607283ee802b10a439f81b9032a0b2c28185df0e4e09cc00a81f10af207ca2b1c1a91b4115762028b32833f26ec0cf8b610aba33242b18af30d3a121c9128cc48d3b06a42ae8cc9194216bc0cf8b61037226ec537869d198a11ec66385670666119c1f283eb0802321caa580e90c3e148426a469d8ac62bcc2ae92251991158e2ae8cc9033e2d841278463230a33122aec1a9033e2d846508601198a17642b18af306ee29bc1cf83a71862318c2ae8bb08ac7067c5b0856312ee318a2b1c601204633120cfc1a91942067c643854d87ca08aa0cfc1a9033e2bcc0be844f198e1a74664808f14de11069478161079d067e0df819f199211042a68cc4833f1a840cf869d15e5067e0d481bf03ba32842e18cc7236a10946188c630d46067c1eb8a6f021e36842b146a38352060c6508309284e538c9e646a183521a84650469d8352328434e86a1881a30c234ec1a902fa16c42e18cc71942454c8ea8c308d330f9408c45498352023a24cc6530a92126234ac1830d1b16c49e643b183520ec233cc309127108a61c190b70451085630d8214858f06a416340c9837203221e5c1bf0795170e00b8532867f06a419f436d802e170c1b6437788c6005c1bb467587d64f0a338c1a929790ea60d48671143e0ea4585808f173652f477781a90ce2287c33a83a916162e4c5c380e101be027c43d8b90875306a43388a1f121a))))) (q (q (q (ReplayFast.packedGroup 6 0x177e0d491d08b9f06a44d845c7835222422ccc1a911d5161e0d489b4867b06a419e434383520d0a2b9c1a9117d15a60d48ba68abf06a4654455d83522d52293c1a9195d14660d48c568a1306a465644d183522692264c1a914d512860d48a54892b06a45314487835232d223dc1a9196511de0d48ba888d306a463e444183522d5a21bc1a914c910ce0d48c7e882706a457544078352316a1fbc1a919710fc60d48b0e87df06a45d543d783522b9a1ddc1a915dd0ebe0d48ace875b06a455143ab8352320a1bdc1a917390dde0d4898486eb06a4623434b835231ea199c1a915b10c9e0d48986864b06a460a431783523092187c1a917150be60d48c28852706a460542838352290213fc1a91581091e0d48b5c842f06a45ad420b83522cea0fcc1a916b1072e0d48b44833f06a4598418583522a52089c1a918bd042e0d48cba820f06a465b40f583520eb2056c2171af9025607a90ab064a041c0eb804b066a05640858017015a091c01290bb0abe01fc4078094821742ac192810703ae24ec10e4095a1560c9419a80951a6a530c5c283810cfa165204ad0ab064a0254083c1bf0396044a04ac1a9215617f4192804b002e075c04a870f10d60c3c0e886f71e1e13dc1dd9546812b06a40eb801707560eb433980950696166207ad0ab01ea04160ea8849037606fc82640f58992412a075c8350c6102460488014819312cc00a409f9d6e3abc2468ea4811f025400a40878a7e50e44a2851c80f3005c23d4063835230b200ac0790029017e55784c906720ddc2d3801708321c8a00ac087002a018c02f8c8b16ca023c667809f06e2100c0648007049e332c2d781071865032602f8063013e0dc400a8c8b0806021c5b289c10192121c665832707ce447a064c05f00c629cc0478ccf0b6e027c1b8872d002a322c20183f106f5027e031808714362d92047c06300be0054645808f080a30ca047c05f00c60054645808f06e2027c1368006813f017c031808716ca0054645824f1192332a047c08700c625dc5b2408780c601e40ee8015010e001c0478ccf013b0e7c338408f80be018c00a8079191606dc2a48a7307ca3ae4619408780be018c03c80151e0101e603c805f06720f9c1154079802a262c20b83390456082c33d8282802b113c13f8079002a018c02f866f089e2d9477f8a7280f300540df806300be01e40038c3316ca0f5ca138cc119960794806819f1076410417a8625199d01e60e7805f002a06fc24a85c315f22d9c61a83d7284e330c66681e5201a067c41c86c52aae41ac6349137243e03b41f78a74802b109c9308063002a001c24a91b515f1005625185b1002a121c149808720160c140b0817922b6178a00ac05f00f2499c031833914e60c1c8ba805f00c6333c17c8371163e0d3c9128ccb01ba07142fd801501d501e60318c33092a46d461a406381ea027403c81050216027c031818103f2177c047818514860f3c0b09531017e03220c2c05f00c616c407a81810216041404e807901f6553c3ff880122ae44fc0d091990309023e031809d00f2041407a808f00be2ccc07d83d716bd07e602f8063020a042c04f808f0802109c21c83af141d018e08581f9020a109c93089f700c62bc42a180f500be2b0c20486cd0ad23f82031c09d00f204140fc83db037e018c30f92e701d507e6085809d00f204140df80f5011e017c5998a0f152e102418b861f02e207e218bc08f00be042c50780f5020a2ccc20481bf284e07e61dc8b628217027403c866f020b042c07a808f00be2d1c0828adb03f20a4c60b80fb190907e6085810515b6017c52b80f5200e2114401954f182d063e0ec8153817e0354064c0e5176e03b40644105811e042c5a3809d00f2017c1278aaf182e322407682d106121694642853f270a20e4422881b0f3a40bc0cf916f020604141aa8a5722e2076a04ec10b039e262a03cc10b011e017c03c809d168e18345b1818f141e0fac0a9418f8352023c0858b47037e11a40ea8b5f003e058429f924b16cd054e04e808f02162d1c3068b630b4a0ccc02f409d8216093c93084271912169402f837703f2295a03cc10b0d9a017c03c809d236a45d4312840115b6325c1f58152813b017c18a808f0d9a027433a8b6280f3023c03c8a97011e2d9c02f80f5062a0be4599407980be0c5408580f500f2323456d82f9182d042e085809f031d0bbe8c59004831f0bbc02f818f021603d420183e5069210cc3bf87ff14ea09b40158833049e3bc2177c10b0766018c3668625082e027c0cf85670be614d4241941d1f39063e085805f01ea100c1d9808f00c6283c233867116cd042e047810b00c60ecc3388b670b5e017c08a80f508062ccc18482f9152e041c268410b802e0a4c0dc805f01ea100c243810b060a16c42f188451006508c333410b876603d4031832706ee550c2f98d99158503d604780630d9a2cf408580f51892017c031808f167a042c1498c610a7e25c42438c651f5a21144018c0d0372459c333410b8352018c526808f167a30340858c49084e49842e7410b80be018c202810b07723192085c05f063e018c0478b3d049e2b448c59006811f06a4031818f021629340478c6900be018c31284170486067c34b86bd181a14d42838678831f042c02f818308161fac177818f15f229d44e2814f199a16949139153036a) (ReplayFast.packedGroup 6 0x8c09f80cf05020d42067c52500460254006813f07ce08ac09a80cf03e60b6481d863d03a10f9e3cb83e6804702540068525004618dc37683e7a15612ca1a8d3970e0627ea16cc35107d614d416c435187d60b6429f855e804707cc045807f0046075c77781bb0542198c0ff867702e5025608a833d0ac619cc292809506a212ca1eec33d04aa095c259433f83e60cfa1ecd157092e4a940ce43c79b16357c4ba8d7e87870bbc00343c18bba0aca108c79504210efe2e080148733091c43a83ba86fb09344a64379817e076a1a9ce7d1d5e1b8475b43499a560a4420e8fe4862b008c0d341f3802e07ca017c02f0b4d08ee070831504760caa18ac0e103ae17fc3c542df99e238042488e088093038416f850100921482178cf8d09223e52024c37900923ac428042df85be038481c81d685bf0134758852085830d041a9824104a10a6604a8562851740e426a81d88507069c088427ba902076a11cc4b50029084e07080fc83fb0c7c2d140d9879a03641ec4189858218ac10e416786a633fc1af8d0682b70d8c291413783b604dc30d93892152087209bc1d7026e3bbc0c44147828e045c0064137837e06f40ed8da30c36181410986d904ed04360fe80548207185426b880b0e7903f606f8281272d036624884348177189c27b80df01fa4e5a03cc1190836123412840198966006400a402f802e033c06c80cd026a040c27c81b901c2037c76981d52656178405d400d801a45540178879001a06fc7778443001a06fc0ea92e7084a00340178eef0b2a0adcab0402f80f2158c00681bf005e075414584cc80f3113c006402fa2aa0032015c62d026d0046806883b10322fbc0b0853910de115c3888618801b08e40ad810d0056003400b801100f212540f4802f02ce182c4378014805f0754a1482df0541004600b8011001a00bc086802b02e2059c38c81611962410441d8239092a16a49259497078e106421b4011801a00bc086802b02e2059c38c8017047200441f2827b0372147c02f85a70aca007421f930d14f109ee00883e5001a00bc086802b02e2059c0b082390bb22e0c9258a110a7e14a450b8419142508e6006810d0056056c11c80278786039c043827b0a5a03a4290869b0baa13ec0ed84fd261a437c22f849d094a009a13dc013001209ec0888eb10d62087213dc73904f64c3410e42398786043401580e700120a0c39f82390a5a03a4290869b0baa13ec0ed84fd21be127435a42398c260cf4088867b04710a0e006866c82b704340158017050605bc0c6815b1092043401581ff0c360a0e0c582a108a2075a0d0c1b9091105968929460821b066c03c8417001a00bc00885c7021a139c19c82830c9a4e8a006c6010c4a170c21e81670e2201e41e0800d073e491401540798a9a00460b2802b002200bc300843d222e059a008c165005600449128a4902ce01e452e8bd1002a16e41be8bdb14b220f428e4011894222340b2802b244a059c03c8a5d17a20054008831507d6158c1a04011a58e16e443c801101fd059644684a102ca00bc0d08a491e6e282c02e8167201a20e441e906b10660a640ea81b50e324abca7e81e08533059401781a11492223402e84ea834312840b2802f0fd6282c231824f0bd105964468243082e0e7c3128533019619c4494865f074e118c31f8a21035a531c49240fb8076076a068c17d0d1902de23e8014810f05c42de91a90c8500be043802f06722a22043c22b07d61322017c4c9005e0fac05b8a5f0692021c01584c914a600bc18a944309be10ec9e18a1902c220040b3850303b644fc32d8589002902de1a48087005614142644087899200bc18a834900561b3405b8a5f07ce3bb450c81b9259610a46b486bd0c82158c04383fd073229f45bf83bf02222a0c1fa85f90a6a141c94e821c816f13240178315037e109458f859503ae0fac3418340805f0d2401585b10d9a132414c8a190372126c52f85030bfa291c13480fb14a6065439f92cb1ad20ec435e80ed016e08b41ee8839107620f441f87d5103641048ab885d05e2068453e938b060a217c0b3816501a200bc2b841a181da16c4356816116fe06844448a8281f716c426481e701f61ffc53e915708921ab224dc349005613241d9849b0a0b09b4529449b8d9a0a6450c81b90992065439f8d690bfa28dc05b918b07bb162480680152166059a14cc34900560a6452986cd0992126c52f84250bfa291c1ee89e68937468c2644299869200ac264840b0cb205840ed928f01d2297c53e853f05310d2636684c909362114401865d0a12294c1a48a19081614121a4ca53114e487428f82d10be6297c1a4801d0aca3a1232ec49b108a200c264831529f6132420092610cba2862284cf371432126c42288030992142432ec40d148d126e2c4900d0935142636685058bfa10e4264449b82ce005428e958514f9112e81e8014878f0f1c24a854b0a11098e07482cf0896153c168810e81ef206c29480f72b5249d424d8504835306a4131435183520d42138c1a904e10cbe0d4832e8b4706a42d141d38352074a318c1a91bd904360d4810c801b06a400640f3835203ca16cc1a905b10f1e0d483c6832706a40c943c183520f02306c1a910a1007e0d4801e814306a4050446183521182305c1a914b518260d48bc2882b06a420a46078352181a2fec1a91549)) (q (ReplayFast.packedGroup 6 0x2dfc66d411f803a140c13483db068e498400385b105460a641b8818122ea0a9413a84090b0a079c1e181a50e521fec08f82f30ee10a96151801d24c2001c14c830704eb311462c802305320604499810f17b620f442d900518761494074817f04e90a8e2e7801d01ae04d412b8664853f1acc881429b80460b4214cc02f0039045608a8d48842704541094097822a025a14ac1150ac90a4608a895682a304541a1400d82a200320a4c149001905360a6800c82d305a4006415582aa0032045c08b0019024e049800c80ff01fc006409181220032071c0e30019037e06f800c851f155c00640e181c2003209ec13d001904ee09d800c828b0514006413f827e00320a0c14100190226044800c851b0cac006407d80fa0032080c101001901ee03d800c827304e4006402f805e0032131c5cd04c507060b881c082bb176c0ae41c98392110a024c049023102b6056822a85170a3c1e9411b8376046a144c0230cad0a16341859e85071ebc1a04281953a10c2122c23b05150436086859c843708cc10d41ef848a0892007c00f03dd050e0a1841e84eb008c297425f80460f8212dc23b09f9095e011887884ab008c19c41c980460722129c0230be108ee01185208413008c104421780461712109c48b0acd0846245846a83cb122c23841d1891611b200ac4b70029071e2578014835f12c400a41a788ca00520d1c5530029064e2538014831312a400a417f88ba00520b4c55b002905562aa80148117022c00a414f893a0052049c0930029052e3308014823b129400a407f80fe0052041c083002902360468014821f16e400a410b89020052083c47f0029033e2df80148177005c0d185a6815715ac2b7406d804613ba00fc14f0019007600f80070156007403680cf0216180421e9117020d007e055800d003a173c036801f019e042a055c06d003a02ac011867f032502ae8da86010802041ca53862508f5007621e80230cfe1c4403680bb003a033ca9385af060a178c41e88451066200ca3e917f06e22a7460f401d8176005c011867f0e2201b408e82430e361c7c35e8363003a007c003910300ce31040f28cda803b003400e8565021e4a04055411d804619fc182871119be3c8c986886d082e05842e2820510921f8497f9531193902ee00b80230cfe01b439084f5026a1b2435e80bb19b231140f28cdc8177033c94080ba816303a4290869b0e2221b4263816108aa0c02036c06d169e153410b406d80da02c45ba406d8046035c300862516da047421e8b7316e200540368561095502c654e83710e5a02c44208b7281632a741b88b3711fa085c0df85d7004617ec0a5800702e2105c09a8551016254c20a5c72d0812205c5e2800d07fe2c2209ac023098a105a099c0e90a420a2a091c595079610945c240fd85f6071c11f8f1a81b7008c34d40d7804619fa067c549001902ee08a81dd0aca007408780ab987e03bc6ee40759b7a35446fd404d899e18040118075099e424402682c3015603d40ff946b00460fec43c8420809b008c267804d0f8e258c84885b903fe02ec0d780fe8177424424e802300ea03d402684cf03fe1cfc10e90b32096065c1d182a481730a7c14b40b38296003203ac02b009a133c84880b9016616e411381ff285249640d98253024609dc03a8146816751ac38e822703fe008c2f882bd05860a341d0847f285249648668147004a091405994170c8902e60b884ce815f39ac1a0808586be39ea015c02b0082008c5a18083010a05a400b88790049021601580411686020c00b82a103a900ae01580410312010405792830e4215d41d88023002e021407f40af80560872055d04b03b502661c383848057349c24f804112be00ac04c904b0046005c39080f507f642cc72392631241026600b802301320fec8598879032102662dc8581002e008c2e285f101ea19ac042825f0972055401281f120ce0b12015c0410046133c848802b057a0b0c15984e9010a16e40ff802301fd00ae848821d0f8e021482584cf0b7207fc3214023882e00ac01182cc812b12cc00a809501320bc469c4099891a124c69b4095896600547ca8d3b091e3e3a024ce3f052a39ca015d2ff00460a6c01187e90b39008e011802b015605fa015c2750047008c057836f004602bc0d340238046025405c81f3027e038401582850e0603f405d8629019d00ae05c80e1027e025401182a30056026402440cf84560c4425980151a560a2406d40b9867a025401180b9019e0a8c015804904aa02661f3801521220262067c0b9067a0254011825b050a1c0c011825507ce340400a90911fe212447f340b9867a0254088825704aa02e497f80150222008c02490ab01330d241154095812a1be4306409584220872024cf6b1fd60a441ef402b82661e5c1514023804600540158547001900ae20b83150056105c0118015009218743138095027e05fa04ac22b012a02642478f0505123d9a04cc6a9045502562cb822a809300ac0f98417042605fa015c417009207cc31487a905ce008c3118e4521220054017802b03a6181c04c4049882e07cc011804904562dfc1f58460809306f411d82828047008c2928049012a02e406b40958092149404a80b985320f7204ac0490046149404a86af0ac5025622281108093008c2928049022203842cd80b88047149404a800d03e6) (q (ReplayFast.packedGroup 6 0x3dec8de85db183101ee07085f701c5014e2d8919903f5009e1938027004609540038053017e03a406f83a3069601ec0d081ca80f7150c0079007108a1e74a57832480a7014c0e5800f02fa095400381db0bee05847bd83e9079e176c29280e30695014e013801b837210a496581110035009e011800f07560dd439685b704aa001c87080530866043c5ed883d270a4664802834b01be009a029c00f0e5a43840c085b706ee40342ec87a5107220ec41e8e11103220cca0f92030c96192438887130ada036c10e834b0d2e14fc029405f838e00ac00a40278a4a0912009c6bd05fd003e06e800f00be009c338801300f602c6127809d85360b3202fc0dd001e0e7c013c05f002e063404e8087004e02c45a68aaf0b4e147c76a409d802e06b480688450f3a01ac009807b03b6075405f803b0542020c2a3813101030c7c0fd405f8026054c62980230532313c806883d1026095c8c2896900f6076c0ea803b01d206ec0128c4b0106020443b83a8801f037404e801302a6003c14c8c4f0026054c007807b0bb2403402f88450316200c8bf8c08801f003c073810502c2079c8c18c92820b039c0078023031a01ec0ed81b3073603a41df8b9f1926151c4eb40e7820a003c0c6801300f6039c26e4105801e06340738a1b16a1039e8c187a702c20efc0d9400f831a095c00b800f004e02c450d8b4c801f16f400781c0804f008c03d806701d2009c12a8151026d02c600b801300f6134c42d81e9108a200c8bf8c1c813b037404e839f0162077433840b180f6176c0098153073e017c59c409d81ba004c0a9809d073e2ce414d8c4a813b077404e80dc80270c9c00981e908660d2c0828023016205840ed80e501aa0fe41b681b3034a0eaa058c013064e07a421986b310d9004e082832701ce002400981c10866008c0584105864e021c21981ad0b4a1764806883b208202ac011832703b6075401d80e905420d2c0418457066e106a043c087230e05c4113810484b740bc0fd40dd81ba07ea11dc093028d037611d80dd152508ee199823b15ba1474422880319a103761998153159a08ec06e41119ad206e401180db0c3e4b2c42b8fb505aa09ac088423b804603a411d80db03b613ec0b0857b03ce2b7a0f2cba115421d0458641e382a62ce4a0c91e50b0506963d383be831f479421940e38046038c12d418b8396054c59c407b805e005c00f818b03962d340a98b3900f6008c1cf80df16a2076c0b0924b0a4a00340f9828d000e230c586407b831600bc0e581531672005c00f8b4d00f602440738b490f4e0e7c5a8418b82fe18bc0bf81db02de17dc00b801f03ae0a840c5823b04b6036c27f81690c5607920c5c017003e0c140bf818f02a6062c6278067073e326c2d785e3107220ec42281d720d6200c0da8c1d081a03dc1c681e3192a2e840768485043d062e0ed816110da1c440c58153230606946498c5317de1cfc1df810b0b410696011839f074e17cc09b821d057a0cd20c7c1db02de058400b801f0866063c06b834b04ae2fbc1fc8355077e042c0998525249648d41d584550ea208e20c7c01f086601ec04880e717de0d2a0a9c153005e063c162818f034a1fac1348ae2831f054c01180df002e00bc00f81db02c20694168840b0fd6063c64d42d1969a31cc5a841a582a60692151c2f7026d063e7a081d682a7054c011818f05460bc416c805f05a20c12178c40b0046063c1788c9b077207ea178c40b05cf119c0fd42d996a20d145a642a38046063c1518152831f054ca83818f05a2054c166c30500bf2abc076805f0b4e001c05f854b063e1a420a9c25502a6001c1668ae319d2119a166c601236a2b7c20083b885970efc04881b283cf079c43642c584d22a4a152c0e908dd0a8e1b98299802e021c33642758b86001a134c25502a507ee12a800683cf1c4406d41c582fe04da0d2c02f031f0dcc338417f8046037a0a9c007023e008c06f826d0b6206040a9817f081619648a991d502c207640da9227183905fe0178b4d201a2114401954f165d054e003811f0046037c017826d0302054c0bf8b49048a14940b483e917a205848f18b5082ff16c40c093850a7e20f41f4816123c62d4439690e1021e2f6a0a9c007023e008c06f826d0b62102c3f5865902c207640da901320d620e49c28589021e15fc0bf86011925047e0118007063e152c17788d9000e152c18f82ef08061024200811f129e054a08fc00703020f3c0b090c0803b06e4011818e800f00740dc802305a207540b0811f000e2abc20b9417002e085c17e4195a2de14c208fc01d023e10a41b882a3053216c40c092e107d2455c0ca87ff03f5047e00e8a1b023d06565408298823f065414c82a3003a49840038371023e46d47798c9c832b0a8c00e9261000e09b41b84133802a50ac0d7411f803a498400381b905460a6408f81950e7e4b2c165813306320c1c5c7839d188a4894620938b038a0d7430f8579148904ce00e9261000e047c96586bd1ad203b42d89175034a163c2c88133200a20e441e881b106614340f387490e22036c06e41e7803a071466e4133803a45d4930800705321504099922522063364388835c834b007493080071ad203b42d88299034a314409941a5a00a0fa442281610f3a45c4a984133803a0b2c29281a502664e2a0d2c2990a6e150400e81b900ce) (ReplayFast.packedGroup 6 0x1e7441c906b0c620124022817b00e2039406a80bf001e01546ee812b1f6a01bc75593b705b6393a02ac0ed019a0fc432a830e809307f40e24045806a04dc01f80e90032071405f8697056e0114003831f061615a4318851d0bb638fc730883b1032142c27184bf09823d540fb4045826e00fc15b801904bd00fe00c81c5006a04dc02a820f00920c4c86a8631037e14dc5bf8476803304dc30d80190c26429c15885ef1a6a075469a8b852a6e530a00cc61b291604dc3b78019052e3aec1af8e888033186ca458137003200fc756835f1d0900fe14e80d501be07fc094812102ce00fc6ed835f1bc1006610a8035026e1dbc30d81ff04a202e408c87c70c2601e400c841b01be0354158808509ae048401f8dd501a602a201fc09b1c06015c08d4035806a08b4022810d0b2600fc030822d00f500fe01a804500b605ec12e803e80b708b4039876f00b501ce01a803f008a0974216403f845a00fc492807b19fa01cc003831d01a101ce116803f006a025c0578925044201ca068c04504ee08b408680de816b2c7c00740af807e0c6c12e8034812f08b4022810d006a1bd42c9407399c233f43e6800c80c3018411882351c6d018601f87991c950116022805b807e0c6a022c035045a0ad409b403f806a016c1168035008a00fc110814680b718ec116922c808b00d431d822d245a559a01fce5b006b08b401f803519ee01843e4804500b6434406e4045808a01ca042c03b00b6080406f81f10542025c0d6815f036206ac1c194d280e700d467b803f00c21f241be8035007e01843e480d100b1018611b822f1c81011602282b700c101160758035845a021405780350ede18a4022810d089a09640a34045845a0acc02c86c300e500d601a80af010a011403082b106fa0162030c22d026d01160578085007e08b4160804504ee051c05a930b214601842fa910d2ac9011611680452916059c12080e71d6900d61168034815f00fc04280db0f82038405780e301cf0d7c74340e3846e0d7c7264085807e08b411280db0f820214070ce55046e3ad2042c22d026e08b43e3803f008a429c2f5808501c2036e06d824119f103862f785eb0451036e72882351a050216388803f045a02143558d2306d602be1ab823704a102160ac81ad12a250241d8403f9cea02144de8e4b046638dc01f822d215208cc71b87c1015e08b406d87c11cb2209c1a0800f1aa60edc1c08e6e810b08b406880850712016406d8cf700b6434406e80eb056e04da06ec2cf05ca01ba06dd3c9026d01860308f5d1ea61a4c0fa806f051e001a042c0d11cd60d0411691e1044633dc004948b01090346116838303de478467b407b8ede04da039c2c3028e00fc276406f872e1c0400340598a2a009e1d2800e803702dc0aa81ae801f009c0ed816100de0164017800f0036072c1c9843280370164037802f001e006c14f8b4c8037003c00d802703b60584116813705ee01bc0688f7b081a176460e402780b205fa00dc073003601ec1ce8059005e009c0078741167101ee00d839d00b200bc013801b001e0dd4627841503c501ce0078059005e066c0f2806f8c02006a02cc0270036003c03d807300de0ea44bb801b04ea01ec007807300de2c3402c9007107241ac0848b8880e7006c13a800f00f6009c03983a900b20c7c68280ed1ad2016418f800f0a96401c422879d026202fc41e91570b6201cc03d8b0d03b605f487d4073801e016418c8073200e152c41e884522ae1e740ce80db026101ce13a801a80b3016406e843280b30164039834b001e16c4a38883d22ae15042ed807b06f601bc00d802706ea1cdc2dd90f3256a05e40b083d927c2053c54340dd80e60d2c00785b128e220f48ab807b050e0dea06dc16106f10166039834b001e150403d837b00de3404007801b004e0dd439b807b03360a440678059012e00f407d40738046003c2d8807b06f601bc0cd80db0522151c6d6883d108a20fc409879d10ba03841928073060611a42a7800702a2037469c40e19b5a21143ce80ed15f621c400382f704c50376366831d0ca6126410984750dc9036e03d837b0036003c06d8afb04e9036e076844b01e501ee00d839d004e01ec00d839d0036009c6048275004e003c2d894711072206c00d83d10c4a3132013c0270b86006a013c153004e001c0e5802f0036003c2d8854b200a20f48ab8187031e4b82013c37303ba19c400dc02702a6006a03dc0d71895006e00780db02fa006c01180dd01be076c0b08f7b07d2176c292807b1895037600d802701b6003c6b98c0881b7003c01380db003603744b48b3904aa00bc003831f0027152c8038467107a10044199157003a05849588711043a1a5c10b825300260b5a06ec153004d036e00d802702a6314a00dc01b01b62d440138c21081a03740b08659001d037606d8c210036036c5a88027081a003c0be80d71926176c885883920d607840da81d481b707ec00780270b6e035c00d80db1692521c41f885d107a455c419853f11ce008c39f8b2f06120bbc20081d30d7a0b5cae08697161a087438894d7256205740b08b4b03aa1b1c0de81bb054209f40f8820d02e5036e00780270046035c0be80db017e037c072831f1ae624cc3c083cf176e30644a78b8902c203b4078832303aa306c03582a1016e087a06dc00f02fa076c0eb8161036a)))) (q (q (ReplayFast.packedGroup 6 0x35c18b4109817e0112009c0d70176000c0848c6f002616c42f38b3f107a455c090410983f6035c08485b70336000c09485e708ce20f420091570242049c20280a9018a04ae0348422824340c409085828253035c0fd81032596144c6b4410981ae07ec18f800313a216c42f3883920d604245b784290039042606b81091879007600e81fa8177000c757401381ae07ec18f8973002631ba00ec0bb0039049e06b8b34824b035c61e406d8e36052c0364123821e15fa090c161014d0226044807d023f0a840eb411d81be011208dc02301be066208cc0d7016e0efc165809102de04ca08ac007009a045208bc1652905045600c80b28223050409b403f8d9a00fa04dc3b3013504363668114820b1b341de41038d9a0a5207dc3b30d9a047a007c123001d0046008800e81e7487400740f1876619c2075c6cd04e103a61d9832e81cf0ecc0e940cb8d9a032a072d189001d038e36687fc81430ecc05040218042003a070c1cf001d03761d98dfc81b71b3469040d587661052069c3b31f6903468ba800e819b209c00740c5a716003a061c4a3001d02e6a98800e815f0ecc36940ad8392003a054d267001d029e947800e813f2a7400740998766215a04bc6cd206d023636686ca80f30ecc13e4073837e003a034c34f001d01961a6800e80c30ecc21540478922339a020c273001d00fe31a892880530efc04881ae804f3bec115402599aa03bc0788c36801744340074007800e105a004c0d72095001e278800708e609ea003c00b000e0afc0208009029e189c0eb85d50aa2005c0ad400b800e0afc0048025055a08ac278814f023a0bac2d381d7037a029c0df81bb0d26009c42c870d01320d62003c009034e01040d1800709e200a401281930312013400582b72702144401f80471da6114a023c26703fa3d2c7d18d411dd63cac7d483e30f55002e00484f1004a0624026811700161792020c02509e2082414a403f80f20bac375817a805300240c98189009a03f4004822d029e04740144025801205540a78189023a013401780df004a00a4146803f085900a61c88064804b002406f816903b6412c10e804d001206240c980df001a04f414681db009605a40a7948102e205b443c8017004a01a40cb866a801b099c09b400baa8a1a9a004c00901be076c025809f0c4e0032004c0730012002c01480470c564552014c04d059e1a9c31381cc80170024030804d0016011c2f685b50661002e004807300c2013416782790c4e174c23780412aca045a004c07300c21be437980af011a02a431582b90aea011c23781d912f6002400581b900510236026808d012e05ca054c0af00c21be4039804d015205cc056846f0096076a056c5ed10f209f2054c061065a461c057800f0152050c02385150bde530c05640af80c21bec1968eef011a011c31591870d7615dc16383b0815b50541d840a980c21bcc05381d708b6011a039c061009a0dfc379832d00e5029e0df81b90c0d01ce074854f03ae06fc0dc80730c5e0a4204fc2b9043900a63498028808f011c152409b9ff60a04215876c812f0744108800b21b5023602380e903a10216315807b81ae11ba03cc513052901d6213800e80e740a40144071884a003a026c0d7009901be9fa800e80c3035c08a405b802e01b202ac03d0a35009e02a802680af035c10340559cf20edc1da8f56807f3d4c0a34039811a00e201dc0b7099500e60418024806b1b340a8402983a6181c03a401987661792006c4f108dd000e2a581fa80033abc0008e7d004600640018129024e34246be803b01d2003475b8353006a001c15b82c30cd239a47238055095a093472b400d9cfa04a41328d088007000401180df0332003401f814c800300e40f980011a12000c02b8d7d029200a479d8e69015a029c14682bd018a391c3c8878d12b21e1c75b861d0496395c89c826f00a2213475f863503bd015e01182be800700e40f980070006015c06f40039d5e00e40f980071d7a1b6c75b80011a1208ac6be81db0bee0a9c26d84fd051a000c3c890810e7a3a94025904b0c423b0485383691c8d000601c822b1d5e105c09f8d7d0272378c0528e451c8e18dc01882ad018a39a43c880011d7e0da41248ec11cae0b8c10d8eb70c6a0bb201cceaf00460184757803900b635f201ccebd004601bc1158eaf057603a41558e471cd21a1c01c8d0902060da47528ec1209601c201cc0230576391c06a806f000e0cb411580391bc620947018ed5032a01c61b38e1c80733af401182ab1cd21a1c15d8e470c2e03a403780071d5e01c475f86fd219e0ca43e98ea50efa111c01c40718de2092475b840f1cad01be75786cd00de030c75e86db1d6e01c4130860880e335f4279812503523422037ceaf0046018634b82bf0f5a016e0ed84f3024a1fcc684405781861a0c79340398c2e135c01c405588de027a024c595001d0116777800e807f015c319403586a61c1c0034019803200d409b81c5007e03a4022817b00920c1c02a805b0a822e3202dc699001d01561838b8d0a82046471f842f1d3a0f541ad8e84809300640228071006a04dc01f80e501aa03a40e280bf0ad218c442d8e3f1d52211430b879d00920ecc1878055025603b407780cd07e1015601a813701d218c408c8f4f0f7a1fdc1f64049806a00640e28137007e03a42b4885b108a) (ReplayFast.packedGroup 6 0x26757817f028a046c0448136800b008c15b8009000a069c0058611047a00340f680dd005a370c6e580071b7e07dc3db87b9213a1f7c4ba802b1b2a36f404b863f00e20554a3a8046805b008c0058611000a08f400681ed056e0e52015c42f05ba0c82006c02b001a04ec6f1402b80460034003864700560b7c01182b7000a069c005823d001a001c015803102aa025c67886110f5600b43df878900ae01dc0288d608063191c6778dff1c0e358c06089588057008c15b89ab008900360048eae80170024757800b00560f0471e800d000a008c15b83c1006238cc0198d6680630f04005813b1ba500360058023055a0934088400b800a069c01182b707820ab4323800b0062001c17481471e620032018c005034e008c15b83c1055a0024018400b800a069c01182b707820ab4004800b006302cc0268f0c8017001401182b707820ab4323800702aa002c01880971a1a01046758d1119c6342c019c03312ce42d2020c647105637a402787830f0a42743c790b5078d00c60d38f071a2a379c6c78033048238e2005c023056e0f041568068800b008c1568005078238da002c023055a001415b8d6c800b008c1e082ad0012191c018804100160f4c04a8d3900da189c3d5823f000a1efc3c4807700f6012c024400b808218441e08023055a191c003805b00da028c005406d8c22191c4ac81c310860d9c1ad836919e634c469f81590706431a005c023055a010400380a5001601b4738400b87821a3c01182ad0c8e08b411f815b108633b40aa930b1ea601e4005406d814a00143238023055a0104036849119f901b601182b707820ab40aa80f919da01a609b8267005e3d4a02dc5d1079a036421a80c10385010601182ad0682002402080a50782008c156836706b6016c0348df11c4e00f42c54069827637d202dc05b027637ac0ac8dce80b70a2c0ac8e268083008c1568611038608b40ad823301223cac323866b07621cdc1c780cf00821682004c17300b6002401182ad00d200ac7c940698012008c15b83c1055a05cc0b48525000602cc0268da91dd234f44ac80051dcd01360d580d300dd00260b9805b02da00247c88023009a0b3c00180de8013008c15482ab00b6167c0b4816d0a4a3fa40fe829706ce0da471680091fed016e0b9816d0a4a016c034806d03ca19046f980c70c06369a036c0030c8e1154292848d019201a4049833e80d3016c32384550a4a1234064860f02d205b4101806900da0aac1548dc71b1a09246c982330986059403f808b023d01b6001805b02da05cc307848d00d2037c6d3405b80460adc0b983c1055a183c246805a80d3000c26c803317e9016e6d58eeb0062000c76140579d8a070a024ceeb06ce38a2021c04300da10f2021c239008331dc083871b00b500860dc80030b4e095c0ea80bf008600840964025882e04d434b86bd02b9008607681ea803b030c0118049043a010434b821705fe1af40d840138006004c012801d00ae0b9c0104057881610240934021839e065a00ec01d080603ec17380b103290076040801d08120bbc17380f30329007603a8021003a03cc09440258006004c0128373000618940688417087a040c53f80dd09050096312810320520094702403782120702009c013006e015c0c9406582063aba02bc05703fe063ca83809d01e1015e040800301e6068409c80ef081a14f4084812c806f004c05d803700e6005c011808100060e7c05a8071018a039435e806703c6015c03480650b4a211441f81df0f3a2174323815d0d2e0334388872710da131c065862b02c202e405f81f1026212140358491077e08e205dc0030176286c0a68eaf020618940ca8d19025102ee0398071018a04ac07240378102000c79b8037230e087402b8697108a20fc401885d0176057201bc0170e22021c1cf8f370102000c03381e300ae169443684c71076211441f88030f3a217401b80bb8d7a039c21c4037806e008c040800302ba077c30a80bb08b21a240a9812f032e03bc09240bb901a215434f875b0d0a20bc0db81ff032d004e05d80130c4a040a01fc03f03f5009606b8024821b035c08681fa820b07ec06b8104820707ec06b810281f703ec0fd405f81ae017a099c0d7026500d601a81fa8057035c01541ff8b5a07ea075c0eb03f507f618681fa83eb07f40fd40cb819607ea0f9c51d03f5038e07181fa83df08640fd41e98e5607ea0f3c5b303f5079640f81fa83c7035c18241e19cba07ea0efc74b03f5076606b833a81b707ec06b80da83a71ddc0fd41d18e0a07ea0e7c4e103f50736aa781fa839720440fd41c9ab4e07ea062c0d70189071e5e881fa838b18e40fd41c1a95e07ea0dfce1903f506f6a6f81fa8367035c99541b185ae07ea0d7d2d303f506ae06b8516835344f40fd4097812e07ea0d3c6d703f5069632881fa8347035c2af41a181ae2cfa033c0d700cd067606b855c832f035c5b7419581ae2c020c9c0d715a5063e06b8c6e8317035c293418981ae14620bec0d709a105ee29581fa82f314ec0fd41738dc207ea0b6c6db03f505a636a81fa82cf14fc0fd41658a8607ea0afc0d716d1023604681fa82bb1b8c0fd415b8ca607ea0a9c64f03f505462a281fa829f035c1eb414d81ae2a620a5c6bf03f5050e29a81fa82830c240fd413f861607ea09cc0d7181d04a606b8ac48243)) (q (ReplayFast.packedGroup 6 0x12006c1f501d6037a005c00b004601cc002809f0486189421e80e325ce003c056859e8017105c039800504a602e404f8625087a06cc86380ac800f033c005400580060034003800502ce16bc9c3883b107a211482088330f3a004402280a70082033405f81610e22070465882f9018a51f4149401180061a5c00381670b5e4e1c41d88190bb6001402280bf09ca12ec037400580060064002817900460044003800d0bb631ac12b8013107220ec41e80df20d6204c0ed821d002a1c440e487290b1a1cb40f3806b002e15cc20983af0af20fcc0ba819101b6006a00bc21d004606dc2d59569080203b400b8771050a051a00cc0050046006400980de8033076c0018697000a008c003802d003a176c0e285f703ae0bdc0cc8013003e051c08081570c36006200fc07d007a0f22009c0130005007634b8005000e000c2ed82a30389005e02c809903aa06ec16440058006001c0b385af270e20fc42e800d04ae00440ee802d082e10f434b821704a60014a7c809b01421af436485ab02ba081413f813f02aa120a002c003087a1c4420b800702ce16bc9c3883d106600340ee802d002e1cb40e9874502aa00140308026802f000c0b385db0022003402b83ae8023000c00e8007001a16bc008801f002e011c043925f05f1007e14c8003003e00460018007001a00740b385db0afa20ec82085af005a00440e9925f002e0a4c001800704ae0efc0b385db0afa20ec820839b05ea492c0dd81610072177a00ec0230006059c00385db0afa20ec00a801d0532000c00fc00d02ce001c2ed857d10721f8c38b8406803b000c003800d02ce176c2be883b002a095c016801700ba0be468c80df0bee076c1aa81ad0202121410f81470a460fbc17b86bd03c1005600181bf03de1c4434b821c800f000c0b38eaf002a00b400380730a1e02d2003c0030046001c0168063001a059c0ee802b05a60fdc7d685a51076497c820815501be12f49b840158006044c00685db006a01040e88062802302dc0aa80ab00510036016800d048e161c017851f00c60eec09f8053108a1e74010400d800600b401985990bb6059c2be8023107220f43f18833002200740c292b703f2007c39f803b0e2206a43a380b7021e191c2d0805f002a0e8c0aa800d00aa075a01dc023043a03740e380b7021e16042d0817503220e8c83180bc803f082c06a92fa803b00cc0118599005a0074105804303f2007c8c3817105a61fbc38e872502d6003404283630075010e0018033003a082c0b3839b0099004601980490022082c00ec00302ce176c2be883d10660142008c0030066008c0cf8049008204fc0b3802d018a01c405a804b0152007417086c70022013415780b700850126001807302ce176c0c281d502c2384410580c5256e07e2019c017143600b428f80f4805b000c027802f02ce176c016804101aa00cc0158049075e082c02bc8750525012600181670bb615f441c87e30e5a00d40178d5d030900ce001804f0046037c0ed8161005e00b402080d503ae06d40b385db033601240b78017054200cc02d857d00ae20e43f18717249607e202dc003009e00bc01682470226121c0c181bc80af000c0b383af003e076c38a8406809f000c081804e80a3397c9be946d03f1013e0b28eae8057000c2ed802a805b000c028802d009e059c03280230082037c0ed800302c206dc2ed81f3107220ec41e80f722ae09fc978806280a3000c016804f02ce077403285db01d20102027c04f14361102027c003005a05ec50d8185048e176c2be8023107220f440d883300ca037c0278105033e096c0a580ed08f207a41f8828d0475013e1c58002809b091c1f88fad034a4b52025cf3703f100b60018167005a000c0b38065008f0634165816f077e02441cd8017010e008c12b80df06c204dc0858391026604f4a1a4043877e023c00a4035800610448f381f28067000c17c923524962fbc22a8063077e020c0214031806a07d47ce4015802a001c11c402d820a3aba009c179021a3aba001c0130046000c06f817d006600b40a7801f008e02440ed852502860a24018402d805a000629280008067004c0a880470066053a023c0130046000c06f802f02fa007c02281db00ce0584925818b006f0e7c078403382a200b6011800301be01140098003005e06740169004800700dc50d80130066053c029883d000606240c081871266019c087860117b6062a01bc0130066053c001900510722114835879d006d00ce009817d0066021c03340338026000c7d688391076211483590410f3a00cc01bc121002606740018655006d00ce23181610d6632c2009c013005e012c02391a30065012e023804b053e019a025c0130046037c02385b10096068413680b902c24b848ab87ff039a049a025c0470b6203143008197038e043c1f281270282072c202919b05de1fec3ff85cb0b9214940a187ed1066057c1e280b700be191c3a3836525d1011e00980470096019c02481930a9a0312025c04b106200ca025c047029a06841cf81970046004c06f918503b5011e01983730026011c3f58e1500ce012407881948093005c00f404780660dcc0788559032d0106011811c8067008c009811c806304640d1402d907241aca41812080570e64031401b81be03fc42c8148801b043400381228017006c11c81070119) (q (ReplayFast.packedGroup 3 0x1e003822a8007176c001400581020012003c3e5000b000c0038165000a18940324007805e00340018009005e001c0058023051a0c3c1f881170759002600181670046001c00282430c4a105c0bb82bd007e002407e400d801600dc00240078006002c00282430c4a105c34580e303663b2c0b38007020602bc2414007800e00148da800b005e0e74030400780060044002800f03ea0e7c00680eb02ce176c00580130486189420b86bd0d1603a401f800902c60454003400f800a002c00782430c4a105c21e868b0366076416482828027003c2148011800a46d400181670016018401780050c4a040c018400fa36a) (ReplayFast.packedGroup 0 0xc00481af000e038441f885d000a000401240098082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34776 : (runProg 6 (evenMask 217) (s34776,get4 s34776 0) p34776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h48 h64 h78 h80 h87 h90 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u112 := (R u48 Z2435 48)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u92 := (R (R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80) u128 128)
  have good : Claims4 f s34776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4748,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z5490,Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3984,Z175,Z175⟩,⟨Z1096,Z4885,Z1096,Z1096⟩,⟨(R u107 Z1819 107),Z5713,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2680,(R (R Z7345 u16 16) u80 80),Z2680,Z2680⟩⟩,⟨⟨Z333,Z4242,Z333,Z333⟩,⟨Z1206,Z5033,Z1206,Z1206⟩,⟨(R Z1995 u110 110),(R (R Z6773 u16 16) u80 80),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2889,(R (R Z7467 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z522 43),Z4502,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1387 92),Z5321,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R (R Z2204 u105 105) u110 110),Z6933,(R (R Z2204 u105 105) u110 110),(R (R Z2204 u105 105) u110 110)⟩,⟨Z3339,Z7652,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z4788,Z972,Z972⟩,⟨(R u127 Z1608 127),(R Z5539 u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2551 113),Z7204,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z193,Z4027,Z193,Z193⟩,⟨Z1112,Z4941,Z1112,Z1112⟩,⟨Z1870,Z5754,Z1870,Z1870⟩,⟨(R u126 Z2762 126),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z363,Z4298,Z363,Z363⟩,⟨Z1222,Z5213,Z1222,Z1222⟩,⟨(R Z2047 u111 111),Z6801,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u126 Z2984 126),Z7501,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4554,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1456 92),Z5367,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z6967,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3432,Z7679,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,(R Z4816 u87 87),Z1008,Z1008⟩,⟨(R u92 Z1656 92),(R Z5573 u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2616 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z251,Z4084,Z251,Z251⟩,⟨Z1138,(R Z4969 u87 87),Z1138,Z1138⟩,⟨(R u45 Z1899 45),Z5792,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u127 Z2815 127),(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z392,Z4346,Z392,Z392⟩,⟨(R Z1251 u87 87),Z5252,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u48 Z2064 48),(R (R Z6828 u64 64) u128 128),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u107 Z3045 107),Z7571,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4606,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1487,(R Z5421 u87 87),Z1487,Z1487⟩,⟨(R u107 Z2277 107),Z7023,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3496,(R (R Z7729 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1033 92),Z4859,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1770,Z5672,Z1770,Z1770⟩,⟨Z2662,(R (R Z7326 u16 16) u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z288 78),(R Z4200 u87 87),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1159,Z5008,Z1159,Z1159⟩,⟨Z1965,(R (R Z6715 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2859,Z7425,Z2859,Z2859⟩⟩,⟨⟨Z459,(R Z4406 u87 87),Z459,Z459⟩,⟨(R u26 Z1315 26),Z5278,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2096 u112 112),Z6887,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R Z7604 u64 64) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4682,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1518 u125 125),Z5455,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u48 (R (R Z2457 u16 16) u47 47) 48),(R (R Z7066 u16 16) u80 80),(R u48 (R (R Z2457 u16 16) u47 47) 48),(R u48 (R (R Z2457 u16 16) u47 47) 48)⟩,⟨Z3566,(R (R Z7807 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z894 26),Z4772,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1577,(R Z5521 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2521 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z4002,Z179,Z179⟩,⟨Z1100,Z4898,Z1100,Z1100⟩,⟨Z1833,Z5719,Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R (R Z7349 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4258 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1210,Z5193,Z1210,Z1210⟩,⟨(R Z2018 u47 47),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2921 113),Z7474,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4516,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1391 92),(R Z5329 u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2213 43),Z6939,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3357,Z7656,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z4795,Z986,Z986⟩,⟨(R u127 Z1617 127),(R Z5545 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2555 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1122,(R Z4952 u87 87),Z1122,Z1122⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨(R u126 Z2771 126),(R (R Z7384 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z372,(R Z4316 u87 87),Z372,Z372⟩,⟨Z1238,Z5218,Z1238,Z1238⟩,⟨(R u48 Z2051 48),Z6811,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2999,Z7507,Z2999,Z2999⟩⟩,⟨⟨(R u92 Z594 92),Z4562,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 (R Z1460 u90 90) 92),Z5375,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u43 Z2245 43),Z6979,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3439,(R (R Z7686 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,Z4838,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5654,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2633,(R (R Z7307 u16 16) u80 80),Z2633,Z2633⟩⟩,⟨⟨(R Z271 u14 14),Z4096,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1144,(R Z4973 u87 87),Z1144,Z1144⟩,⟨(R u109 Z1925 109),Z5799,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u127 Z2830 127),Z7402,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z401 u80 80),Z4360,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u26 Z1255 26),Z5260,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2068,Z6851,Z2068,Z2068⟩,⟨(R (R Z3075 u28 28) u64 64),Z7575,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4624,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1493,(R Z5425 u87 87),Z1493,Z1493⟩,⟨(R u45 Z2300 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3506,(R (R Z7775 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z1042,Z4864,Z1042,Z1042⟩,⟨Z1775,Z5677,Z1775,Z1775⟩,⟨Z2667,(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z293 78),Z4212,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1163,Z5014,Z1163,Z1163⟩,⟨Z1973,(R (R Z6732 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2867,Z7431,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z486 78),Z4470,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1325 26),Z5285,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2101 u112 112),(R (R Z6918 u16 16) u80 80),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R Z7617 u64 64) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z764,Z4734,Z764,Z764⟩,⟨(R u26 Z1524 26),Z5461,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2505 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3577,Z7827,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u90 90),Z4776,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1584,(R Z5526 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2526 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z4010,Z185,Z185⟩,⟨Z1104,Z4925,Z1104,Z1104⟩,⟨Z1853,Z5728,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4270,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1214,Z5199,Z1214,Z1214⟩,⟨Z2026,Z6786,Z2026,Z2026⟩,⟨Z2946,Z7481,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),Z4524,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1395 92),Z5352,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3375,Z7669,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z4803,Z992,Z992⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5552 u87 87),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2579 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z4957,Z1127,Z1127⟩,⟨Z1885,Z5768,Z1885,Z1885⟩,⟨(R u126 Z2775 126),(R (R Z7388 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4328,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1242,(R Z5225 u87 87),Z1242,Z1242⟩,⟨Z2055,Z6818,Z2055,Z2055⟩,⟨(R u107 Z3028 107),Z7517,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z611 92),Z4574,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 (R Z1465 u90 90) 92),Z5383,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6988,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3464,(R (R Z7704 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z4845,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5659,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2646,(R (R Z7315 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨Z276,Z4108,Z276,Z276⟩,⟨Z1149,Z4993,Z1149,Z1149⟩,⟨Z1939,Z5817,Z1939,Z1939⟩,⟨Z2843,Z7411,Z2843,Z2843⟩⟩,⟨⟨(R Z405 u80 80),(R Z4380 u87 87),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1301 u90 90),Z5265,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2079,(R (R Z6862 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u92 Z3087 92),Z7582,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u78 Z714 78),Z4638,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1498,Z5444,Z1498,Z1498⟩,⟨(R u45 Z2311 45),Z7042,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨Z1076,Z4870,Z1076,Z1076⟩,⟨Z1781,Z5689,Z1781,Z1781⟩,⟨Z2672,(R (R Z7336 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨Z309,Z4220,Z309,Z309⟩,⟨Z1171,Z5021,Z1171,Z1171⟩,⟨Z1981,(R (R Z6747 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2873,Z7439,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z498 78),Z4478,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5294,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R Z2177 u41 41),(R (R Z6924 u16 16) u80 80),(R Z2177 u41 41),(R Z2177 u41 41)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7622 u64 64) u128 128),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4739,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u126 Z1549 126),Z5467,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2509 113),Z7112,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3593,(R (R Z7836 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z4781,Z941,Z941⟩,⟨Z1601,(R Z5534 u87 87),Z1601,Z1601⟩,⟨(R u49 Z2530 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z4020,Z189,Z189⟩,⟨Z1108,Z4929,Z1108,Z1108⟩,⟨Z1862,Z5739,Z1862,Z1862⟩,⟨Z2737,(R (R Z7368 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z356,Z4282,Z356,Z356⟩,⟨Z1218,(R Z5208 u87 87),Z1218,Z1218⟩,⟨Z2041,Z6793,Z2041,Z2041⟩,⟨(R u26 Z2962 26),Z7489,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z559,Z4538,Z559,Z559⟩,⟨(R u92 Z1446 92),Z5359,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2230 107),Z6960,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3394,Z7675,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z4809,Z999,Z999⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5560 u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1132,Z4962,Z1132,Z1132⟩,⟨Z1889,Z5776,Z1889,Z1889⟩,⟨(R u126 Z2780 126),(R (R Z7392 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z385,Z4332,Z385,Z385⟩,⟨Z1246,Z5247,Z1246,Z1246⟩,⟨(R u48 Z2060 48),Z6823,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7560 u64 64) u128 128),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4592,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,Z5399,Z1471,Z1471⟩,⟨(R u107 Z2270 107),Z7005,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3489,(R (R Z7711 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1029 92),Z4851,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨Z2652,(R (R Z7320 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z284 78),Z4192,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1154,Z5002,Z1154,Z1154⟩,⟨Z1956,Z5832,Z1956,Z1956⟩,⟨Z2850,Z7417,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z440 65),(R Z4392 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z5271,Z1306,Z1306⟩,⟨Z2087,(R (R Z6877 u64 64) u128 128),Z2087,Z2087⟩,⟨(R Z3099 u128 128),Z7598,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4660,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R Z1514 u125 125),Z5448,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u48 (R u45 Z2330 45) 48),(R (R Z7056 u16 16) u80 80),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3542,(R (R Z7790 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨(R Z1091 u87 87),Z4877,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1802 43),Z5708,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2676,(R (R Z7340 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨Z323,Z4230,Z323,Z323⟩,⟨Z1202,Z5026,Z1202,Z1202⟩,⟨(R Z1990 u110 110),(R (R Z6765 u16 16) u80 80),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2882,Z7455,Z2882,Z2882⟩⟩,⟨⟨Z512,Z4490,Z512,Z512⟩,⟨(R Z1382 u28 28),Z5315,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2197,(R (R Z6928 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3322,Z7634,Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4743,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1559 78),Z5482,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2513 113),Z7147,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7851 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,Z5495,Z1573,Z1573⟩,⟨(R u113 Z2518 113),Z7160,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3990,Z176,Z176⟩,⟨Z1097,Z4886,Z1097,Z1097⟩,⟨(R u107 Z1827 107),Z5714,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7346 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z335,Z4244,Z335,Z335⟩,⟨Z1207,Z5038,Z1207,Z1207⟩,⟨Z2006,(R (R Z6774 u16 16) u80 80),Z2006,Z2006⟩,⟨(R Z2890 u128 128),Z7468,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4504,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1388 92),Z5323,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2205 u105 105),Z6934,(R Z2205 u105 105),(R Z2205 u105 105)⟩,⟨Z3351,Z7653,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u87 87),Z4789,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1610,(R Z5542 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2552 113),Z7216,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z4028,Z194,Z194⟩,⟨Z1113,Z4942,Z1113,Z1113⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨Z2764,(R (R Z7377 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z365,Z4300,Z365,Z365⟩,⟨Z1223,Z5214,Z1223,Z1223⟩,⟨(R Z2048 u111 111),(R (R Z6805 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2986,Z7503,Z2986,Z2986⟩⟩,⟨⟨(R Z589 u28 28),Z4556,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1457 92),Z5369,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨Z2242,(R (R Z6970 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3433,(R (R Z7681 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1014 u28 28),(R Z4817 u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u92 Z1662 92),(R Z5574 u87 87),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2617 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z4086,Z263,Z263⟩,⟨Z1140,(R Z4970 u87 87),Z1140,Z1140⟩,⟨(R u45 Z1905 45),Z5793,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u127 Z2818 127),Z7398,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z395,Z4348,Z395,Z395⟩,⟨(R Z1252 u87 87),Z5254,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2065,Z6834,Z2065,Z2065⟩,⟨Z3052,Z7572,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z659 109),Z4608,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1488,(R Z5422 u87 87),Z1488,Z1488⟩,⟨(R u107 Z2278 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3498,(R (R Z7731 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,Z4860,Z1034,Z1034⟩,⟨Z1771,Z5673,Z1771,Z1771⟩,⟨Z2664,(R (R Z7327 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z289,Z4206,Z289,Z289⟩,⟨Z1160,Z5009,Z1160,Z1160⟩,⟨Z1966,Z6716,Z1966,Z1966⟩,⟨(R Z2864 u64 64),Z7428,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z463,(R Z4408 u87 87),Z463,Z463⟩,⟨(R u26 Z1316 26),Z5279,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2097 u112 112),Z6898,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R Z7611 u64 64) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4684,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1519,Z5457,Z1519,Z1519⟩,⟨(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64)⟩,⟨Z3572,Z7818,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,Z4773,Z906,Z906⟩,⟨Z1578,(R Z5522 u87 87),Z1578,Z1578⟩,⟨(R u49 Z2523 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,Z4004,Z180,Z180⟩,⟨Z1101,Z4921,Z1101,Z1101⟩,⟨Z1837,Z5721,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z348,(R Z4260 u87 87),Z348,Z348⟩,⟨Z1211,Z5196,Z1211,Z1211⟩,⟨(R Z2020 u47 47),Z6779,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2928 113),Z7475,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4518,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1392 92),(R Z5330 u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2214 43),Z6941,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3359,(R (R Z7659 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z988 u87 87),(R Z4799 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1619 u87 87),(R Z5547 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2556 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,Z4954,Z1124,Z1124⟩,⟨Z1879,Z5762,Z1879,Z1879⟩,⟨Z2772,(R (R Z7385 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R Z375 u16 16),Z4322,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1239,Z5219,Z1239,Z1239⟩,⟨Z2052,Z6812,Z2052,Z2052⟩,⟨(R u43 Z3002 43),(R (R Z7511 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u92 Z599 92),Z4564,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5376,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u43 Z2246 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3460,(R (R Z7687 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,Z4839,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5655,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2639,(R (R Z7308 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R Z272 u14 14),Z4098,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1145,(R Z4975 u87 87),Z1145,Z1145⟩,⟨(R u109 Z1930 109),Z5803,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2836 u87 87),Z7405,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z402,(R Z4374 u87 87),Z402,Z402⟩,⟨Z1270,Z5261,Z1270,Z1270⟩,⟨(R u48 Z2069 48),(R (R Z6855 u64 64) u128 128),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4626,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1494,(R Z5427 u87 87),Z1494,Z1494⟩,⟨(R u45 Z2301 45),(R (R Z7035 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3510,Z7776,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1044,Z4865,Z1044,Z1044⟩,⟨Z1778,Z5681,Z1778,Z1778⟩,⟨Z2669,(R (R Z7332 u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨Z296,Z4214,Z296,Z296⟩,⟨Z1164,Z5015,Z1164,Z1164⟩,⟨Z1975,Z6733,Z1975,Z1975⟩,⟨Z2869,(R (R Z7433 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z489,Z4472,Z489,Z489⟩,⟨(R u26 Z1326 26),Z5286,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2155,(R (R Z6919 u16 16) u80 80),Z2155,Z2155⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7618,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4735,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u26 Z1530 26),Z5464,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2506 113),Z7107,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,Z7833,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,Z4777,Z932,Z932⟩,⟨Z1586,(R Z5528 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2527 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z4012,Z186,Z186⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨Z1856,Z5729,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4272,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,Z5202,Z1215,Z1215⟩,⟨Z2032,Z6788,Z2032,Z2032⟩,⟨Z2949,(R (R Z7482 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z556 107),Z4528,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,Z5353,Z1412,Z1412⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z6955,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨Z3378,(R (R Z7672 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z4805,Z993,Z993⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5555 u87 87),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4066 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,Z4958,Z1128,Z1128⟩,⟨Z1886,Z5770,Z1886,Z1886⟩,⟨Z2776,(R (R Z7389 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z380,Z4329,Z380,Z380⟩,⟨Z1243,(R Z5226 u87 87),Z1243,Z1243⟩,⟨Z2056,Z6820,Z2056,Z2056⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7538 u64 64) u128 128),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4576,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1466,Z5384,Z1466,Z1466⟩,⟨(R u43 Z2250 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3465,Z7705,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1026 92),Z4846,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5660,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,(R (R Z7317 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z277,Z4110,Z277,Z277⟩,⟨Z1150,Z4994,Z1150,Z1150⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨Z2844,Z7412,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z408 1),(R Z4382 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1302 u90 90),Z5268,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R (R Z6868 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u92 Z3093 92),Z7583,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4640,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1500,Z5445,Z1500,Z1500⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7053 u16 16) u80 80),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,⟨Z3525,Z7783,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨Z1077,Z4872,Z1077,Z1077⟩,⟨Z1782,Z5694,Z1782,Z1782⟩,⟨Z2673,(R (R Z7337 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z310,Z4222,Z310,Z310⟩,⟨Z1172,Z5022,Z1172,Z1172⟩,⟨Z1982,Z6752,Z1982,Z1982⟩,⟨Z2876,Z7440,Z2876,Z2876⟩⟩,⟨⟨Z500,Z4482,Z500,Z500⟩,⟨Z1360,Z5299,Z1360,Z1360⟩,⟨(R Z2178 u41 41),(R (R Z6925 u16 16) u80 80),(R Z2178 u41 41),(R Z2178 u41 41)⟩,⟨Z3317,(R (R Z7626 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z776 u111 111),Z4740,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u78 Z1553 78),Z5469,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2510 113),Z7114,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,Z7837,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z959,Z4784,Z959,Z959⟩,⟨(R u127 Z1602 127),(R Z5535 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2532 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z4024,Z190,Z190⟩,⟨Z1109,Z4933,Z1109,Z1109⟩,⟨Z1863,Z5740,Z1863,Z1863⟩,⟨Z2750,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z357,Z4284,Z357,Z357⟩,⟨Z1219,Z5210,Z1219,Z1219⟩,⟨(R Z2043 u111 111),Z6794,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u126 Z2973 126),Z7490,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z565,Z4540,Z565,Z565⟩,⟨(R u92 Z1447 92),Z5360,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2238 107),Z6962,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3395,Z7676,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,Z4810,Z1001,Z1001⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5562 u87 87),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,Z4963,Z1133,Z1133⟩,⟨Z1890,Z5783,Z1890,Z1890⟩,⟨Z2783,(R (R Z7393 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z386,Z4334,Z386,Z386⟩,⟨Z1247,Z5248,Z1247,Z1247⟩,⟨Z2061,Z6824,Z2061,Z2061⟩,⟨(R u107 Z3041 107),Z7567,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4594,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1472,Z5404,Z1472,Z1472⟩,⟨(R u107 Z2271 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3491,(R (R Z7717 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1030 92),Z4853,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨Z2659,(R (R Z7321 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z285,Z4194,Z285,Z285⟩,⟨Z1155,Z5003,Z1155,Z1155⟩,⟨Z1959,Z5839,Z1959,Z1959⟩,⟨Z2852,Z7418,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),(R Z4396 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1312 26),Z5273,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2088,(R (R Z6883 u64 64) u128 128),Z2088,Z2088⟩,⟨(R u45 Z3125 45),Z7599,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4664,(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R Z1515 u125 125),Z5450,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u48 (R u45 Z2331 45) 48),(R (R Z7057 u16 16) u80 80),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3543,(R (R Z7793 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z1093,Z4879,Z1093,Z1093⟩,⟨Z1807,Z5709,Z1807,Z1807⟩,⟨Z2677,(R (R Z7341 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨Z1203,Z5029,Z1203,Z1203⟩,⟨(R Z1991 u110 110),(R (R Z6766 u16 16) u80 80),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2885,Z7456,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z516 43),Z4492,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1383 u28 28),Z5316,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,(R (R Z6929 u16 16) u80 80),Z2201,Z2201⟩,⟨Z3325,Z7635,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4744,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 Z1560 126),Z5484,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2514 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1574,Z5496,Z1574,Z1574⟩,⟨(R u113 Z2519 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z177,Z3992,Z177,Z177⟩,⟨Z1098,Z4890,Z1098,Z1098⟩,⟨(R u107 Z1828 107),Z5717,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2687 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z341,Z4254,Z341,Z341⟩,⟨Z1208,Z5043,Z1208,Z1208⟩,⟨Z2008,(R (R Z6775 u16 16) u80 80),Z2008,Z2008⟩,⟨(R Z2891 u128 128),Z7469,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 Z532 43),Z4513,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1389 92),Z5324,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R Z2206 u105 105) u110 110),Z6935,(R (R Z2206 u105 105) u110 110),(R (R Z2206 u105 105) u110 110)⟩,⟨Z3352,Z7654,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u87 87),Z4791,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u127 Z1611 127),(R Z5543 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2553 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4036,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z4943,Z1114,Z1114⟩,⟨Z1874,Z5757,Z1874,Z1874⟩,⟨(R u126 Z2768 126),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z366,Z4302,Z366,Z366⟩,⟨Z1226,Z5215,Z1226,Z1226⟩,⟨Z2049,Z6806,Z2049,Z2049⟩,⟨(R u126 Z2989 126),Z7504,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4558,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1458 92),Z5373,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6973,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3434,Z7682,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1017 92),(R Z4820 u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R Z1675 u80 80) u128 128),(R Z5581 u87 87),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨Z2626,(R (R Z7305 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z268 u14 14),Z4088,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1142,(R Z4971 u87 87),Z1142,Z1142⟩,⟨(R u109 Z1918 109),Z5796,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u127 Z2821 127),Z7399,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z398,Z4354,Z398,Z398⟩,⟨Z1253,Z5258,Z1253,Z1253⟩,⟨(R u48 Z2066 48),Z6849,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R Z3073 u64 64),Z7573,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4610,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1489,(R Z5423 u87 87),Z1489,Z1489⟩,⟨(R Z2294 u112 112),(R (R Z7030 u64 64) u128 128),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3500,(R (R Z7732 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1035 92),Z4861,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1772,Z5674,Z1772,Z1772⟩,⟨Z2665,(R (R Z7328 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z290 78),Z4208,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1161,Z5012,Z1161,Z1161⟩,⟨Z1967,Z6724,Z1967,Z1967⟩,⟨(R Z2865 u64 64),Z7429,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4410 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1317 26),Z5281,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u112 112),(R (R Z6916 u64 64) u128 128),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7612,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4710,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u26 Z1520 26),Z5458,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z7073,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64)⟩,⟨Z3574,Z7819,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4774,Z921,Z921⟩,⟨Z1580,(R Z5523 u87 87),Z1580,Z1580⟩,⟨(R u49 Z2524 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z4006,Z182,Z182⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨Z1849,Z5722,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4266,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1212,Z5197,Z1212,Z1212⟩,⟨(R Z2021 u47 47),Z6781,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2934 113),Z7476,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4520,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1393 92),(R Z5332 u87 87),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2222 43),Z6942,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3372,Z7667,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z4801,Z989,Z989⟩,⟨Z1625,(R Z5548 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z7287,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1125,Z4955,Z1125,Z1125⟩,⟨Z1881,Z5764,Z1881,Z1881⟩,⟨Z2773,(R (R Z7386 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z377 u16 16),Z4324,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1240,(R Z5223 u87 87),Z1240,Z1240⟩,⟨Z2053,Z6813,Z2053,Z2053⟩,⟨(R u43 Z3009 43),Z7513,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z605 92),Z4566,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R Z1462 u90 90) 92),Z5378,(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6983,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3462,Z7697,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1023 92),Z4840,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5656,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2642,(R (R Z7309 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R Z273 u14 14),Z4100,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨(R u109 Z1931 109),Z5804,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2840,Z7406,Z2840,Z2840⟩⟩,⟨⟨(R Z403 u80 80),(R Z4376 u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1292,Z5262,Z1292,Z1292⟩,⟨Z2076,Z6856,Z2076,Z2076⟩,⟨(R (R Z3078 u28 28) u64 64),Z7579,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4628,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1495,(R Z5428 u87 87),Z1495,Z1495⟩,⟨(R u45 Z2309 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3517,Z7777,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z1045,Z4868,Z1045,Z1045⟩,⟨Z1779,Z5683,Z1779,Z1779⟩,⟨Z2670,(R (R Z7334 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨Z1167,Z5017,Z1167,Z1167⟩,⟨Z1976,Z6736,Z1976,Z1976⟩,⟨Z2870,Z7435,Z2870,Z2870⟩⟩,⟨⟨(R u78 Z492 78),Z4474,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1327 26),Z5288,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2175,(R (R Z6920 u16 16) u80 80),Z2175,Z2175⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7619,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4736,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5465,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u113 Z2507 113),Z7109,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7834,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u90 90),Z4778,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1589,(R Z5532 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2528 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z4014,Z187,Z187⟩,⟨Z1106,Z4927,Z1106,Z1106⟩,⟨Z1858,Z5732,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨Z1216,Z5204,Z1216,Z1216⟩,⟨Z2035,Z6790,Z2035,Z2035⟩,⟨(R u26 Z2950 26),Z7483,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z557 107),Z4530,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1444 92),Z5354,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2228 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3388,Z7673,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,Z4806,Z995,Z995⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5556 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4068 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z4959,Z1130,Z1130⟩,⟨Z1887,Z5771,Z1887,Z1887⟩,⟨(R u126 Z2777 126),(R (R Z7390 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z382,Z4330,Z382,Z382⟩,⟨Z1244,(R Z5227 u87 87),Z1244,Z1244⟩,⟨(R u48 Z2057 48),Z6821,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u107 Z3033 107),Z7541,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z618,Z4578,Z618,Z618⟩,⟨Z1467,Z5386,Z1467,Z1467⟩,⟨(R u43 Z2251 43),Z7001,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3467,Z7707,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,Z4849,Z1027,Z1027⟩,⟨Z1731,Z5663,Z1731,Z1731⟩,⟨Z2648,(R (R Z7318 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z281 78),Z4112,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1151,Z4998,Z1151,Z1151⟩,⟨Z1949,Z5824,Z1949,Z1949⟩,⟨Z2846,Z7414,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u90 90),Z5269,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,Z6870,Z2082,Z2082⟩,⟨(R u92 Z3094 92),Z7584,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4652,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1503,Z5446,Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3536,Z7785,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R Z1089 u87 87),Z4873,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1784,Z5695,Z1784,Z1784⟩,⟨Z2674,(R (R Z7338 u16 16) u80 80),Z2674,Z2674⟩⟩,⟨⟨Z316,Z4224,Z316,Z316⟩,⟨Z1173,Z5023,Z1173,Z1173⟩,⟨Z1985,(R (R Z6763 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2878,(R (R Z7443 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z503 78),Z4484,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,Z5307,Z1371,Z1371⟩,⟨Z2195,(R (R Z6926 u16 16) u80 80),Z2195,Z2195⟩,⟨Z3319,(R (R Z7629 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z830,Z4741,Z830,Z830⟩,⟨(R u126 Z1554 126),Z5470,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2511 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3599,Z7843,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R Z4785 u87 87),Z960,Z960⟩,⟨Z1604,(R Z5536 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,Z4025,Z191,Z191⟩,⟨Z1110,Z4937,Z1110,Z1110⟩,⟨Z1864,Z5747,Z1864,Z1864⟩,⟨Z2757,(R (R Z7371 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z359,Z4286,Z359,Z359⟩,⟨Z1220,Z5211,Z1220,Z1220⟩,⟨(R Z2044 u111 111),Z6795,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u126 Z2978 126),Z7492,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4542,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1448 92),Z5363,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2239 107),Z6963,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3399,(R (R Z7677 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R Z4814 u87 87),Z1002,Z1002⟩,⟨(R u92 Z1652 92),(R Z5563 u87 87),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2613 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z4080,Z244,Z244⟩,⟨Z1134,(R Z4967 u87 87),Z1134,Z1134⟩,⟨(R u45 Z1892 45),Z5789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z389,Z4338,Z389,Z389⟩,⟨(R Z1248 u87 87),Z5249,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2062,Z6826,Z2062,Z2062⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7569,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4596,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1473,(R Z5419 u87 87),Z1473,Z1473⟩,⟨(R u107 Z2272 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3493,(R (R Z7722 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,Z4855,Z1031,Z1031⟩,⟨Z1768,Z5668,Z1768,Z1768⟩,⟨Z2660,(R (R Z7323 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z286,Z4196,Z286,Z286⟩,⟨Z1156,Z5004,Z1156,Z1156⟩,⟨Z1962,Z5847,Z1962,Z1962⟩,⟨Z2853,Z7419,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z449 65),(R Z4398 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1313 26),Z5274,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2091,(R (R Z6885 u16 16) u80 80),Z2091,Z2091⟩,⟨(R u126 Z3202 126),Z7600,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z724,Z4678,Z724,Z724⟩,⟨(R Z1516 u125 125),Z5451,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2334 45),(R (R Z7062 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,Z7798,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z173,Z3974,Z173,Z173⟩,⟨(R Z1094 u87 87),Z4880,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1815 107),Z5710,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2678,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z330,Z4238,Z330,Z330⟩,⟨Z1204,Z5030,Z1204,Z1204⟩,⟨(R Z1993 u110 110),(R (R Z6767 u16 16) u80 80),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2887 u128 128),Z7457,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4498,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1384 u28 28),Z5317,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2202 u105 105) u110 110),(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,⟨Z3328,Z7637,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5485,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u113 Z2515 113),Z7152,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z4770 u87 87),Z883,Z883⟩,⟨Z1575,Z5503,Z1575,Z1575⟩,⟨(R u113 Z2520 113),Z7164,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z178,(R Z3996 u87 87),Z178,Z178⟩,⟨Z1099,Z4891,Z1099,Z1099⟩,⟨(R u107 Z1830 107),Z5718,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2688 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,Z4256,Z344,Z344⟩,⟨Z1209,Z5051,Z1209,Z1209⟩,⟨(R Z2017 u47 47),(R (R Z6777 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2892 u128 128),Z7471,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4514,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1390 92),(R Z5328 u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2212 43),Z6937,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3353,Z7655,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R Z985 u87 87),Z4793,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u127 Z1614 127),(R Z5544 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2554 113),Z7232,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4038,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1115,Z4946,Z1115,Z1115⟩,⟨Z1875,Z5758,Z1875,Z1875⟩,⟨(R u126 Z2769 126),(R (R Z7383 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z369,(R Z4314 u87 87),Z369,Z369⟩,⟨Z1227,Z5216,Z1227,Z1227⟩,⟨Z2050,Z6810,Z2050,Z2050⟩,⟨(R Z2996 u90 90),Z7506,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4560,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1459 92),Z5374,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u43 Z2244 43),Z6978,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3437,(R (R Z7684 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1020 92),(R Z4823 u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1678,Z5653,Z1678,Z1678⟩,⟨Z2628,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z269 u14 14),Z4090,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1143,(R Z4972 u87 87),Z1143,Z1143⟩,⟨(R u109 Z1924 109),Z5798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u127 Z2827 127),Z7400,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z400 u80 80),Z4358,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨(R u48 Z2067 48),Z6850,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7574,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4612,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1490,(R Z5424 u87 87),Z1490,Z1490⟩,⟨(R u45 Z2299 45),Z7031,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3501,Z7772,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z4862,Z1038,Z1038⟩,⟨Z1774,Z5676,Z1774,Z1774⟩,⟨Z2666,(R (R Z7330 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z291 78),Z4210,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1162,Z5013,Z1162,Z1162⟩,⟨Z1969,(R (R Z6730 u64 64) u128 128),Z1969,Z1969⟩,⟨(R Z2866 u64 64),Z7430,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4412 u87 87),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1324 26),Z5282,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2100 u112 112),(R (R Z6917 u16 16) u80 80),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7613,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z750 u47 47),Z4712,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1521,Z5460,Z1521,Z1521⟩,⟨(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z7079,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64)⟩,⟨Z3575,(R (R Z7822 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u90 90),Z4775,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1583,(R Z5524 u87 87),Z1583,Z1583⟩,⟨(R u49 Z2525 49),(R (R Z7174 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z184,Z4008,Z184,Z184⟩,⟨Z1103,(R Z4923 u87 87),Z1103,Z1103⟩,⟨Z1850,Z5726,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z7362 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4268,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1213,Z5198,Z1213,Z1213⟩,⟨Z2025,Z6784,Z2025,Z2025⟩,⟨(R (R Z2942 u105 105) u125 125),Z7477,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u107 Z551 107),Z4522,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1394 92),(R Z5336 u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2223 43),Z6943,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3373,Z7668,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z4802,Z990,Z990⟩,⟨Z1627,(R Z5551 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2558 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1126,Z4956,Z1126,Z1126⟩,⟨Z1884,Z5765,Z1884,Z1884⟩,⟨(R u126 Z2774 126),(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4326,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1241,(R Z5224 u87 87),Z1241,Z1241⟩,⟨(R u48 Z2054 48),(R (R Z6817 u64 64) u128 128),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u43 Z3015 43),Z7514,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u92 Z607 92),Z4568,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5382,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6984,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3463,Z7700,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1024 92),Z4843,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5657,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2645,(R (R Z7314 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z275 78),Z4106,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1147,Z4992,Z1147,Z1147⟩,⟨(R u109 Z1936 109),Z5811,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2841,(R (R Z7410 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z404 u80 80),(R Z4378 u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,Z5264,Z1293,Z1293⟩,⟨Z2078,Z6858,Z2078,Z2078⟩,⟨(R u92 Z3082 92),Z7580,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u78 Z705 78),Z4636,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1497,Z5443,Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z7041,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3521,(R (R Z7781 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨Z1065,Z4869,Z1065,Z1065⟩,⟨Z1780,Z5684,Z1780,Z1780⟩,⟨Z2671,(R (R Z7335 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨Z308,Z4218,Z308,Z308⟩,⟨Z1168,Z5018,Z1168,Z1168⟩,⟨Z1979,Z6745,Z1979,Z1979⟩,⟨Z2872,Z7436,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z496 78),Z4476,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5289,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R Z2176 u41 41),(R (R Z6923 u16 16) u80 80),(R Z2176 u41 41),(R Z2176 u41 41)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7620,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4737 u87 87),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u78 Z1548 78),Z5466,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2508 113),Z7110,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7835,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z934 u90 90),Z4780,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1599,(R Z5533 u87 87),Z1599,Z1599⟩,⟨(R u49 Z2529 49),(R (R Z7179 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z188,Z4016,Z188,Z188⟩,⟨Z1107,Z4928,Z1107,Z1107⟩,⟨Z1859,Z5734,Z1859,Z1859⟩,⟨Z2734,(R (R Z7366 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z354,Z4276,Z354,Z354⟩,⟨Z1217,Z5205,Z1217,Z1217⟩,⟨Z2038,(R (R Z6792 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u26 Z2961 26),(R (R Z7485 u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u107 Z558 107),Z4532,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1445 92),Z5357,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2229 107),Z6959,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3392,Z7674,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z996,Z4807,Z996,Z996⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5559 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z4960,Z1131,Z1131⟩,⟨Z1888,Z5775,Z1888,Z1888⟩,⟨(R u126 Z2778 126),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z383,Z4331,Z383,Z383⟩,⟨Z1245,(R Z5231 u87 87),Z1245,Z1245⟩,⟨(R u48 Z2058 48),Z6822,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u107 Z3035 107),Z7554,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4580,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,Z5393,Z1468,Z1468⟩,⟨(R u43 Z2252 43),Z7003,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3488,Z7708,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,Z4850,Z1028,Z1028⟩,⟨Z1742,Z5664,Z1742,Z1742⟩,⟨Z2651,(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z282 78),Z4190,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1153,Z4999,Z1153,Z1153⟩,⟨Z1955,Z5825,Z1955,Z1955⟩,⟨Z2847,Z7415,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),(R Z4388 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1305 u90 90),Z5270,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2085,Z6872,Z2085,Z2085⟩,⟨(R u92 Z3098 92),(R (R Z7587 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z4658,(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1506,Z5447,Z1506,Z1506⟩,⟨(R (R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111) u125 125),(R (R Z7055 u16 16) u80 80),(R (R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111) u125 125)⟩,⟨Z3540,(R (R Z7786 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨(R Z1090 u87 87),Z4876,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1789 43),Z5702,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2675,(R (R Z7339 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨Z320,Z4228,Z320,Z320⟩,⟨Z1201,Z5025,Z1201,Z1201⟩,⟨Z1988,(R (R Z6764 u16 16) u80 80),Z1988,Z1988⟩,⟨Z2879,Z7453,Z2879,Z2879⟩⟩,⟨⟨(R Z509 u90 90),Z4488,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1381 u28 28),(R Z5313 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2196,(R (R Z6927 u16 16) u80 80),Z2196,Z2196⟩,⟨Z3320,(R (R Z7632 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5475,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u113 Z2512 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3602,Z7849,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4787,Z970,Z970⟩,⟨(R u127 Z1605 127),(R Z5538 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2550 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z192,Z4026,Z192,Z192⟩,⟨Z1111,(R Z4938 u87 87),Z1111,Z1111⟩,⟨Z1867,Z5753,Z1867,Z1867⟩,⟨(R Z2759 u62 62),(R (R Z7373 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z360,Z4292,Z360,Z360⟩,⟨Z1221,Z5212,Z1221,Z1221⟩,⟨(R Z2046 u111 111),Z6798,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u126 Z2983 126),(R (R Z7500 u64 64) u128 128),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4544,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1449 92),Z5365,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2240 107),Z6965,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3412,Z7678,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R Z4815 u87 87),Z1005,Z1005⟩,⟨Z1653,(R Z5568 u87 87),Z1653,Z1653⟩,⟨(R u113 Z2614 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4082,Z247,Z247⟩,⟨Z1137,(R Z4968 u87 87),Z1137,Z1137⟩,⟨(R u45 Z1898 45),Z5790,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2797,(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z391,Z4344,Z391,Z391⟩,⟨(R Z1249 u87 87),Z5250,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u48 Z2063 48),Z6827,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7570,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4600,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,(R Z5420 u87 87),Z1477,Z1477⟩,⟨(R u107 Z2276 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3495,(R (R Z7726 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1032 92),Z4856,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1769,Z5669,Z1769,Z1769⟩,⟨Z2661,(R (R Z7325 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z287 78),(R Z4198 u87 87),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1158,Z5006,Z1158,Z1158⟩,⟨Z1964,Z5857,Z1964,Z1964⟩,⟨Z2856,(R (R Z7422 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z455 u105 105),(R Z4400 u87 87),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u26 Z1314 26),Z5277,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2094,Z6886,Z2094,Z2094⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),Z7601,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4680,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1517 u125 125),Z5454,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R Z7065 u16 16) u80 80),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨Z3546,Z7805,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z174,Z3976,Z174,Z174⟩,⟨Z1095,Z4883,Z1095,Z1095⟩,⟨(R u107 Z1818 107),Z5711,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2679,(R (R Z7344 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨Z331,Z4240,Z331,Z331⟩,⟨Z1205,Z5032,Z1205,Z1205⟩,⟨(R Z1994 u110 110),(R (R Z6768 u16 16) u80 80),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2888 u128 128),(R (R Z7460 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4500,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1385 u28 28),Z5319,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2203 u105 105) u110 110),Z6932,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,⟨Z3337,(R (R Z7642 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4747,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5488,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u113 Z2516 113),Z7155,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34776 ok34776)
