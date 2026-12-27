import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s18537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561655005256) (lf 57349) (lf 57349)) (node (lf 64325255864341) (lf 936823494652919816) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925351) (lf 1098976173398360114) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 2885804043) (lf 1117004865827602478) (lf 2885804043) (lf 2885804043)) (node (lf 69823216705567) (lf 882782497342423052) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040943787) (lf 9445795923012080205892) (lf 16040943787) (lf 16040943787)) (lf 3473791)) (node (node (lf 10268893319) (lf 1004393985898496014) (lf 10268893319) (lf 10268893319)) (node (lf 51132458639373) (lf 9002812830075578630164) (lf 51132458639373) (lf 51132458639373)) (lf 136905641205941) (lf 475152)) (node (node (lf 57727112241189) (lf 127558314950712) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777815) (lf 9002776811174164250662) (lf 1777815) (lf 1777815)) (lf 9445872510601273245884) (lf 819738698957897752))) (node (node (node (lf 1597587) (lf 86865311236126) (lf 1597587) (lf 1597587)) (node (lf 1098981675319574692) (lf 8560226073697495678984) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7315693605) (lf 9445831941913494585394) (lf 7315693605) (lf 7315693605)) (lf 3424597)) (node (node (lf 13691363466) (lf 7527172402059630149686) (lf 13691363466) (lf 13691363466)) (node (lf 565315) (lf 9002893890470824935436) (lf 565315) (lf 565315)) (lf 1957999) (lf 12215148598)) (node (node (lf 118757524684936) (lf 950362885400789012) (lf 118757524684936) (lf 118757524684936)) (node (lf 61028331806735) (lf 6936741473815424745508) (lf 61028331806735) (lf 61028331806735)) (lf 16712130791) (lf 113254932480016)) (node (node (lf 2885984269) (lf 1153044112905076798) (lf 2885984269) (lf 2885984269)) (node (lf 14564368585) (lf 7674701309857208188966) (lf 14564368585) (lf 14564368585)) (lf 8658083961) (lf 116558836432926))) (node (node (node (lf 10000375941) (lf 1144013269854748712) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220062870) (lf 9002677717688710758412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047274535) (lf 1153049056546455608) (lf 7047274535) (lf 7047274535)) (lf 3260777)) (node (node (lf 44531361898505) (lf 950340894362599432) (lf 44531361898505) (lf 44531361898505)) (node (lf 8412670172895966150788) (lf 6936741461720796839950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941737) (lf 10939220014)) (node (node (lf 253969) (lf 1004396186532397094) (lf 253969) (lf 253969)) (node (lf 5436448785) (lf 846766893926121508) (lf 5436448785) (lf 5436448785)) (lf 136905775554793) (lf 1135043453861691408)) (node (node (lf 61027123585063) (lf 8707493781512778776584) (lf 61027123585063) (lf 61027123585063)) (node (lf 2056415) (lf 882798990016839722) (lf 2056415) (lf 2056415)) (lf 3293443) (lf 475182))) (node (node (node (lf 1122313) (lf 1116991671687872558) (lf 1122313) (lf 1122313)) (node (lf 33539064487979) (lf 8707610877302113878028) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196222757367775272) (lf 8781587031169715273788) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408249)) (node (node (lf 10182981059645284720644) (lf 950357387305697292) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7969930299079227113608) (lf 6567779561946705330196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727597867093) (lf 1135019269370642508)) (node (node (lf 125355399856260) (lf 1044957720505810986) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400632900) (lf 8707718976887310499876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701) (lf 711652306692849688)) (node (node (lf 1482805) (lf 9445471630853560107016) (lf 1482805) (lf 1482805)) (node (lf 16980353229) (lf 8707718980185845383210) (lf 16980353229) (lf 16980353229)) (lf 3309861) (lf 12214288438)))) (node (node (node (node (lf 1138821) (lf 136353133035596) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 7231970428395444469768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925315) (lf 8707709977384637136946) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 13624254603) (lf 1135020364117164078) (lf 13624254603) (lf 13624254603)) (node (lf 69823216607263) (lf 1152998479011184652) (lf 69823216607263) (lf 69823216607263)) (lf 1941613) (lf 136352529055760)) (node (node (lf 12282224791) (lf 1004406080526581774) (lf 12282224791) (lf 12282224791)) (node (lf 130306155323589) (lf 1062930883168108564) (lf 130306155323589) (lf 130306155323589)) (lf 139104664330421) (lf 14227767312)) (node (node (lf 31338833158153) (lf 950367286131720252) (lf 31338833158153) (lf 31338833158153)) (node (lf 2023647) (lf 846767993437749286) (lf 2023647) (lf 2023647)) (lf 14093889002893577470014) (lf 900803493190123544))) (node (node (node (lf 1409359877) (lf 1116979577059917854) (lf 1409359877) (lf 1409359877)) (node (lf 34638441930803) (lf 8707908112678497615880) (lf 34638441930803) (lf 34638441930803)) (node (lf 15906709733) (lf 1044938474622779448) (lf 15906709733) (lf 15906709733)) (lf 3440987)) (node (node (lf 25840603766799) (lf 9372062982216054931510) (lf 25840603766799) (lf 25840603766799)) (node (lf 1613893) (lf 8707908114877520871436) (lf 1613893) (lf 1613893)) (lf 13503516619794991923246) (lf 13423370312)) (node (node (lf 10671579283) (lf 950352990869733412) (lf 10671579283) (lf 10671579283)) (node (lf 131405666967695) (lf 8707628904894762926116) (lf 131405666967695) (lf 131405666967695)) (lf 17114783975) (lf 100059182383120)) (node (node (lf 7315218445) (lf 1062977070374420584) (lf 7315218445) (lf 7315218445)) (node (lf 14564270233) (lf 8707908129171172032550) (lf 14564270233) (lf 14564270233)) (lf 17249067261) (lf 376872))) (node (node (node (lf 13221666949) (lf 116553870164008) (lf 13221666949) (lf 13221666949)) (node (lf 31339772715033) (lf 6936714439023520940044) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577798375) (lf 1153055653616320568) (lf 16577798375) (lf 16577798375)) (lf 3309933)) (node (node (lf 5435957261) (lf 950357387037261832) (lf 5435957261) (lf 5435957261)) (node (lf 13490512007) (lf 801718802756026382) (lf 13490512007) (lf 13490512007)) (lf 1908945) (lf 139648916504622)) (node (node (lf 319523) (lf 1062972118746890278) (lf 319523) (lf 319523)) (node (lf 14027448521) (lf 1062939679261130788) (lf 14027448521) (lf 14027448521)) (lf 1121531563521933528) (lf 10200875032)) (node (node (lf 32439284441139) (lf 7010402333927667777544) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728667) (lf 1071950177184972842) (lf 1728667) (lf 1728667)) (lf 3326217) (lf 14227767342))) (node (node (node (lf 79790579942186610048679940) (lf 1116992771199516718) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094124085) (lf 6936741460621285212172) (lf 4094124085) (lf 4094124085)) (node (lf 136904835915977) (lf 9003056046445689634876) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)) (node (node (lf 117108257235077) (lf 1004406080392364044) (lf 117108257235077) (lf 117108257235077)) (node (lf 8560262142083443753096) (lf 8707601874500905631764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 112434676557187077582389300) (lf 1144050657881211000)) (node (node (lf 30239724216359) (lf 1071979318270083114) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470204565) (lf 9445669804630327558180) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658419804) (lf 83565971046424)) (node (node (lf 64325255864371) (lf 6936741458422261956616) (lf 64325255864371) (lf 64325255864371)) (node (lf 1056849) (lf 8707908131370195288106) (lf 1056849) (lf 1056849)) (lf 3227943) (lf 136351656640566)))) (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (node (lf 99517816152213) (lf 8781496930589865377800) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929278100447367282850) (lf 8707718984583891894322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 11476885643) (lf 1144052852273938478) (lf 11476885643) (lf 11476885643)) (node (lf 17114325151) (lf 8560136003903971360780) (lf 17114325151) (lf 17114325151)) (lf 16980484331) (lf 107212584583192)) (node (node (lf 1677893641) (lf 1062972117136277518) (lf 1677893641) (lf 1677893641)) (node (lf 130306960629901) (lf 8707709960891962720276) (lf 130306960629901) (lf 130306960629901)) (lf 9150688575524852891828) (lf 86864103194640)) (node (node (lf 3959808043) (lf 1062965523153518652) (lf 3959808043) (lf 3959808043)) (node (lf 2023575) (lf 7010609516003201613862) (lf 2023575) (lf 2023575)) (lf 9445881521099734106334) (lf 10603528222))) (node (node (node (lf 4630618117) (lf 9371765731446508404766) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407757334) (lf 9445795890026731372552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443613413) (lf 1153024867290284088) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 113810124955787) (lf 9150503904843137646664) (lf 113810124955787) (lf 113810124955787)) (node (lf 97926681115943859833552900) (lf 9445831921022773657612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911055) (lf 14228414548)) (node (node (lf 4228112399) (lf 116009483042852) (lf 4228112399) (lf 4228112399)) (node (lf 8781650092566125265038) (lf 801730897383931940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2039929) (lf 113254932529168)) (node (node (lf 7315365901) (lf 1153051261139943532) (lf 7315365901) (lf 7315365901)) (node (lf 1007691) (lf 6936777505910978658346) (lf 1007691) (lf 1007691)) (lf 17249050873) (lf 13690830888))) (node (node (node (lf 2617319431) (lf 1117002666804314152) (lf 2617319431) (lf 2617319431)) (node (lf 66524279119913) (lf 8707601870102859120652) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781927) (lf 9445588753031174275132) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 3422773267) (lf 1004406080123928584) (lf 3422773267) (lf 3422773267)) (node (lf 44535120437257) (lf 1071934784022183950) (lf 44535120437257) (lf 44535120437257)) (lf 7852679219) (lf 1135014320561684532)) (node (node (lf 1368227) (lf 950362886877184042) (lf 1368227) (lf 1368227)) (node (lf 696403) (lf 7010609514903689986084) (lf 696403) (lf 696403)) (lf 8523849851) (lf 10201022488)) (node (node (lf 92487031319406406334308386) (lf 6936642379230459625480) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956932425629850) (lf 7231970447087142141994) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195157) (lf 100067638165556))) (node (node (node (lf 110511187370117) (lf 116553870164014) (lf 110511187370117) (lf 110511187370117)) (node (lf 16980091061) (lf 8781415867995595816972) (lf 16980091061) (lf 16980091061)) (node (lf 1117020816129425608) (lf 9445804925813288452156) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3416479)) (node (node (lf 954862087250813074) (lf 1044957718492545036) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 13758980235) (lf 6936741465019331723284) (lf 13758980235) (lf 13758980235)) (lf 139104933028083) (lf 83565970915344)) (node (node (lf 88859811120682653817520134) (lf 950362887414054962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9002984002601856041108) (lf 9003074047650059616292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304224719085) (lf 927825091356852248)) (node (node (lf 29140480991253) (lf 8560054936911655288840) (lf 29140480991253) (lf 29140480991253)) (node (lf 942183) (lf 9003074050948594499626) (lf 942183) (lf 942183)) (lf 3162419) (lf 13690830906)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (node (lf 134702859460773) (lf 8707718961494147710984) (lf 134702859460773) (lf 134702859460773)) (node (lf 7047258181) (lf 9003056040948131495986) (lf 7047258181) (lf 7047258181)) (lf 3391821)) (node (node (lf 5167521805) (lf 9371765743541136310324) (lf 5167521805) (lf 5167521805)) (node (lf 17248542909) (lf 8707718963693170966540) (lf 17248542909) (lf 17248542909)) (lf 15906676941) (lf 1335342)) (node (node (lf 84122707067016) (lf 1004392886789505044) (lf 84122707067016) (lf 84122707067016)) (node (lf 8707854109071898132620) (lf 747687701855387684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147447) (lf 1116979577059786768)) (node (node (lf 128654337392778) (lf 1153037515701092412) (lf 128654337392778) (lf 128654337392778)) (node (lf 5973385241) (lf 8707709970787567370278) (lf 5973385241) (lf 5973385241)) (lf 9408965512754617893054) (lf 10603675678))) (node (node (node (lf 9463472261) (lf 109955994992680) (lf 9463472261) (lf 9463472261)) (node (lf 855784546461073558) (lf 6051198665889813790732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16443547813) (lf 1153025966801928248) (lf 16443547813) (lf 16443547813)) (lf 3195235)) (node (node (lf 113260302033030) (lf 9372081009808703979598) (lf 113260302033030) (lf 113260302033030)) (node (lf 8412670172896167502018) (lf 8707601871202370748430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1958125) (lf 16912769148)) (node (node (lf 999903581552459918) (lf 1062972118612672548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436465229) (lf 8560090981101837107236) (lf 5436465229) (lf 5436465229)) (lf 66528306077753) (lf 1135006070465789968)) (node (node (lf 34637770743823) (lf 6272523563778688778248) (lf 34637770743823) (lf 34637770743823)) (node (lf 1810635) (lf 9002812842170206535722) (lf 1810635) (lf 1810635)) (lf 3162371) (lf 16912449576))) (node (node (node (lf 11208351879) (lf 1135043453861691432) (lf 11208351879) (lf 11208351879)) (node (lf 11511308765289750364184) (lf 6272640659568023879692) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66527500509225) (lf 8781532987974186729532) (lf 66527500509225) (lf 66527500509225)) (lf 3195253)) (node (node (lf 1220629) (lf 1004392886252634124) (lf 1220629) (lf 1220629)) (node (lf 99135754527527676485861384) (lf 8707709957593427836942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846315699) (lf 918844280247222307)) (node (node (lf 3557105701) (lf 950367284923760682) (lf 3557105701) (lf 3557105701)) (node (lf 1728659) (lf 8707709969688055742500) (lf 1728659) (lf 1728659)) (lf 16980599027) (lf 116558433779736)) (node (node (lf 1089971177462849698) (lf 738665109437841416) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8389369941) (lf 8781496949281563050026) (lf 8389369941) (lf 8389369941)) (lf 3178789) (lf 116560312827956))) (node (node (node (lf 109961364447366) (lf 1117002666804314158) (lf 109961364447366) (lf 109961364447366)) (node (lf 34638576148511) (lf 8707664920497642422284) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040960235) (lf 9445795919713545322558) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 1237015) (lf 1098994316951322636) (lf 1237015) (lf 1237015)) (node (lf 42336231399437) (lf 6936777493816350752788) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028069) (lf 327696)) (node (node (lf 126455045701766) (lf 116011093688376) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777875) (lf 6936741474914936373286) (lf 1777875) (lf 1777875)) (lf 9445872513900345131196) (lf 83566776401944)) (node (node (lf 33538930286613) (lf 9445498652451324379144) (lf 33538930286613) (lf 33538930286613)) (node (lf 1925349) (lf 855781789896474674) (lf 1925349) (lf 1925349)) (lf 3277113) (lf 16912449594))))) (node (node (node (node (node (lf 155655) (lf 138551887888456) (lf 155655) (lf 155655)) (node (lf 33538661720085) (lf 1062924286098341896) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990887) (lf 1153019369732112434) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 9597722763) (lf 1135019264605519918) (lf 9597722763) (lf 9597722763)) (node (lf 34638307647519) (lf 1044912086343680012) (lf 34638307647519) (lf 34638307647519)) (node (lf 16846250155) (lf 9445795929609149972560) (lf 16846250155) (lf 16846250155)) (lf 3506559)) (node (node (lf 12282175639) (lf 950352989393338382) (lf 12282175639) (lf 12282175639)) (node (lf 59928551661581) (lf 846758097833099284) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 13422362640)) (node (node (lf 31338833174537) (lf 129756532932664) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728711) (lf 9445498668943998795814) (lf 1728711) (lf 1728711)) (lf 2089087) (lf 7379517368183718068248))) (node (node (node (lf 7158066364012550996100) (lf 1144001175226744862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319574676) (lf 8707800026287440527368) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7852564549) (lf 855787287454646328) (lf 7852564549) (lf 7852564549)) (lf 3490133)) (node (node (lf 112159649513604) (lf 9298059833138968330294) (lf 112159649513604) (lf 112159649513604)) (node (lf 1614019) (lf 9445615748240659480588) (lf 1614019) (lf 1614019)) (lf 69826438094895) (lf 13087719478)) (node (node (lf 118757524668552) (lf 950367283447365652) (lf 118757524668552) (lf 118757524668552)) (node (lf 12322920481182758551622) (lf 7010528450110397169700) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16712130743) (lf 136347495235600)) (node (node (lf 7315218469) (lf 1062965523690389572) (lf 7315218469) (lf 7315218469)) (node (lf 16711885013) (lf 8707718977986822127654) (lf 16711885013) (lf 16711885013)) (lf 8658067577) (lf 136350046027806))) (node (node (node (lf 11074117765) (lf 100059450884136) (lf 11074117765) (lf 11074117765)) (node (lf 31339772813353) (lf 6272631652368769122316) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449927719) (lf 1071986461069115448) (lf 7449927719) (lf 7449927719)) (lf 3309929)) (node (node (lf 5435957263) (lf 1004392885984198664) (lf 5435957263) (lf 5435957263)) (node (lf 5302198343) (lf 7674611224670521081870) (lf 5302198343) (lf 5302198343)) (lf 2105581) (lf 136352529055790)) (node (node (lf 204817) (lf 950362886608748582) (lf 204817) (lf 204817)) (node (lf 5436416017) (lf 855774093315080228) (lf 5436416017) (lf 5436416017)) (lf 9445854497302812360920) (lf 1144050653250650128)) (node (node (lf 61026049777679) (lf 9445363544462503018504) (lf 61026049777679) (lf 61026049777679)) (node (lf 1826971) (lf 936842186350592042) (lf 1826971) (lf 1826971)) (lf 3178761) (lf 13422362670))) (node (node (node (lf 40133852274697) (lf 1135006070465789998) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638576115755) (lf 9445480640251838119948) (lf 34638576115755) (lf 34638576115755)) (node (lf 13282196222757233557544) (lf 9445669817824467091516) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424633)) (node (node (lf 99516071190675) (lf 116007872430092) (lf 99516071190675) (lf 99516071190675)) (node (lf 8560226109437932765320) (lf 738671706507608084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727597867061) (lf 1117009268907638868)) (node (node (lf 1026919682161262724) (lf 1062965521945559082) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762089264516544363790356) (lf 9002866882067200196644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926889558077) (lf 711652307095502872)) (node (node (lf 33538930286643) (lf 6936723444023752441864) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827023) (lf 9002866885365735079978) (lf 1827023) (lf 1827023)) (lf 3326245) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 138552156323916) (lf 1204357) (lf 1204357)) (node (lf 103915996995749) (lf 7674692286165279014920) (lf 103915996995749) (lf 103915996995749)) (node (lf 1925283) (lf 9002857882564526833714) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 10403045515) (lf 1144027563506122798) (lf 10403045515) (lf 10403045515)) (node (lf 11732696719070832541742) (lf 7010609501709550452748) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 8389501035) (lf 138551552344080)) (node (node (lf 12282159239) (lf 1004407180038225934) (lf 12282159239) (lf 12282159239)) (node (lf 114912724033677) (lf 1098959680723943444) (lf 114912724033677) (lf 114912724033677)) (lf 9298276040563618513108) (lf 16643981328)) (node (node (lf 57728185999397) (lf 1004417078730031164) (lf 57728185999397) (lf 57728185999397)) (node (lf 1826967) (lf 936839987327336486) (lf 1826967) (lf 1826967)) (lf 14093889002893308969022) (lf 918817891968040984))) (node (node (node (lf 2483101701) (lf 1134993975837835294) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 9445777875628221857800) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443580645) (lf 1062952873400696888) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 43432789811215) (lf 1135043453861691450) (lf 43432789811215) (lf 43432789811215)) (node (lf 46734412161093) (lf 9445777877827245113356) (lf 46734412161093) (lf 46734412161093)) (lf 17114718443) (lf 13690830883)) (node (node (lf 10671579275) (lf 1004396186398179364) (lf 10671579275) (lf 10671579275)) (node (lf 8781650092566125297862) (lf 8781415881189735350308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114783927) (lf 3892690960)) (node (node (lf 4093943821) (lf 1099005866588143720) (lf 4093943821) (lf 4093943821)) (node (lf 16711884953) (lf 8781713119864653971494) (lf 16711884953) (lf 16711884953)) (lf 17249067257) (lf 12080021544))) (node (node (node (lf 13221798021) (lf 139646432919592) (lf 13221798021) (lf 13221798021)) (node (lf 66524279136297) (lf 7010501415318493364236) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257863) (lf 8560145037491505184828) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 5435957257) (lf 116007603994632) (lf 5435957257) (lf 5435957257)) (node (lf 15503843527) (lf 8781451897892126474254) (lf 15503843527) (lf 15503843527)) (lf 2105553) (lf 139651063988270)) (node (node (lf 352291) (lf 950357389318963242) (lf 352291) (lf 352291)) (node (lf 14027432137) (lf 1071946878650089508) (lf 14027432137) (lf 14027432137)) (lf 1153058410315186392) (lf 10200924184)) (node (node (lf 30240126951443) (lf 7674485120582419595272) (lf 30240126951443) (lf 30240126951443)) (node (lf 2056395) (lf 1098971775351849002) (lf 2056395) (lf 2056395)) (lf 3195149) (lf 16643981358))) (node (node (node (lf 79791760605864921497911300) (lf 1135007169977434158) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 68723570860085) (lf 7010528436916257636364) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712016101) (lf 9445777904215524180028) (lf 16712016101) (lf 16712016101)) (lf 3219847)) (node (node (lf 117110136316053) (lf 950367282910494732) (lf 117110136316053) (lf 117110136316053)) (node (lf 5302231115) (lf 9002749779680795328532) (lf 5302231115) (lf 5302231115)) (lf 112434528969722038816768052) (lf 1144052856904466556)) (node (node (lf 88858040197222780681601030) (lf 1098994318964588586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9003002018649834406084) (lf 8707908128071660404772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 114852675792889672658288700) (lf 810731499300388888)) (node (node (lf 33538661834789) (lf 7010528434717234380808) (lf 33538661834789) (lf 33538661834789)) (node (lf 1585337443753328720) (lf 8781695107665167712298) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3260711) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 136353669906516) (lf 1204359) (lf 1204359)) (node (lf 134702322573477) (lf 9002857859474782650376) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876069) (lf 9445588747533616136242) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 13624500363) (lf 819754092120686644) (lf 13624500363) (lf 13624500363)) (node (lf 140200551833759) (lf 8707709956493916209164) (lf 140200551833759) (lf 140200551833759)) (lf 15906726093) (lf 10940039198)) (node (node (lf 3825410069) (lf 1071979316391034894) (lf 3825410069) (lf 3825410069)) (node (lf 8707854109071898132676) (lf 9445579723841686962196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298276040562678857908) (lf 86864505847824)) (node (node (lf 3154468875) (lf 1062972120223285308) (lf 3154468875) (lf 3154468875)) (node (lf 9076798002143725928598) (lf 7231970444888118886438) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9445881521099733975230) (lf 10603577374))) (node (node (node (lf 2483200005) (lf 1144001175226892318) (lf 2483200005) (lf 2483200005)) (node (lf 105015642841255) (lf 6051171644292049518604) (lf 105015642841255) (lf 105015642841255)) (node (lf 15906676933) (lf 936853181466918968) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 86871016292486) (lf 9298077857433082495048) (lf 86871016292486) (lf 86871016292486)) (node (lf 117111747322053) (lf 6272631653468280750094) (lf 117111747322053) (lf 117111747322053)) (lf 17114718415) (lf 14228676692)) (node (node (lf 10551816850382935736334) (lf 122606552809508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8781650092016033906830) (lf 6936777502612443775012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528440393785) (lf 136347495284752)) (node (node (lf 34637770743847) (lf 1153051261945249900) (lf 34637770743847) (lf 34637770743847)) (node (lf 12765696388744587329562) (lf 7010564482205951082538) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 17249050873) (lf 13825065000))) (node (node (node (lf 2617368583) (lf 1117004865827602472) (lf 2617368583) (lf 2617368583)) (node (lf 66524279119897) (lf 8781388846397831544844) (lf 66524279119897) (lf 66524279119897)) (node (lf 15503777959) (lf 7674728343549600366652) (lf 15503777959) (lf 15503777959)) (lf 3342703)) (node (node (lf 10403094675) (lf 1044957718224109576) (lf 10403094675) (lf 10403094675)) (node (lf 57729259970569) (lf 7231970431693979353102) (lf 57729259970569) (lf 57729259970569)) (lf 16846332147) (lf 100066497347638)) (node (node (lf 1400995) (lf 1004406082405629994) (lf 1400995) (lf 1400995)) (node (lf 1745107) (lf 7231970443788607258660) (lf 1745107) (lf 1745107)) (lf 8389615675) (lf 109961363914776)) (node (node (lf 92487031301390908245950482) (lf 7674512142180183867400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761941) (lf 7674692304856976687146) (lf 761941) (lf 761941)) (lf 3277077) (lf 12080070708))) (node (node (node (lf 83572078723204) (lf 136347495383086) (lf 83572078723204) (lf 83572078723204)) (node (lf 16912982196) (lf 9445498654650347634700) (lf 16912982196) (lf 16912982196)) (node (lf 7449976939) (lf 9445831947411052724284) (lf 7449976939) (lf 7449976939)) (lf 3441021)) (node (node (lf 7822230218758660702340) (lf 1062965519932293132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15772278987) (lf 7010528441314304147476) (lf 15772278987) (lf 15772278987)) (lf 136905641320661) (lf 83566776221712)) (node (node (lf 127005875298439) (lf 950367285460631602) (lf 127005875298439) (lf 127005875298439)) (node (lf 9003002017000365523092) (lf 9445795905419894161444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664527037) (lf 954846689523728408)) (node (node (lf 64324987412517) (lf 8707628889501600137224) (lf 64324987412517) (lf 64324987412517)) (node (lf 942187) (lf 9445795908718429044778) (lf 942187) (lf 942187)) (lf 3506485) (lf 13825065018)))) (node (node (node (node (lf 1335435) (lf 139654620758136) (lf 1335435) (lf 1335435)) (node (lf 134702859460757) (lf 8781505937789120135176) (lf 134702859460757) (lf 134702859460757)) (node (lf 7047258149) (lf 9445777898717966041138) (lf 7047258149) (lf 7047258149)) (lf 3359055)) (node (node (lf 9887797105876965343236) (lf 1116991671687921716) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2105535) (lf 9445588726642895208460) (lf 2105535) (lf 2105535)) (lf 16980484301) (lf 1597486)) (node (node (lf 972861642219094152) (lf 950350790772703252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8707854107422429315212) (lf 6936723459416915230756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800631) (lf 3087335440)) (node (node (lf 128654337392778) (lf 1153044112770859068) (lf 128654337392778) (lf 128654337392778)) (node (lf 729161) (lf 8781496947082539794470) (lf 729161) (lf 729161)) (lf 2105473) (lf 109961766567966))) (node (node (node (lf 10000343173) (lf 136347495284776) (lf 10000343173) (lf 10000343173)) (node (lf 1107989974220161190) (lf 6567707499954620760076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369543845) (lf 1062957271447273528) (lf 15369543845) (lf 15369543845)) (lf 3309923)) (node (node (lf 9346855575561) (lf 950336496316022792) (lf 9346855575561) (lf 9346855575561)) (node (lf 7822338331541218279556) (lf 6936723447322287325198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958121) (lf 16913031292)) (node (node (lf 999903581552427150) (lf 1071979317867429924) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5436465225) (lf 8707664933691781955620) (lf 5436465225) (lf 5436465225)) (lf 66528305946681) (lf 100059450884112)) (node (node (lf 61027123585067) (lf 630578718380752904) (lf 61027123585067) (lf 61027123585067)) (node (lf 2056413) (lf 9445534699940041080874) (lf 2056413) (lf 2056413)) (lf 3187075) (lf 17046683688))) (node (node (node (lf 11208417415) (lf 1144050653250650152) (lf 11208417415) (lf 11208417415)) (node (lf 11511308765289616048152) (lf 747674507715854348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 13282196222757368004680) (lf 9445615774628938547260) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277173)) (node (node (lf 46732801155093) (lf 950350790235832332) (lf 46732801155093) (lf 46732801155093)) (node (lf 114912455598217) (lf 8781496933888400261134) (lf 114912455598217) (lf 114912455598217)) (lf 9224480056519836713138) (lf 1117002671837872200)) (node (node (lf 88255274414891845003001860) (lf 950373881993625642) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1744981) (lf 8781496945983028166692) (lf 1744981) (lf 1744981)) (lf 16980599019) (lf 136349643374616)) (node (node (lf 8929043885775664726162) (lf 6936714436824497684488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369933) (lf 9002857878166480322602) (lf 8389369933) (lf 8389369933)) (lf 3195173) (lf 136351522422836))) (node (node (node (lf 109961364447364) (lf 1135017065582231598) (lf 109961364447364) (lf 109961364447364)) (node (lf 69823216705591) (lf 9002812825677532119052) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906726059) (lf 9445831948510564352062) (lf 15906726059) (lf 15906726059)) (lf 3383707)) (node (node (lf 3691192343) (lf 1153037512479866892) (lf 3691192343) (lf 3691192343)) (node (lf 59928820162629) (lf 7010564470111323176980) (lf 59928820162629) (lf 59928820162629)) (lf 139104933028053) (lf 376848)) (node (node (lf 1035927981061849222) (lf 122608163455032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1827033) (lf 7010528451209908797478) (lf 1827033) (lf 1827033)) (lf 9445872513900345000124) (lf 918817891967942680)) (node (node (lf 64325524332597) (lf 801715504221143048) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990885) (lf 936846584397103154) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 17046683706))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139651399532616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299813) (lf 1152996279987929096) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892547) (lf 7010609522600271380530) (lf 1892547) (lf 1892547)) (lf 3277119)) (node (node (lf 10403029131) (lf 1144026463994478638) (lf 10403029131) (lf 10403029131)) (node (lf 69823216672815) (lf 1062926485121597452) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772246187) (lf 9445795942803289505896) (lf 15772246187) (lf 15772246187)) (lf 1597456)) (node (node (lf 10671546515) (lf 1004396184921784334) (lf 10671546515) (lf 10671546515)) (node (lf 100344827939109294114947084) (lf 855765297222058004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664461525) (lf 13690830864)) (node (node (lf 57728185999399) (lf 129757338239032) (lf 57728185999399) (lf 57728185999399)) (node (lf 2023635) (lf 801731996895559718) (lf 2023635) (lf 2023635)) (lf 70927023726655) (lf 7527091320773662916632))) (node (node (node (lf 1089541) (lf 819741997224280094) (lf 1089541) (lf 1089541)) (node (lf 1098981675319459988) (lf 9002947931467330224136) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7852564517) (lf 882808885621522488) (lf 7852564517) (lf 7852564517)) (lf 3424599)) (node (node (lf 13691363460) (lf 9298077847537477845046) (lf 13691363460) (lf 13691363460)) (node (lf 1630403) (lf 8707800028486463782924) (lf 1630403) (lf 1630403)) (lf 13503584176538450182222) (lf 1335354)) (node (node (lf 1269787) (lf 1044951121959649300) (lf 1269787) (lf 1269787)) (node (lf 12322785372643846045710) (lf 7231889378995314442276) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 17114783987) (lf 138546786926608)) (node (node (lf 4093992973) (lf 1062972121565462608) (lf 4093992973) (lf 4093992973)) (node (lf 14564368537) (lf 9445588740936546369574) (lf 14564368537) (lf 14564368537)) (lf 141304359002361) (lf 138549069316126))) (node (node (node (lf 13221601413) (lf 1116992771199516712) (lf 13221601413) (lf 13221601413)) (node (lf 31339772813337) (lf 6567779557548658819084) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986798631) (lf 1099008059235991608) (lf 7986798631) (lf 7986798631)) (lf 3342697)) (node (node (lf 1140957193) (lf 950352988990685192) (lf 1140957193) (lf 1140957193)) (node (lf 13893181639) (lf 8560054940210190172174) (lf 13893181639) (lf 13893181639)) (lf 1941713) (lf 138549404860462)) (node (node (lf 158331687862288) (lf 1004406082137194534) (lf 158331687862288) (lf 158331687862288)) (node (lf 114912858317001) (lf 936838887815708708) (lf 114912858317001) (lf 114912858317001)) (lf 1153058410315284712) (lf 1144052852273938448)) (node (node (lf 61027123585039) (lf 6272532570977943535624) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728715) (lf 1044928579018096682) (lf 1728715) (lf 1728715)) (lf 3211529) (lf 13690830894))) (node (node (node (lf 40134926016521) (lf 1144013269854748718) (lf 40134926016521) (lf 40134926016521)) (node (lf 94905178124558541550600218) (lf 6567806579146423091212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16712016103) (lf 8707908141265799938108) (lf 16712016103) (lf 16712016103)) (lf 3449251)) (node (node (lf 117108257235091) (lf 122604942196748) (lf 117108257235091) (lf 117108257235091)) (node (lf 8560262138234951729288) (lf 7010501419716539875348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 66528305913909) (lf 1135023667417153620)) (node (node (lf 1026919682161262724) (lf 1062972119015325738) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762974726248130400632852) (lf 9445588739837034741796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926889492541) (lf 711652307900809240)) (node (node (lf 31339638579237) (lf 7674593206973476683784) (lf 31339638579237) (lf 31339638579237)) (node (lf 2089183) (lf 9445588743135569625130) (lf 2089183) (lf 2089183)) (lf 3162407) (lf 112162400469046)))) (node (node (node (node (lf 1335429) (lf 139651667968076) (lf 1335429) (lf 1335429)) (node (lf 103915996995733) (lf 8560136001704948105224) (lf 103915996995733) (lf 103915996995733)) (node (lf 1990851) (lf 9445579740334361378866) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 11476787339) (lf 1135043453861691438) (lf 11476787339) (lf 11476787339)) (node (lf 12819292319) (lf 7231970430594467725324) (lf 12819292319) (lf 12819292319)) (lf 8389501005) (lf 13087473688)) (node (node (lf 6715326495144419672198) (lf 1004417075643023374) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 130306155323533) (lf 7010609506107596963860) (lf 130306155323533) (lf 130306155323533)) (lf 9298276040563618513076) (lf 16912449552)) (node (node (lf 57727112224777) (lf 1044951124644003900) (lf 57727112224777) (lf 57727112224777)) (node (lf 2023623) (lf 1062940778772758566) (lf 2023623) (lf 2023623)) (lf 141304358985919) (lf 1116976278525132824))) (node (node (node (lf 4630585349) (lf 1144001175226794014) (lf 4630585349) (lf 4630585349)) (node (lf 34638441930791) (lf 8781713103371979554824) (lf 34638441930791) (lf 34638441930791)) (node (lf 15638241477) (lf 1071960072789655608) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 43433863553039) (lf 1144050653250650170) (lf 43433863553039) (lf 43433863553039)) (node (lf 97926681079912863791333380) (lf 8781713105571002810380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943823) (lf 13691805772)) (node (node (lf 86871821664394) (lf 950357388916310052) (lf 86871821664394) (lf 86871821664394)) (node (lf 8191291231262545068174) (lf 9002776810074652622884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781943) (lf 109955994992656)) (node (node (lf 7315365925) (lf 1071986468652433516) (lf 7315365925) (lf 7315365925)) (node (lf 761931) (lf 9003074048749571244070) (lf 761931) (lf 761931)) (lf 17249067257) (lf 12214255656))) (node (node (node (lf 1105927) (lf 918844280247222312) (lf 1105927) (lf 1105927)) (node (lf 66524279136281) (lf 7674584201973245181964) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 8707718990081450033212) (lf 15638257831) (lf 15638257831)) (lf 3244399)) (node (node (lf 3422724115) (lf 122604673761288) (lf 3422724115) (lf 3422724115)) (node (lf 1646665) (lf 846754799298215950) (lf 1646665) (lf 1646665)) (lf 1153052362330144976) (lf 954870335466537012)) (node (node (lf 417827) (lf 116009885696042) (lf 417827) (lf 417827)) (node (lf 114912791199944) (lf 1098968476816965668) (lf 114912791199944) (lf 114912791199944)) (lf 1153058410180968664) (lf 98966247473176)) (node (node (lf 63225610018867) (lf 8781289765007005958152) (lf 63225610018867) (lf 63225610018867)) (node (lf 1663131) (lf 1153014971685601322) (lf 1663131) (lf 1663131)) (lf 3244301) (lf 16912449582))) (node (node (node (lf 79791760605869319544422404) (lf 1144014369366392878) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8389107771) (lf 7674611223571009454092) (lf 8389107771) (lf 8389107771)) (node (lf 15638241481) (lf 8781713131959281877052) (lf 15638241481) (lf 15638241481)) (lf 3375485)) (node (node (lf 810731505810817156) (lf 950373879980359692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13893214411) (lf 6567806583544469602324) (lf 13893214411) (lf 13893214411)) (lf 112434676543674628493180980) (lf 10200743952)) (node (node (lf 88859811120685952419553314) (lf 1153037514493132842) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8117540287063797563540) (lf 9445777891021384646692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 114852675792889672121417788) (lf 819738698689347608)) (node (node (lf 33538661834773) (lf 7231889363602151653384) (lf 33538661834773) (lf 33538661834773)) (node (lf 843877) (lf 9003056036550084984874) (lf 843877) (lf 843877)) (lf 3326247) (lf 139650191573046)))) (node (node (node (node (lf 1335431) (lf 138552693194836) (lf 1335431) (lf 1335431)) (node (lf 134702322573461) (lf 9445579717244617195528) (lf 134702322573461) (lf 134702322573461)) (node (lf 7315726437) (lf 9445669812326908952626) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 7453250302387237781643) (lf 7527091336166825705524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 139650796011678) (lf 8781496932788888633356) (lf 139650796011678) (lf 139650796011678)) (lf 139104127639757) (lf 13087522846)) (node (node (lf 31337759285257) (lf 1153044109683851278) (lf 31337759285257) (lf 31337759285257)) (node (lf 8117504253868195217548) (lf 9003074038853966594068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543) (lf 819741997224149008)) (node (node (lf 11476942986) (lf 1071979319478042684) (lf 11476942986) (lf 11476942986)) (node (lf 729173) (lf 7674692302657953431590) (lf 729173) (lf 729173)) (lf 9445881521099197104318) (lf 98966650126366))) (node (node (node (lf 4630683653) (lf 9298086841542593069086) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418983) (lf 6936615359831718608908) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906676901) (lf 1062953972912341048) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 113259295359110) (lf 9298276015816687157320) (lf 113259295359110) (lf 113259295359110)) (node (lf 125908377247941) (lf 6936714440123032567822) (lf 125908377247941) (lf 125908377247941)) (lf 1144045712696983758) (lf 16644333688)) (node (node (lf 999886538786652302) (lf 1004406082002976804) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1712209) (lf 7010564478907416199204) (lf 1712209) (lf 1712209)) (lf 70926621122665) (lf 138546786975760)) (node (node (lf 25841409253391) (lf 5460866824533992112136) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827037) (lf 8560090984400371990570) (lf 1827037) (lf 1827037)) (lf 2105597) (lf 14227767336))) (node (node (node (lf 9597689991) (lf 1144027563506122792) (lf 9597689991) (lf 9597689991)) (node (lf 66524279021593) (lf 9002749775282748817420) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076870068535266164902) (lf 8560172059089269456956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023)) (node (node (lf 12013707411) (lf 1062965519663857672) (lf 12013707411) (lf 12013707411)) (node (lf 57729796874249) (lf 7674692289463813898254) (lf 57729796874249) (lf 57729796874249)) (lf 16443662515) (lf 1116999922186387510)) (node (node (lf 1466531) (lf 950363986388828202) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7674692301558441803812) (lf 1728707) (lf 1728707)) (lf 8523833403) (lf 112160387203096)) (node (node (lf 133602945179827) (lf 8707529810309797806088) (lf 133602945179827) (lf 133602945179827)) (node (lf 761933) (lf 8560136020396645777450) (lf 761933) (lf 761933)) (lf 3490079) (lf 109963242962996))) (node (node (node (lf 900803497552822404) (lf 138546787074094) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564735) (lf 801717703244398604) (lf 1564735) (lf 1564735)) (node (lf 7315742763) (lf 8707908142365311565886) (lf 7315742763) (lf 7315742763)) (lf 3506557)) (node (node (lf 954862087049461892) (lf 1062972117002059788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13893197963) (lf 9002776801278559600660) (lf 13893197963) (lf 13893197963)) (lf 136905641320629) (lf 1116976278524854288)) (node (node (lf 100066766635142) (lf 1044951123972915250) (lf 100066766635142) (lf 100066766635142)) (node (lf 729159) (lf 9445831934216913190948) (lf 729159) (lf 729159)) (lf 139104664395965) (lf 810731499300438040)) (node (node (lf 64324987412501) (lf 8781415865796572561416) (lf 64324987412501) (lf 64324987412501)) (node (lf 106994141370981130044981282) (lf 9003083058147849257002) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567) (lf 14227767354)))) (node (node (node (node (lf 1597579) (lf 139654889193596) (lf 1597579) (lf 1597579)) (node (lf 134702322458773) (lf 7674728314962298044424) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852630117) (lf 9003074055346641010738) (lf 7852630117) (lf 7852630117)) (lf 3457359)) (node (node (lf 9463480452) (lf 1116992771199549494) (lf 9463480452) (lf 9463480452)) (node (lf 2105533) (lf 8560172032700990390284) (lf 2105533) (lf 2105533)) (lf 139104127590605) (lf 12080930868)) (node (node (lf 118757524684948) (lf 950352989795991572) (lf 118757524684948) (lf 118757524684948)) (node (lf 8707854109071898083468) (lf 6567806592340562624548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130803) (lf 109955994943504)) (node (node (lf 128654337392778) (lf 1071979319612260414) (lf 128654337392778) (lf 128654337392778)) (node (lf 991321) (lf 9002857875967457067046) (lf 991321) (lf 991321)) (lf 70927023841401) (lf 112160789856286))) (node (node (node (lf 11074084997) (lf 138546786975784) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220161174) (lf 666609714423037964) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892455) (lf 1044949469739221048) (lf 1892455) (lf 1892455)) (lf 3178857)) (node (node (lf 1140973581) (lf 1004379691844468744) (lf 1140973581) (lf 1140973581)) (node (lf 8412634141899923931268) (lf 8781397854696597929998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2105583) (lf 17047249022)) (node (node (lf 8191210140077751713934) (lf 1153044111160246308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436465169) (lf 9002812838871671652388) (lf 5436465169) (lf 5436465169)) (lf 70926621024313) (lf 918844280247222288)) (node (node (lf 61026049810447) (lf 6936606350433440595976) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810587) (lf 846770192461004842) (lf 1810587) (lf 1810587)) (lf 3219847) (lf 12080021550))) (node (node (node (lf 13356032135) (lf 1144052852273938472) (lf 13356032135) (lf 13356032135)) (node (lf 34638710399027) (lf 6936723446222775697420) (lf 34638710399027) (lf 34638710399027)) (node (lf 13282196222757368004648) (lf 8560226102284798001212) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3252619)) (node (node (lf 10182836929063844724740) (lf 950352989259120652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 128106595131529) (lf 9445579720543152078862) (lf 128106595131529) (lf 128106595131529)) (lf 2007157) (lf 1135017070347386952)) (node (node (lf 98967120789636) (lf 1004417077522071594) (lf 98967120789636) (lf 98967120789636)) (node (lf 64327403610181) (lf 9002857874867945439268) (lf 64327403610181) (lf 64327403610181)) (lf 17114816755) (lf 138548666662936)) (node (node (lf 1089970077883973778) (lf 7674584199774221926408) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14832804045) (lf 9445579735936314867754) (lf 14832804045) (lf 14832804045)) (lf 3227941) (lf 138550545711156))) (node (node (node (lf 1006739467) (lf 1144024264971190318) (lf 1006739467) (lf 1006739467)) (node (lf 34638576082975) (lf 9445534683447366664204) (lf 34638576082975) (lf 34638576082975)) (node (lf 16846282987) (lf 9445669822222513602628) (lf 16846282987) (lf 16846282987)) (lf 3408255)) (node (node (lf 10268893331) (lf 1153044109549633548) (lf 10268893331) (lf 10268893331)) (node (lf 44535388872717) (lf 7674647256766074994708) (lf 44535388872717) (lf 44535388872717)) (lf 139104933028021) (lf 12080021520)) (node (node (lf 31338833174565) (lf 116011630624824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1777863) (lf 8560054953404329705510) (lf 1777863) (lf 1777863)) (lf 9445872513899808129212) (lf 1116976278525034520)) (node (node (lf 31339638464533) (lf 7674647250169005228040) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876163) (lf 1044932977064607794) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 112163608428616))))) (node (node (node (node (node (lf 1106053) (lf 116561923440716) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 7010609499510527197192) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990891) (lf 8560136024794692288562) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 11476770955) (lf 1117005965339246638) (lf 11476770955) (lf 11476770955)) (node (lf 69823216672799) (lf 1098955282677432332) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224444023324234301610) (lf 9445831973799331790956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 13086556176)) (node (node (lf 10671546503) (lf 122605076414478) (lf 10671546503) (lf 10671546503)) (node (lf 130305886871693) (lf 936830091722686484) (lf 130305886871693) (lf 130305886871693)) (lf 139104664461493) (lf 13825064976)) (node (node (lf 57727112241161) (lf 134155384815672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728663) (lf 6936777503711955402790) (lf 1728663) (lf 1728663)) (lf 14093889002893577470062) (lf 9150404799263056248856))) (node (node (node (lf 872488965) (lf 86865311285278) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 9445669789237164769288) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 936852081955274808) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 1171471) (lf 9298276005921082507318) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 9445669791436188024844) (lf 1663171) (lf 1663171)) (lf 13503584176538450182190) (lf 1597498)) (node (node (lf 3959676955) (lf 1062965520469164052) (lf 3959676955) (lf 3959676955)) (node (lf 12322920481182758551566) (lf 7674611236765148987428) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16577880247) (lf 139646432772112)) (node (node (lf 7315365931) (lf 1062977069569114216) (lf 7315365931) (lf 7315365931)) (node (lf 16711885001) (lf 8560226090190170095654) (lf 16711885001) (lf 16711885001)) (lf 17249067261) (lf 139648580960286))) (node (node (node (lf 11074183301) (lf 1144014369366392872) (lf 11074183301) (lf 11074183301)) (node (lf 66524279136309) (lf 738667308461096972) (lf 66524279136309) (lf 66524279136309)) (node (lf 6912794663) (lf 1153051255569743928) (lf 6912794663) (lf 6912794663)) (lf 3195245)) (node (node (lf 44531361882121) (lf 1004396184519131144) (lf 44531361882121) (lf 44531361882121)) (node (lf 15503794375) (lf 9002776797980024717326) (lf 15503794375) (lf 15503794375)) (lf 2105577) (lf 138551552344110)) (node (node (lf 303139) (lf 1062965521677123622) (lf 303139) (lf 303139)) (node (lf 14027448525) (lf 1044925280483213348) (lf 14027448525) (lf 14027448525)) (lf 1153058410315284696) (lf 86871619387416)) (node (node (lf 11142112669538808283150) (lf 6936615357632695353352) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2056403) (lf 1062942977796014122) (lf 2056403) (lf 2056403)) (lf 3293449) (lf 13825065006))) (node (node (node (lf 40134926082057) (lf 100059450884142) (lf 40134926082057) (lf 40134926082057)) (node (lf 1548349) (lf 765688906225369100) (lf 1548349) (lf 1548349)) (node (lf 15638257865) (lf 8781695117560772362300) (lf 15638257865) (lf 15638257865)) (lf 3506553)) (node (node (lf 99516071190661) (lf 950362884863918092) (lf 99516071190661) (lf 99516071190661)) (node (lf 8560262142083443769480) (lf 7674584206371291693076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727329169461) (lf 1135043458626453624)) (node (node (lf 1368103) (lf 1071972721200316458) (lf 1368103) (lf 1368103)) (node (lf 134704738771093) (lf 8707800041680603316260) (lf 134704738771093) (lf 134704738771093)) (lf 68727329366077) (lf 9150296712871999160344)) (node (node (lf 31339638579221) (lf 765686707202113544) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826975) (lf 9445669807928862441514) (lf 1826975) (lf 1826975)) (lf 3211559) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 116562057658446) (lf 1597573) (lf 1597573)) (node (lf 134702859460787) (lf 8707709954294892953608) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990819) (lf 7674701316454277955634) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 13624270987) (lf 1144050653250650158) (lf 13624270987) (lf 13624270987)) (node (lf 17114325175) (lf 7674692288364302270476) (lf 17114325175) (lf 17114325175)) (lf 13429788191944845590604) (lf 734173610880778264)) (node (node (lf 1253401) (lf 1044957718626762766) (lf 1253401) (lf 1253401)) (node (lf 130305886822541) (lf 8560136008302017871892) (lf 130305886822541) (lf 130305886822541)) (lf 9298276040563618382004) (lf 17046683664)) (node (node (lf 57728185999369) (lf 1044957721713770556) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630359) (lf 1153012772662345766) (lf 1630359) (lf 1630359)) (lf 140204578824383) (lf 7527172385566955733016))) (node (node (node (lf 2483134469) (lf 819741997492781086) (lf 2483134469) (lf 2483134469)) (node (lf 34638307680295) (lf 9003074032256896827400) (lf 34638307680295) (lf 34638307680295)) (node (lf 15638241445) (lf 1098981670956531768) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 43433863667727) (lf 1144052852273938490) (lf 43433863667727) (lf 43433863667727)) (node (lf 97926681115941660810297348) (lf 9445795892225754628108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114718439) (lf 13826023502)) (node (node (lf 1302559) (lf 1004400584444756004) (lf 1302559) (lf 1302559)) (node (lf 8781650092566125297806) (lf 9445498667844487168036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372063017957968363702) (lf 112155286683664)) (node (node (lf 7315169293) (lf 1099008065611399276) (lf 7315169293) (lf 7315169293)) (node (lf 1007709) (lf 801734195918815274) (lf 1007709) (lf 1007709)) (lf 2105599) (lf 475176))) (node (node (node (lf 1006706695) (lf 927851479636181032) (lf 1006706695) (lf 1006706695)) (node (lf 31339638497305) (lf 8560027917512914272268) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040911015) (lf 9002866895261339729980) (lf 16040911015) (lf 16040911015)) (lf 3260783)) (node (node (lf 3422740499) (lf 950362884595482632) (lf 3422740499) (lf 3422740499)) (node (lf 57729796874309) (lf 936826793187803150) (lf 57729796874309) (lf 57729796874309)) (lf 1990771) (lf 1116999922052169780)) (node (node (lf 1351843) (lf 122606955462698) (lf 1351843) (lf 1351843)) (node (lf 1728595) (lf 1153011673150717988) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 100065759117336)) (node (node (lf 92484965266054652776169490) (lf 6272559592575707807752) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2056347) (lf 7010609518202224869418) (lf 2056347) (lf 2056347)) (lf 3178773) (lf 17046683694))) (node (node (node (lf 110511187370119) (lf 113254932627502) (lf 110511187370119) (lf 110511187370119)) (node (lf 8389107765) (lf 8707628891700623392780) (lf 8389107765) (lf 8389107765)) (node (lf 16712016073) (lf 9445795918614033694780) (lf 16712016073) (lf 16712016073)) (lf 3391869)) (node (node (lf 954846693886673028) (lf 1044951121422778380) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15772262603) (lf 765693304271880212) (lf 15772262603) (lf 15772262603)) (lf 112434676557187076642734132) (lf 83565568262160)) (node (node (lf 88859811084653856798556166) (lf 1153044111562899498) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002018649834406036) (lf 8781713118765142343716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139105067245757) (lf 918817891967893528)) (node (node (lf 64325524299827) (lf 7674611221371986198536) (lf 64325524299827) (lf 64325524299827)) (node (lf 827459) (lf 8781713122063677227050) (lf 827459) (lf 827459)) (lf 3457327) (lf 13422362682)))) (node (node (node (node (lf 1597575) (lf 139652204838996) (lf 1597575) (lf 1597575)) (node (lf 103915996881045) (lf 7674701293364533772296) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852597349) (lf 8707908135768241799218) (lf 7852597349) (lf 7852597349)) (lf 3424585)) (node (node (lf 1155085) (lf 9150404814656219037748) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 9445579719443640451084) (lf 1564861) (lf 1564861)) (lf 16980484325) (lf 1335336)) (node (node (lf 3825410057) (lf 950349691261059092) (lf 3825410057) (lf 3825410057)) (node (lf 8707800064226900869260) (lf 6272640672762163413028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523817079) (lf 86865311154192)) (node (node (lf 15704875170) (lf 1098994320172548156) (lf 15704875170) (lf 15704875170)) (node (lf 8120901717) (lf 8560136018197622521894) (lf 8120901717) (lf 8120901717)) (lf 9445881518900173848766) (lf 100066161770526))) (node (node (node (lf 4630814725) (lf 3892690984) (lf 4630814725) (lf 4630814725)) (node (lf 135802505322663) (lf 8707502790911056789516) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443547845) (lf 1098982770468175928) (lf 16443547845) (lf 16443547845)) (lf 3162467)) (node (node (lf 113260302033034) (lf 9372062995410194464846) (lf 113260302033034) (lf 113260302033034)) (node (lf 117111747289221) (lf 7674584203072756809742) (lf 117111747289221) (lf 117111747289221)) (lf 17248936173) (lf 16644595832)) (node (node (lf 999903581552459926) (lf 1044957720103157796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535523156041) (lf 7674647265562168016932) (lf 44535523156041) (lf 44535523156041)) (lf 70926621122617) (lf 139646432821264)) (node (node (lf 61026049810471) (lf 6051162634893771505672) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810643) (lf 8707664936990316838954) (lf 1810643) (lf 1810643)) (lf 2105593) (lf 16643981352))) (node (node (node (lf 11208302727) (lf 1117009263874179112) (lf 11208302727) (lf 11208302727)) (node (lf 11511025036863824265240) (lf 9445471633052583362572) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1908841) (lf 8707746011679214305340) (lf 1908841) (lf 1908841)) (lf 3178869)) (node (node (lf 12013723795) (lf 950340894631034892) (lf 12013723795) (lf 12013723795)) (node (lf 99135754527527676485877768) (lf 8560136005003482988558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577880243) (lf 136352529055802)) (node (node (lf 1351717) (lf 1004407181917274154) (lf 1351717) (lf 1351717)) (node (lf 1990867) (lf 8560136017098110894116) (lf 1990867) (lf 1990867)) (lf 17114833147) (lf 113259898847256)) (node (node (lf 819754100241744018) (lf 6272631650169745866760) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1024093) (lf 8707709972986590625834) (lf 1024093) (lf 1024093)) (lf 3277089) (lf 112162266251316))) (node (node (node (lf 109960357789828) (lf 139646432919598) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638576148527) (lf 7010564465713276665868) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449960491) (lf 9003074061943710777406) (lf 7449960491) (lf 7449960491)) (lf 3539325)) (node (node (lf 954862087250813060) (lf 1071979316256817164) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1679437) (lf 801722101290909716) (lf 1679437) (lf 1679437)) (lf 139104664576181) (lf 10603446288)) (node (node (lf 126456052375714) (lf 1062965522482430002) (lf 126456052375714) (lf 126456052375714)) (node (lf 12618104419557378146326) (lf 765703199876530214) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 9445872513900345131228) (lf 819738698689396760)) (node (node (lf 33538930286629) (lf 9002776794681489833992) (lf 33538930286629) (lf 33538930286629)) (node (lf 1892581) (lf 846774590507515954) (lf 1892581) (lf 1892581)) (lf 3211577) (lf 16643981370)))) (node (node (node (node (lf 1335443) (lf 86864505929758) (lf 1335443) (lf 1335443)) (node (lf 846776247694688404) (lf 8707745983091911983112) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7315693637) (lf 9445795913116475555890) (lf 7315693637) (lf 7315693637)) (lf 3391829)) (node (node (lf 112159649513604) (lf 1144014369366425654) (lf 112159649513604) (lf 112159649513604)) (node (lf 17181425852) (lf 8707745985290935238668) (lf 17181425852) (lf 17181425852)) (lf 1135037413930598604) (lf 13087703092)) (node (node (lf 972861642219094152) (lf 116008409301012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1695823) (lf 765702100364902436) (lf 1695823) (lf 1695823)) (lf 17114800375) (lf 112155286634512)) (node (node (lf 4093992997) (lf 1153037515835310142) (lf 4093992997) (lf 4093992997)) (node (lf 729113) (lf 9445579733737291612198) (lf 729113) (lf 729113)) (lf 8658083965) (lf 113260301500446))) (node (node (node (lf 13221568645) (lf 139646432821288) (lf 13221568645) (lf 13221568645)) (node (lf 1107986125593821334) (lf 6936642381429482881036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7449944167) (lf 1062977062656868408) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 44531361898509) (lf 1004380791356112904) (lf 44531361898509) (lf 44531361898509)) (node (lf 8412670170696942895236) (lf 765690005736996878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958097) (lf 10939220008)) (node (node (lf 253977) (lf 950352991003951142) (lf 253977) (lf 253977)) (node (lf 5436448841) (lf 9445534696641506197540) (lf 5436448841) (lf 5436448841)) (lf 113643749955258445950812216) (lf 1135017065582231568)) (node (node (lf 34637770711055) (lf 7674476113383164837896) (lf 34637770711055) (lf 34637770711055)) (node (lf 1827019) (lf 855777391849963562) (lf 1827019) (lf 1827019)) (lf 3252619) (lf 12214255662))) (node (node (node (lf 7305658333200028598407) (lf 819754091852234798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638710399019) (lf 8560036924712169029644) (lf 34638710399019) (lf 34638710399019)) (node (lf 13282128667113555558440) (lf 8707800054874742849596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375481)) (node (node (lf 83418980840614172431630340) (lf 1004396184787566604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8560262142083443769540) (lf 6272631656766815633428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727597867123) (lf 1117004870861127756)) (node (node (lf 125356406513826) (lf 1044951123436044330) (lf 125356406513826) (lf 125356406513826)) (node (lf 64327135043605) (lf 9445579732637779984420) (lf 64327135043605) (lf 64327135043605)) (lf 17114816747) (lf 139648178307096)) (node (node (lf 1089971177395601554) (lf 8707601867903835865096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353237) (lf 8560145027595900534826) (lf 16980353237) (lf 16980353237)) (lf 3260709) (lf 139650057355316))) (node (node (node (lf 2885787659) (lf 927853678659469358) (lf 2885787659) (lf 2885787659)) (node (lf 69823216705583) (lf 846753699786588172) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040943819) (lf 8707908145663846449220) (lf 16040943819) (lf 16040943819)) (lf 3441023)) (node (node (lf 10671562903) (lf 1004392886386851854) (lf 10671562903) (lf 10671562903)) (node (lf 59928820162573) (lf 8707664924895688933396) (lf 59928820162573) (lf 59928820162573)) (lf 136905641205973) (lf 12214255632)) (node (node (lf 22542605918217) (lf 127557509644344) (lf 22542605918217) (lf 22542605918217)) (node (lf 2023641) (lf 8707628905994274553894) (lf 2023641) (lf 2023641)) (lf 9335178535360133824700) (lf 810731499703140376)) (node (node (lf 64325255864357) (lf 846751500763332616) (lf 64325255864357) (lf 64325255864357)) (node (lf 1876131) (lf 1062947375842525234) (lf 1876131) (lf 1876131)) (lf 3473723) (lf 113263120072776))))))
set_option maxRecDepth 524288 in
private def p18537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x330627a8501082132fe2d68291053d32f61d5811c99770f9c1468cb9821204da65bc3ab144d32ce1d3846f0a9532be33d867899570f8424d857c8ce719c433746218c4215ac3328672841307241044ca187563282652c66f194719c433e4ca181fe047264ccc990cdd323628f83e508ca10442af84ab0b21289e081811c944b13c427c84108bab18d42ea46678c6618d43334a23820614ac11e4a218aa215aa281c51f0a0628761d18546943704ac09b4a1787ba0acc1b649fd88a611441c949f58a56164a4f7c40b0802015c0bc49d38082322c04e4613817a026a253c585094d029611684430c2502860508009014926fe1d5811e8caf055432b465b886e1432274c53709d1077e0aa81de8cb3113420e465781aa085464f4613828e05f40e0816c8bef02340cc45f185420c0c15845e98c56184a2f2c795027e1d322ebc08703390b261648022855f0a841af82ae8b9f03540eec15503b91536024836901e915162a2837f0a99172e33585ca8b7316e400245bf829208ac0e842c185460c3c16045bd8542108c1af82b08b7719a42f8458187960c622bcc57907761602277c2a30581133e328865a82bb053c021815c883b01640bc4233829e27d20b9c6690bc905962df85e8821719442eb40df8822008c0b98411004614b408582408103053c500841d13a602040f08a1a810310744e98a01029e05942ee8a1d0b9e288c32e89ef099e285c0408161000e05e40ba844d044e08cc51089fd0832033406f826114160864512835f0a7213442fb81d281bf059432e89ef099e285c0a7808102c2001c0ba8233008626fc1138a230b9e177450e841d01be08640d28a0a899f059451185cf0cb213ba040c41d13a610e451281650bba10bc17184cf1402288429c841307ee19744f78a230b9e287401a82a1029e05dc0bc804d00b2272c04086570b76285c11989fd019a134400284eb0b7a16e232bc227083a274c21c8a2502ca177421782e3099e280451085390826288c2e784ef142e08cc32b465d829e1972511c14f029627bc32ec65d02c20fe40cb465d800e00240bc8401033119662e7814f0b7627bc0cb819507f219722ddc25f04c616ea2e7c14f02be32840ae44ef82ca053c2778009002205841fb81788b7727f41058a0a89df10744e985dd143a289c512835f084628040a785bb0086058421784351442288c29c85cf09de282c105865793fa134465185f789d617c42dec6690cad13be4e9835f084628042b384ef0cb216f42fb8c8d04b1173e1fb8165029e32aa2ddc1651402053c2dd8227045227f41058a0b195e10d40b0800702e916ee20e85dd143a289c06f820b1416329465740df93a628941af803513fa033465185f10b76173c06f4a27829e10e40b0815f0012010c10c89bf141606c40d28a23033a27ba0b2c14f02ca289421c8a27141608640af4ca3819a073a513ca2713de32cc4df8ca302ca289421c8cb5829e1972651c14f033211ec6514cb382ca2894658c43913cb053c4f24a2782ca289421c814f034a26fc4f2c04302c11976004816085d311ec0cb416593ca053c32e89fd05d2089c4f58a0b02ca288421781610086130465741658cba27f41138a01045a285c4f58a0b02ca158c14d8a2693d7053c10589ea82cb280429c8417030a11040b2845c995b0a8c025843b0579133e1ad835f143a0fce151804b08760afa0b2ca010a72105c32e89fd083a274c0a7863f0b7a191c32c84ef09d20d6c1af83f3099e2874151804b08760b040b282f7041632b42478a22995b282c113830f137e06940ef89ef00320672174c9e5083a274c50085dd143a108c01a835f195a288429c8441030a0ba42e8c5e50b7618f422e42e994020614220814913a60ba4001845d0c7e16f42e880df991a037a652c9bf029e3292656c65d13fa053c217816102be010c1058a0b195a32be65189be995b10bc32e89fd029e057c1058161008626fc5058009194b06740d289ee994706c4511465d829210744e98a01019a134411581d30be216ec32b85dd143a108c1af84eb0a7214dc51084c7144d10760a78047083a288c21a8160883b011c500814f194626fc65481e1042e084410e8a0b13fa28942b3814d09a210740b083f707f210bc510853909d2195c2dd85e50be219744f28cab03a2098465289ee9957089c0bb465d829a0614115865c9953011c653c14f02b9329604381989947011c0a7815d042e06c4505465d85d2000c0e9431d8702090218bc31d07720c5a307c5cd0cba183a650c043137e00240a783f9086a288c0cc81a913dd17760a7804b08760582242c0430139066e32e85dc81271214049819a993f13540ee4a1b83ce08044fe8a2513eb10e426a81dd001605924f5c1d703b2002c1fd81648173052c02981b502dd02de05b801101712736028844102dd2726046819d88f606724e2c9c9138a27340dc89f4938b07140dd89c4939327ac4e481bd143532561f18c94993b021c04e4c9b8906066223fc12b00450ba6220817085c70ba41be82e288fb11fc23e83d08c3f0ea409044638ce2187a230c46307da118264cc6710c5d325e1f182c505da0d141964c95858a0cc2649c2ed0625324626c81dc991f12040ce41238756048208cc1230702046224ec43f08ee12a224ac495093a1042646c9d302262802645c08501120f42644c0d503b5) (ReplayFast.packedGroup 6 0x22be2d185a1115d34660038d189acf011c6b2c43902c520be1438825904a0a2413f882e904b20941408866850f20cc13d8287104d22a66b2889d115209fc4344d65906621cc13c882890670a0c13b82851065356e2158d5a9ac7128419a832a81ef03dc1f54767886a058a38cc7670e31199e271865f8aa2197c2c4453f8a7e199c1f54767828605043b347198dea04fc38c4d618b421d122f9c6230be5082613582089abf08ec6754d5d88de35342a2838d0a020b9c6a882de8a0f141c2bc4c938936324a33cc5231a9903de33c862c81e303dc00580f08abf147c2c9855f0b2d356e21485789ab3155413f85889aaf13f46a9cd530af1355604381989a2f015c68b4d53898215126a8c03f09dd353e15383d09a9b16dc6594d4b89660caa674c4e719d135261558c5299ef16b467b4ce98aa633a2314c6290bd20ab26a3c4330579351609580b1026919de21b82b88c07180c33b44d389a614326a1c10100ed3506041809c9a7f091c29f42c5858a0caa69ec1030241125624a8d090aed0c161d883049a27125c6894d3b886e0afa69cc2bf08660c6266cc5b119b134de02c817a99270d1c64945a58b4a155c69ac51f0b2119c628d86709a670e440904d3181fe0482693c3a107be126c1a58a170566349a149c293026d0c9e19386808af70d242bd4d2f87b2036c27383509a5b0f2c18d4d2b9a120f4267cc4dd19f134a61c6854a9a4f0c4c18b82f11a4b010404e44db8a4e075426d4d238762161a686c4111a170bcc256832a864f18741934cd38aa2145c2c34cd199be164203ac01100e9332e2aa85170b4216222bdc2c50659150e2a18d090af532362a88568939b0444501467b8a2e19c62a885888a270bb4195450f8a260fec2874005800a18a2335c52b0b2510ee025843b02c519a62ab85908ccb0b1416f4663807600fc1b64653856a330a328c3ab1a19192e1eb8d0a8c8f042466846458212334a118c51b046118d62d58c8c894f10fc25346098692332a174c15105d117c60a982e886cb107c2f841d3830e27320cbc151032d05ae0a4816a829b05340e941d1829a07420e7c14d039d05be0a4816e82db05240b642ad85420ab2158c2a105610d461a8836486c30d441b0415b828e056a301c6090c05189e31a86268c4b19ac312460d8cd618322edc66b0bb518ee335864686ef19941bb46398cca198a30cc6710c3117ee33d85fa8c0f181c329462b8c0e191230ac6070c29171e31585c68c0b194430245f98ca217e22e9c6510ba50fd633483f48b7319a42dc46378cd2192a1fac63707e918a631d83f48c4b18e41fa43b38c520eca1bbc62506ed189e31383769a4311040b8c14902e10dae1d083dd06d5347e07f81369a030eac6804a1b87ce286a03dc15500f516f601a85bc8bef054c2fb441d82a210724e4c1531391327e0aa8c9e8467084c1194c9b82a6326a648c1551921323e0a98c8e82c7053c0b142b985460ae215fc2a3057d136e1ab84da82bf053c0af4161829e05820bdc15102f506560a9819482f305440bc417782a205da0bac15102e90dce1a9837286db0d4c1b6437186a60dc215dc2a305750af615182bc865b0f8c19649dd82a6065a0ccc15303310cbe1f1832e86570f8c195433187c60cc2199c3e3066516661f285988b230f942c8459587ca1652040c08113b9076e0aa81da83af05540eb41d982aa0762644c1551911048e081812282770f9c09d413587ce04d209bc3e7026d164e1f285928b2f0f942cb4cef8aae33ba673c28f19cd175e0a985d68cb3054432c409382a6024a68ec03f062933662a385450a86147466c4d1b874e11bc2a4455f8abe15742578c8d1982151209ec3e70279346600980f282730f9c09c465f8cbe14fa68bc03900e534561eb85510a2e342a689c49119bd112622484709a230e4408e4d0f81fe187a686c51f0a8e152c27a8c8c9a170e742d1823b0ad533960758ce499ab053c66a4d098ab6156420846178cca185a683c4970922104233cc67b0cf21622682c49b0af1340e27e85469947155413d851b0b1117f665185fc9a03148c2a54cff89fa151267ec34b09990dbe1d2836e93eb0f9c14989f486c70d441b142d785860b5a67dc14f0441112e2a5844b072533de28f85468b83088467b8222800b001431585c086df14241b749e1831e278267cc35101b20d9267bc04702c1332e1628cca8c4718d4311461b8cf6186a67ac039013906760a9819c84630a14118436b86a60daa50bc353142d33ce1c083910a8d33c61f0849b0aed150e29084650a8533be1f285a50a3e164a676cb9905fe29721b7c35307be0dba337c5b1195519561f0857c846305a411845ef8caa17ba330c35306dd08ee29f866f0ce2198211cc239072208ea675c55309c633a6135856a99cf14ac66e4ce58206338e1d2811c99bb0f942d48cdc86530ca405b4cb9877a0ed465c4ce18ce217f232fccaf0cbd337e29285290821187632a861c99bb155c2c9436f81d60dba66dc5230a8d3366235841119af12442ad857699ab10bc0af4cd387ce0a346688055027533461f3828d1976286c0948022999f038c01145f58cca17d2666c5210a3a1042665c4b3065533261f282910b260f3c09b4cc78abe15742084cc586a60dba1b5c2b306d5330e1a9836a8c6718d4319407b81aa075a03cc079000e01ea646c46b1919)) (q (ReplayFast.packedGroup 6 0x233447488d9035a23d26cecd9d10b9264e6db89530346264a6dbc19f035a25920e9c14903a536d602b80729b67054c0cc8409004526ce4cd896f034e26ca59cc043167136c61fc81609b5f021c0ca4dad885e279246fcdad11be068c47a4dad834206bc4b24dab91b224ac0d489389b5310bc6d3c03d02c123366d381af0356264a461c8c3119a24ca4c0c5e10b8e01a2466c8cd031a26026d3c935036224e26c5c7e70fea09ec40b4d61889a05ea4a0c05702f5243e1f28d610e81241e227817691ff0f9444885a1111922fe48388ff031606244878da1117d240648081c3036e2412480c901037a250249bc38907160902436c05902e920b61f283e7105e20b46c5886c893b0c8424e48d387ca167c2d1888e9187230c0c78189126d230e469818b1185261e01d8076930b261c2b389849b2f11346cb4da580ae05e26d1c05702e9368602b8d9f889a05e26cec59f0b4221626cdc0bb009e01a240fc3e5103e366c144827d1095366e1f283e7104609fc4104913922624140e28968922706ec0dc89129b33167c42d4d9782f2005c2084d9580ae364e22781788e2301440b846ef8dde1c426c8c43f08bd363e02981c31b0d36361f183e7016d362e13c8876903f0f941f38837107e0a0440f4d89822e01a26c3c44302dd36061f183e507ce20b444580ab0e6d20be1f283e7105d21be1f183e7104e21bc055872a9af302346474d3788be34ae31585ec8ec31bbc3b081430e211bbe09f81410ddd340e3c881410df12fee0898748966f113c20e4b078756152a307c031055a183c04d420385b632b20f6c1ed15ee080c59841ed83da07ac5714afd8b66340a192c2c306760c92573cae7160e2d140f88bfa95cf2b9c57e81fd166d2b9e0f281e715cd2cee69581fd03ce2cea695cb4903e22ffa258c3a307be13ec66142cb89620b2c195467b8b3a19ea677c3e11a55337e16e842d007e0afa66ec39b06760faa045c0d30116008a619c39b07ae0faa341c109051a04ea1bac6810d061874319832306ea0faa3b6c4d10b7d0af601f842d05ba0af2348c251048e094c3b646878d0e050c3484c1b87be0f842774c19886610dc2bc4c1789023552593cb2716aa06845474b27834a067c5264a6d97a629b40d58b2694d3089406a81de94cb305c5328a6903462922532c1a914c9305e5498b5903422f5a528ca51034a06ac5944a5194de067c5284ba1803a003c0514b8f971e2e845f081a515312e860d381b114d52e3e6268bcf03522a2a59cc43502c12c0653f853d152d1c5e38b826304ba2f5238bcc4b04c22f7a379c6f3028604fc38b4ac98872057a282c5a90a0a0a7a53cc70101321fc2532c1af16411dd6006809c8ecf2c645c6876714b51416138850519ce1f443ba8ce70b52155c2ca8cdd0a5214143d6825102b215dc25d817714ca1f840c887be94cb09c458f8b77178a329c01e818713cd285e0ac8251169d217e13187e08f1b2f340f28b2e8a0b141466e85a90a52339c42f817711362e94115878c913708bc1148b8e90bf141466e85290b52155c2ca8ce702ee217c1178229097e0fa45c5485f8b52155c2ca8ce719ba14a40bb850510be08ac2d485570b2a12fc1f48c3290bf0fa425f8ba08f1b30e41178b8e8eff1c040a087988eeb339c67782710a0a1b563ed87f703921fa2282c5a90aae1654282857789022772282cb0119ce09c42d48a170a0a00640058ca7013a1b0a282c27119ce16a458085050aee3372361c6d50d86068c0d08a788d872cec0d48a448aef285c67786c319de285c44d838d07220dfc2ab85950eea12ac25d84bf0242047401d80f507be36042bb8cdf06d2005416f80768dab2edc58e81af14c91b0e36b86d51ad21b0a3bac7750efe1df43c38d690f191dfe12287e88eeb2fe45d7885f0efa050c3994525803203d2282c505160233741bf8ce704e216a450b83910aae1654090811d159200ec6538d37097614940d18c1f0a7a305a292cb3f0a7a2ce2282cb0119ce09c42d48a1719ba14942ab859519de1414564877517fe1dfc60c8bfd085e306a60cc1a308722cc23bfc51109762ff23bacce70b52155c2ca8271142e1dfc3ba45058b5209c46738a170aae1654282877f15932eec5d7853d09762ed23bfc77f10be2fe2282c2710aae2c042d483df0aee14140af8ce7142e2b2460c8d3797fe306e0d18b30983309c4673877495931dd45d74893991635e404e485f836606e45c28d3715911dfe3bf8253049a0644449477f8efe091c0c887808eff06443bf477590be0934123877490bf1ddc129885e9137225c44d8d6910c12c062d4855709721652103c20716022cf41008ae0960307fc0fe8b00840f300457b820716612ff65fe8c03184214e460d4bfd9b0e306429b8bfc9b0f14f429a8c009b0b10d40af4d83808203d269bc44f1a6d36061ef84970a0a15da6bfc5950b2e14a46634d7d82861bf26bdc3d507d5012e023804b06d9285e0ec84d909ae164a1d0c3a1142d35e6020804506d911fe082813b0272041c23f476780861d9a6bbc08301690c162b4809906091d962aa80f68de71d940a086f29aeb05043764d738b6a32aa082c129020a04da6b8c5c70c8535be28c85170fd935b61bf8381199135ae14885929abf168c1eb8d5e8be709dc0c88be48adb12342b642098be608226b4c27703222eca6afc4e31abd) (ReplayFast.packedGroup 6 0xa7a510c5210a3a10445128a2098a712cc2d24c478756151a60acae303ea2d32241c48313b93026295859897e303fc09d4bb7804e10541818b2785a60ab2575c3ab0206048c65b85231543340466d86571b4208fa329c39d1abd01c6081861f00e2191227fc4ff0746194a1b0c39506c1224e1a98892953f0e9c6ae455f8b56157a536c37d1a510b1e16382de88d311a42a54a6986b20d5c0ed4231849208c2196c017003a0a94059832c944311ac2a2446788da119a4eac2890cf527361eb8cea88cf119c20849b386aa353a4d6cb2f16e606a452b49a587ae28824cec4e51209266e2e9861086c30f4c1b0499586b20d5c0ef431985da0d1c18c4993856e0db24c7cc31188e069c5e6498b8c1a18fa1a2c2ed068a0b124c2c52b051e165a4bdc2ed068e352a4b7c2ed0c1125864b0867c85d70f54175496982b22d3a4b2c5570b4e32aa4b0cce104c9257600583fb03b90efe02483be8fcb0aac3f2477186fe34ca303c6070bd91da63b480af0ee1255e271890492a70104077435187b20d424a7c15916812526015815a8cb734e418a45cd80b202ca269c50f07960eec26982b508620c4a29fc39d0a7d10ce1b6865b19890ae621982b882cb05942e6494598a60c0c54742c9854a0b2249ec5cb0b890d4606d83508adb0f6c2b6456b89c215aa301c55307b6180a0f6c1ed16822fdc0f88b028a5f1014206852f11e124e6041893892770ea403b493980aa02ca1d9c2410472149c0ee437786ee0eca49aca690441245604180b280b705d40bb805b13f90dd649a83748b5316a448a493786fe0e0411e466b851e19aa49ac113022e2752495c1e515fd162e295859686eb273458442eb85d60ce425183750b15199e28b8666922b155c2be491382261882301c56d04da0644301491184fe03da2b6c5530ad90c761bf831c8c07180c132456d84da15b2487cc6317ce069c641490d89c21234646490b868203da484c55101ed241628c8d3e8c33015c03b43058ce618641ed848d0609198e0c882648237198c08d4901800e002405948ff91fe2f846088261189923fe47f8bd704ba2eda47fc26304be302247bcbc70a722fc2478c2a506aa0e4a3ffc33f06721ffa472c379070e046a469c3f9080211c2468c379070e0472466c37f1a21231e1c2835703ba08fa277c2e705c210b427748c380aa00e403b482597ce30541308c628edb1ac435980228da31a8c3508022844b089410f84d503bd19462d586508b0707a43b64287904a160c14344f584e21b4221bc3d309e90efe21b83be917f00f4653429382120a4a44fc3991a5d18261f2860886cb00c41b24589843a359a191c5170b110b0e19d82c3064508ee28b823b14411b462d984fd0af11b3644f86cd09c21b4244fc4e509c61b921a8c4e706a118861ca83d909c2168c1a8c62106a1221e155848d153d21be28f85ad160d20d61d58cf69067081c58581e515d520be1e7857c905b2c9c536482b82821a12414c00f003a027240fc15714ca06b452846c785460a9c1f0849b06350cde19b8d488a6b2a8429a8a9c8d8b0a9c1528d4a8ccb0eac1aa82a50a46040c1c945658b5634d227ac39507d50f061a48664877f0da415f43b580220272160c0070022027a0eac04508660b020dcc3bf119a09d427a89371b1a05441c4838b047a075440f83b5117e06e44a7892b0312264c0c588c712c227bc2148d968373207c0dc83c100ae05e4226856504be21ba2b2c97b131e062c49a43c191860f040cf88d1031225ea1e0c935034e130449c43b5877e0f044668275103e13d449b8d8d07120e2c11e83b51b6236dc1098913105205841fb843502f215fc0088057105615944c2809d0d8a063c3634829808600f42b286c50d8e063c4bd81a511c91b1e45e81a511a11b1647881a5131d15964638961031e253a27ac3e507ce20bc4168d75106609f444f43bf919a0f8c1f383bf09ea02dc48244f5877e13d414d8d8d122a15946c68909098a069c488456587d2243227acd8d12150efe05388cd07120dec1df84f50d8a23dc0de8901129e25bc2b289650d8e24ac41484c10a9520a60f083e70982258421f853d0316106c22e86410bf21c6612d810f0e311b1e4b7894f07120e2c1f3837b086a36dc0b0854b12c2011c29e811d0e31159605388cd11ee24040de895312de0f041c483b506f612240d685650afa24ac41a8db70a96243a362c3bf09ea23341e08389076a0dec25c84bb132615f44d9854b0d8a254c4b28565106a243a362c1b50d8a069c4a28db112691b1625c89491b6224e227ac8cd0536255c25e899c877f2334469893b077e13d419084c3099626944ae81a7131513d61f187c6877f23341df899b12de26cc0d2819f11fa2ce449e43bf919a234c1e083bf07120dec41485470a96119421584fd09ea13042438d810b3e1b143638410905336042d083e307ce221c41480ab0e65234e1e08389076a0dec25c84bd097615f44d9854b11a623fa49dc8cd11ef25a44ca81a5033e069c47b893b167226b26dbc44d085e058400381789b630f8c1f2844f02f212d40038db0933b06f44ce482b87ca0f9c4158891050221d24c2c98512f535d61f283e7105a20cc417883091eb04fc6ba48e9832a27740048db091b302340ca48cd919a00240ca48cd8be236bc466816107f2277241ac3e307ce02a40568834919b))) (q (q (ReplayFast.packedGroup 6 0x2fdc5fe84310ae614340f0821b04322bdc59880330836056c0c68da513f52736228847b88f60664008817891231614250852b08a20e342628bc3083a2afc19881c50642222a431c047042e329a20bc41705a600d23e2c04702c11f0e1eb8d2f19d11ca607583a08ccf050c38442e781321bea058c0b10f8108562ce866681631ca410a80ff051a0a4413a82e70de21f2c3e786990d361bec3e4839d0b4235bc2aa83d301ee0cf41a183410f8e1f0c3e28c9700de0ea468780b1023a00ec66746f181d6338a173c2e70b6a1bc43e742e784ea1f3c17387bf0f961ef42d08269048e30c2378c88d0f7e328c33e86730f961f344e687bc85cf1efc3e587bd0b42091c69942158f821bc414b8729042a33ec3e64215852e16dc65086f1051a08543df8ca1075603fc090803b194e0b9c41e8cc510c51ca63a5871b82861bea378c5b7052e0a3414888910e521cdc395871b0b3e3714378824904da30c2448c7c11bd622446e2c5b7052e0a3413a80ff075604846d1826d0f7e167c338867d0ce60eac07f8121134a13743d485451b5237126f5c2910f9d150e2a182a309610b9e67d85b701fe0eac0908ca10a5a00ec6a984f909f603d4009801f004204a403b8d09026a19bc6a4834905cd33ee2db8d569123050c3a545438746150a446c88d0b42168c448488d911e167c44645c199f617022acc59d0ab10cee43e833b111537a659d8b0892d3090c4b449d19bd22c0c08b89d09bd3044c08889fe9bcf16d46f044db89ee136a6f2c00902c50dc607583709aa3012c6b24d0d871a147468642e788de0eac583838d0a8a0b7c17384fb09f23542608c297182108562e782150a3a311a649c3e11925378e14b813a89ab0d1c18b421589aa0852296c52108ca152a118c219159103ee07d82308807100c29681dd047937861388c8c9bbf0f7c1d184fb19b1377614b8504964f050438448f1805a2c9a086c01700420434478420989ce036c44f82450411357e1478240970b36fc4f14907844e05a412181c9170a0f94483805b078e34d22a1c4b109f60f7c60c85429a8f05dc48384510b2d14a60bb89070a5219a269bc13b02720e441e78d6a9a5705dc4368175080a001c23f49b3803a008409689b2858b0d2416243379b0a2b242bc42b9859a0ae419b4d2383d2357a014c115005201b205cc4410171074e21f845f0c7a05cc0db81d28173117c69580b899bb0e9466142af830e0aba4cdc0391a810abe22082d3083e34dc0e94035806a0aba30ec0510882061c0b845bd8b7a00d41af861c82df11040b74809807e351a340c2fd018e1cf232fc70b01322022230c98b08c118764cd80e08c3708646b243b18dda02643aa43af8cb21512192c52b04810c8e2d0839d06760eb4192861b0c3a18b434083eb075e0c8a1d6c39d0a2e0ec41d680f68ab3138428b865e89b7156426d42c399ba128c316861b195e348c1614ddb85362f72410c82104fa09fc411482190420a244254dd98f7609fc3d74dd782aa054411c4dd58382161441f4b2788322c9a6c4c3f102e117460628d8882df17440b74dd387ba0acc1894dd198e22f740db8b9e9b9f167c3a14dcd802a006c05a4dcb86ae0772367c0ff02691b3636686ce9b930b4c3074949884a2522367c6e30d9e139c3734dc784c606cc11788669b8b30c45af817d173d194e25d86529b8708742834dc18016077a6dfc18903062c6a6decb9502fa2d52102c205166107be0f781ea9b7736ec0f481ff166536ee5a081f317ed3246147852b144632442c945079b4e046224bc4970a0d161e2fc8640864f128c05683270b0d34a6291823c8bfb09fc33185fd1ab1344e14880ff1a3e34a409d4c9987360cfc2b68c991af53416682813a974b344c25c8668933f267c02d8ba48cc7154c13686629a670a5c14e8c3893eb27d41e7829297e334cc5f8405d80ba05e2329c6350aba1592080c5190ca501be080806f0c3d36e66378b5f1b63068c5ee4499893210426cbc4290a8918a615086289b1b147c2cb42bf885a0afa6c0c09d010a04d26bac011001201da532c6fd02821e523a2c5a10b461d12039c011001201ca528ca6514a206c40d38a429acf00e464e4d5f89a205326aec41b02b5353e0be815a85930ea4164802300de0b826a5c2910a09350e08e8d430231037606680dc991328541698c5a842b08546444d498026006405a4d3f8b46168440e4d398a2e146444c4d33811604da697c6750c6610da664c0ff0b5a147c6644d29999234461bf808a9a0b0eac045c121023a015401d808a96f700f43b3c42f02c5046e08d85a10ecd210613b8b7a8ecf168c3ee85050fbd046e682811b05220a5c46c8d110ece168444c886502d22102688c5a11132092c420476797122ddc0d3819f034a1d9a682c11b10d9191e1ac835301e9046e07f8cbb051a04ac094813b0766054402c811b0c8e008c682803b0ee208f40ee840302f1341665d812901fe0a3409d83b3119a08f40ee84030839191e206800f03ba03d4466823c823703fc146813b197604a41d9805902a20ef408d869f0c8d046e1d280e9023533de26a81d899d7013c01380bb00d5338620a844105aa117a605c41903a60ab430685e68cc30e943304b5d8a1209c468241eb83d62cf460581f7180107ae0f58b5d03ca30ba0f5c1e303d62d32662c269039205645994c8d851a) (ReplayFast.packedGroup 6 0x337c16d895f1a7611044b5853908b905ae017817d014b01442e8403f807e0124462891d00a20314254406d80662374017817d12b601b401f8049118a247402880c7095101b64ad88dd0bc618ac2f085c7078a0d4c1db806d12be110422f82cd0cb60aea036c35319be0afc46282cd00a222da019c5e30c5617842e3817d06a60114019895f19be0afc46282cd0056014408b806c80670d4c022844108be117416685391a7625aa012c00106a600946a78037005e256446e81d5118e0a5c4a8400180020096210841b12c613044af4001800217ac2fc85e70bb60e141c38167048205344aa822d02fa0d4c1ac8d4f004a00cc48e8257021e03ba000c385070e059c120814d12aa08b40be8353014a16ec2ec80011a4205c44af83ed1a9e00dc015895919be2312000c17d06a600040288d4f1aba2314213895f19be25620a6c1e103ca29a44a540a592aa02944b3822d070a0e1c0b3824102fa0f241e383c5076e05340b68711037e2314481852712720ca446e895b01921c5413e8700829b073c4a88955045a0e141c38167048205f41e483c7078a0edc1f881d1129605342df800302d609fc13e829d0b26149c41841d1870a0e1c0b382411329073e4aa822d070a0e1c0b3824102fa0d5c1ac81f703be252c12e81cf03a2000c6c448c7835a067c4b146079242045446744a982fe00ac0fe81151302353a221c4431b1e181c25448b9802e007405941fb83f62a8c63e82ff19011a06168868083f707ec64182fd155d07ee17d8303154d07be40c84e7102507ae0f78dbb03d507be0f781fa916f031c03548af915e024c46c832e915f35e464780930af635d2456ca9516b606bc63645a78b4e2e92448c02d181521962d88d528b3b1674432488f804e366a2a1c5b10a85222e1488d36864b040c19243ad8b420eb2080c247020120ce2da8b5c88470d644194035884600d243bc59d19a50cb6153832c89ff0f7427f46c58d8a08d206fcdd701bd21961ed890c90bb16dc54f4833870e231a417c39713390cb61968234903f167c4d247678a421134583474384e21f7a368cc8516e6063451846cb81620a52363c15913b22d1c0c38b188d5f06dc0e08bbe8c9f050c386464d9afa1d32302c3dd132514be1178b308a4f0f9c1e88387026d14461f08272833723640cd450d947a29040f48a3a8337066c09c45098df2140e0a1874889df1c9c2cf8724896b04241d944a78226095a251c3ab1a6111de2d185a10dd508de15184dd09c6138434f82370d650db6661821d06d911c6108821306e511b61d382e485171aec2cf86bc846b08d414586b686d3352c19d432387ca352c1b44235864608d2216c51706730e742aa85a112210c8e19d8685085a0ce407f83e705161abc13a80b1051a02b429783a90d520c8c35e446790521b1a216c01d002e16bc21644498522347a216c291016a34da215c50901d90e3607f852e86e32dcc55781a117e50da62ab89b285170a2c11ac68d02861a12086c5ad001e0084086850301d9043628f85ad07ca0a8c1d1836d0776164c6b5828f0219081e11a820703d207cc60a428b8d0a0cec6648021081a0a2c11381df0d5e102400e8405002e0ce4058817b016a12d4056836909461af21b4cacb15a208ac55e433b90561a52102c81f14a107ee0f581fb040a36ea0fdc1eb03f636ea19cc01d002e03fc05a813a85eb16b46c6428b801e008400e80170da210340108405002e040c3328523196e05e411f81dd041a06e211bc3a506e108d6103883303ce07c45a64219948e299c0d18a84833704ac0ca413d877a20ba025c04b0a56148c2288585103613243e7841d02f207140dd8011032a04f2025c4a1046e0e440258059033602dc50d80b4833708dc1c6839106560f3417a81370b99012e0cd859b0942012c266413d958a14f455f404b89420e341988219033616142cd852b0a4e148c11b845107220dfc0a8804b038a06ec0bc8da5000e004400b8235051611b423382e11a12306c2be8cd7046206544e28487157e2acc1e68189027a2082145c47111a610ac0cc8abf0a6e2b1a11ac4511b4a14ac6db87450b4622e442e833d08ed012e2958523111a14ac365838d0662166c291833b0892012c0a884511a12149c291838d06fe05e46d2800705c213bc60d84951ae609c4288404b8a4611242cd852708a20dfc0a883df085a142411a804b0ecd08d611a852b08a20e341bf828b05660da44458865110a0ce4573442d87be335c66182a308210cee2cd837f08da10bc216842b1ab60cec23dc3df19850cee11a852b08a20e441bf827102f2369419d812110ca3464573428b9b4a0b8210cc19b0b0a166c250852b0a4611441c684cd0cb20cc445b8219067a1d0a10cc58510b60a2c10c865d111e36940e28477959e2adc0c489ca8433161410c8ac2851716140dd888e84330714447419b8a4616142958219115a114423d819b0a6e14f4291852b046a1304145821917da166c29588af046e15cc14f421985d208dc291852b046a13040cd828b0b0a08640e2881b05d21304228853d083a2b1210cc88f0a7a14dc5da8bed04321c5a145c5850b3606ec447853d10ee097c1318c0717fa08662b9888c83371304262819b07d230f20cdc5230a5616144e688910376223c23b84c10b3608d4293822708a2129c326864f03361814145825f04c6)) (q (ReplayFast.packedGroup 6 0x12f42c9420982861d8a0f7c3e106290746131878c82e334cc5b281e51825043e628810f1819059e6a080071aed043e1318bdc821b0a9411a88b909660cca06ec10d01ba1d441e784490efd04360b3855d079e043408781d902e2112419d81d1075616b40f786a10d32241c34b41ef90de157431a41d183a204040eec7a302821c2a0e8c797039f050437f417181ba04340b3810f0e9e04043ad81cf05ea0a440b841cf821e03743a7810d02ce1d2c13b81c90aba076413585570b1e09cc602410f81ba0f3c149810f02e323d43a3410f851e16bc06ac0d5130904361e780dd0e9a112453240dd83aa03741e78143027e05c206ecd7d02ce03742ae81d9021a0a4408782450392050c37d827717f1043e0a186fe821b0434104813f0f2d04360e885ad0a3e043c2ae81cf021a0e8c31a854a83ab050c38041d1827e1a4a0e7c13f0f4103766be80dd021e059c2ae8557079e0eec0b68143027e073c0e88291026e041409c83810722041c21980ed001216bc2cb84b3016907463cb81010f31073e1e7817185261bda0b6c1430e15037608781670aba155c078850f01ba07640b8816d0fd21b540f78245180105b6271825302da30043f381c90fe905c62ae81d90aae143c0b3854f0fa61f6c3ec87d10a3209342d184e10c963124600858d04ba30da06ec3cf01ba04fc149879481bb059c0b883cf039e04fc06e41cf8b460e7c1e7854f04d60d4409f82930f4105c61e7813f05261e8a0b6c25301b6139458541678aae059c0b5c64f0eb9059e2ab83cf0892056e3d281410e19053608e893b0231051e0fe8b3481ab0c946488a2301aa047e6ca811881e7002c03b40e18872331a06ec2930f3103460da81bd173503361ac8dca812b02544d340a5924e26bc1af89a2812b26bc29c898280db159c4d54069870e0de4090404f824203ca000c04f118a0004494838706f201a42c4891d129a047c08a806d0e9101a6027896b012a0004494804712d623141c1838506f217740b08959129a10bc4af854905ca14e40c78068812b2534027891d070e0de408f804f118a0454000892906a617744ac835f0ee601b60c1818f127e36dc4af404f929a000449483c7070a0edc1bc804f0b1225ac6d38da910c60fdc21a895f0a9225442bf89630a72159c42c81851b4a24fa027c91d129a0004494803d06a60e141bc8da71b52177421c895f12b225ac2a4835f0a72215c0c2893f11a236d201fc41b0302110422f400180022532019c2d3112100ae2d087fa800735d404e40018066000449f815106ae0d540018967089e3654462802b031200fc23c8411082610a4218815b12be25ac2ef85390bf2045c12d403f807e231c4a840038006013c2508001127e0f1c1c2829b12aa166409889030cb2257c0c5812f104220fc14088368007013c2508001127e0f141c1838706f2000c32c8da112060ccc46281210312045c3b4400392da013c097803312be106c0c5843f0a7a117432085f90005013e2508001127e0f1c1e28383070a0de4036804f066619644af818b012a25b42c8854b01490256250804f00da000449f8383078a0ccc32c895f03160f241e3838510da0a6c65d85991045013e0368095007e013c4a840958942000449f83c7070a0de44b68591012a3694226895f0a96062c052c53d10b5025601f895109420f1c1c28591118a06240d6885512c61314393833d12b501b60368955053625b401f895107d2256c26288c680db00fc4a8858512da013e26188c6807f01b41a98359009e01040778d41007e086c4b5820d07920f1c1c28387053a0a5c09a896d188e25542c9823d0a6e22a2036c001127e013c4688d17118a06241e48387052e04dc3b0404f807e0e1c1bc88dd00da23140278095123a047c08a88dd018a1bb204ac95f118a0e141c38379043625ac2a485390242031408b86f4809f01b4462818911ba00bc01f8033000224fc32c8903009e01f404a8117111d02560a385c30b8a176c0ad894907de25ac2dc820f0436252c066891c80db000449f805700da000449f803f00ae05441e483c506aa0d64052821b0076008c0688659012903464b5838506f2257c2a480cf8a721eda052c91d11a22fea034c2d310a100fe01f891d022600fc4688001127e01a4462805700661dac036c18b1b3e257a034c03f123a00cc1c3837900c2062408a811f0ed500fe1a980f1070e0de41ac80f500760482019c35703c207f40f2891d0b9e252a012c0410c8d00060b3800103c2108c0a6400182fa0d4c01285e10b8e00042138421084a106c4ac896312d6257c0ea8cdf11ba23140178051018a01ac03482cd022a0efc48e400186ae0d6400082270456077c4a5400392da0e141bc895f0a9614f438c40018002237401285df0bf205f41a98359094e095c48e810f12a50006012803312b200dc2f085df099e174c2ec85bb02e600040be803f035617a44a8800312d601b44a580a5123a044c06e40a58076086c323400392a209d41a780a5123a03844a5822b1a4613442c180cf000603440b8844702d611141ae86270c0209942a984e9053225b20b5c2b105f20c0427684eb0aa614cc29d837681c30d5c1ac820d03b90296089835f01c101b61ab8359041e077201fc0250066256401b85e10b8e05f405288c4806717842e3803311ba00fc2f1862b02fa0d4c036816b118a) (ReplayFast.packedGroup 6 0x16fc5ee45d185fe0bf4637880918b5173e2608c6a817b02f456e45c581921c122e1c18b186116fe4e48adc8b7706443a540af991231aa055c0a90e0e02bc37d40a9815202ac3e345b9901a0aac40245b383422a5a2d3ca7f168206845de45a594fe16665a081af185501d601c80750139107e0ac841e8b2715441a8458f814e09ca2c6c29b15d5160e45f8ca7008e04622b2cca50ce1100e5ad8a9503422f621d9c3b3080605e22aec29b1861047e1468dd707ce047a2acc01b0ee914ee05083dd112514ce3c182ab0f0912be1cb85588957061c670435584220d5212bc30304ad03a61d280e8882312bc25584b3046a1042293c5a5095612bc62982351449149621c8dc285730bdc15c45199342267a0e9c18703a513462908d0c893b05446954399837a12721a8c39906a10e861d0821b06d5110e19081c308850bc607f86f0856f0adc18942c989360d2c6e980e585e20e84159834b01ca0b22256c5a7098a1b1224ac2a5054e13421f7cc2d177a06f456643ed986e2d0c0f98bf881d303a430243db897e318a1e0c4b30ac9088643881691091087e10f822087271b2434d802285e711bc1e042ef87c21252175c1af16c9087e67c821e80bb0e4c4fe805c857732d40cc408d80aa0232117c4bb160d0436153810c81ef2fdc5c4822f1845038e17786b30d622c9c3d080ff07b63284251803b0b6e038c40a82dd0ab6124427a83ef01ea034c09a8d49095a0bcc0ca848681c7038c40383db164e1e8417787f50d661ac416d828d0e12332440b87e70a3615541a083d50b6e02c413a859f05d603dc407839b1002149415d43db964e1e843fa80e3100e204c1ed88151a96143c40b8d8b1ade1c241ea839d0aaa0fb448543db90260bbc59387a10fea1ac435980e3100e0f6c2a985270fce14641ce85a309ca205c6c580f706821c22293c0e3100e204c1778b270f421fd435886b300e220042d18c988a4b0d2442e450f851a379c194411f8cca0b6a06ac1030a560a3c6af8a230b16035408f829e89f3037433544eb81620b6a1e5c347192630641e543399b5e2a5a094c577090634d2091c1030756048c2918cb70b662a82071c7f50d621acc1778b270f42038c272881681c7038c59387a1051a0bbc35986b10252205416d881300e220041eb85170e120d0c19c87c8820316dc57540e385de04a440a855307ae1ac435987e7164e1e842758813073a168c28c81010fb2139407f88171b1603dc384833d0686203c4008d450752343c037811d0076038c3b644eb85de2c9c3d080ff0252205435886b3199216dc16d88170162167c048826d03220a5c5ee42bb8fce1f6415d81c91806090c3da42ef8cce1d62094c49b0b6a13ac6a588170cce1d6409482ef01fe204c1f687e70f9202442f98297131e092c3da44ed8a36111a08fc20d023d0bbe65d83cf051a375c07f813b020a119c2da8de119e2022c64f893682533284251803b075614b41f383e108ce13b432380f5003e04a466c82dd09f20bba276c49b09e913ae59387a089d3194406e856489cb16bc68944998926126226bc42f08721522268c3330469133e084828d0a4609046948cbb025204ec2d98de1193e0eba17cc5ab0abe0be2254c4a9099e2d5c0d88a4e899f06b40d78a9089532aa45b581ab18c9129e51f8b1103522bc2250ca1516be06346354479952e31bc22ec1a917b911360d48a0284b72c145a181f117f1086612d8bc7043206845a440a38146360a13ec27d18062cfc0ff8c2084fb09f45a781f3189100ae01587f688930a94153832b0469111604385d7193615f2219c5f1090615f21e5c3cb05963422051c0190016028a16ec3ab0a5a28945108c46814f029c1388a6484cb0eac66d8103196e195c69440a784e2029c326411184ca044408989e684cb273c08b8aee823700e44cd8d80814f09c405382971942128c01d85b301fe041409d80f500aa12c427d854505ba261a053c0ff1a9610cc1388445089a029c058813b02362182053c0a70892071e1468328814f09fc07f8091032215541338227052e041409b813b177e075c09280a71766099411585ff0bde071a226cd4b0e85112644c85a1112d111614b84448123065446c80910269111e2aa819104fe25846ac444584e21ef407f82710866352c50d819503220a745f2827f0fbd10ce13887d286e70f7c1b9442988522bbc5e581f5175d10a62148af503ce2ee2214c20103d22bb2213c9dd032a0fe46f244259aa2330a211c49b014110864958de885130a243e042ef85de33ba20fc24f169d0fc600c800b01390fbe004852487db168440943bf832209fc579439f81b6093c571437784fe0a043c9414786ee051c57d437783ca079c572435d85760eac66d4325851e0c92039c055016e02d40958d1f00e50d5e1ce890486ab011c2e783fb02c50d3e6118b51069e07fc0fe8c4f0cae2c321a7cc2316a207946024329820a042409d84b508061072180c30104fe09dc423430190860a1442542f98a3e03742c942db81fe341468f42bf81fe0a4409d8449079e16bc6b68595096608d46e6808a8577076467b84d7188d0ac626e881e853302c468f429394fa2cfc0d08bba84fb07940f48b7484bb097413e8b230352292a13ec1af034629aa12eca9916c206845f0425b843206a40d78b1e84af107c01882ac811b023405a424d8b32)))) (q (q (q (ReplayFast.packedGroup 6 0x5e205fca0b137a02fc4e3441980b235da0e9c41b0832177c0e982d3141d177e15785cf8b9e276a221c44318ad176e6328bd503522a422e9c5d318aa0b5450445d3859e0b44506418194920604548441b883631922e8cc5d16aa063450545cf834627a22e5c1e503fa2be2239c473095510fe21f8c5e8b9317245ab89db031e2d022e4c5c90312062c50645c9985206344ff45c598ce2f540de8ad68b8709444a745bf979e2d440d18c4c88e706140c08b4086ff107448083f702c10c260bb817507ee001c0b0405386fe014c1848b9885fb11cc62f82fd1525165662b8a8d03522f42029c37f00a6061c63283031521164641d85a31079038628f8d350a8a29b422a80e08b172b6451a81af156912965a88c4d091706bc54541c3891612940d78c6d03862b6229fc4830b2912862508b98883310645cc441b96ae068c5ea41d398da31945ac8bd7141e2e6420d81d28a032b6455a81a3158113ce4f48a11037a271a26cc1b713c50dfe62a8a09030e2e4a0b2c16507ca162c2cb837f00b512ae5cb8b1b03162e2217ec2fd18ad12965ad81c31569128652e81af1635122e54a81c31469120662f8b55035e2a3a239c94505fe0bec54640d181a22e6c5bc81bd1575034623980d1036e2b6a239cbd903862b0222ec87f067a1cba221cb5303462f4221fcbd303462d5220ccb1b03462de21edc7b90f9a05a43f5407d80fa02ec29f43999162168c459434d8f9616843e7431f8f6e16843dd430986062972166c4f314390aee3e6859f0f9d0ab66d68ca702c214042a242038e6e167c39a41df89b2077a054c79301521bea0b7c7cd0b461f2a0b2c385078e1642035c7330b461cd2013c02700d502f6405859f101902e63ae859f0ebd026e69f881b0b3e206203fc7230b421c9a029c9bd141e0c0c504404d8e8a373c3a04031932e26241af8920805f00bc25c8339006200bc637805318d600a425f803f8bba0c5a014c0290b7e28546ca816e805300fc5af8c1717ba10540148a151b2a2e7c2ee8c5b097e318c16780b9059900a601f8b5f00860bdc0268b9f00fe318c0148c3080ff305c5ee82f70616316c01981b51a822b72014c051088212ac16a863d0c7e190c0b9860d0b8e1c4447880290456316c5898c0d042210ea026c061089e2cdc0bc85dd15ba013462d8c8911e200b430a85c900d603041ed4053805e014c54b8c6f00fe2d7c217845d09020aea03fc02f0bc2014e6378dad16be00fe60b8db0805f026c6358053005e176450a8b390bba2a5c62d8c8900fe106425284c518c500de21a816100120672017c05300622d7c04d8c6b017a2e7c0178add13922f740d08a97061a0c3c01b8c6318b617a41678643007d00be5af809b18d602f45cf818100a631c401882f71b1e179c2e5860d006e2a5c03f802f0c2500de20d82f7061a0c3c6318c5b006e0d3205ecc71013631ac21f8b5f0836014c01882f7017a2f740d08a97061a0c3c6318c5b006e0b3c156860b0bd218dc321839908be2b740b284a0817b026c6358b5f00a631c44e48add0bae024c54b80bd1b4a114c19984c518c60c842e187b2817b31ac01882f7142a128405d820305aa32241848c6281371304029cc71006231bc04d80bd17ba06a40d18a9716be010c6d68cb11b4e31ac2ee83f70826014c6d2816f863e2e7a029cc5b054231bc6388c6b18e60bdc2218b9f1ba205bc02982cc8887015c67e8076817b31bc17b80bd1b52369c32e85dd18d60fe42098439173e316c2fb8c7305422b7402981c3063e05be0a4843f08e6361c0b785e70c76189426f848e817b31bc5af81af1ace2a5a04dcc7118de00c417b8a150672026c5ee81a9152e36b463584150bba16fc05e409b942a31bc239803105ee19745cf848b18d610540c380bd08862a5c01388d915ba02ec03e809a891700c46d685dd09920c5a221c30b0916318c2218adc891701146a0433998de2d7c0d18bdd035e0ce205eca15017a316a18fc1851861059602a8d77068a230a04dcd8f02ca026a166c99b15b9095e02a80768407009c03e8ceb127a026a05ecc8911e2262c6c84031806202f42ec803101422a5c5af820318c6095c0d08bdd13922b7405f84b918e23254190870684af00c405e80a1152e20242e88c5b0ffa0b3c2e740bd8062285412b80a1152e080c63180bd0ba6177a12bc0310b9e28541018c6301422a5c01882d50bb5080e2628030817b32b43408c5a806302846378a970062318c17f85c48063028454b8c6f063e132463584150bc62d7c01e820318b600c418186ab0e0a02f416682570bd206a43218da717ba10e432e8c730af22e7c40584410916116c26f8628817b01dc02a80bc8bc702842f0ca97035e31ba18fca15099231ac18f85bf831e30c218fc4bf18e213246358c6f082a0c7c16685bf01422a5c6c8863f0c1a095c2efc5dd18b50c7e0508a97063e31ba2dfc0a1152e16fc63745db96be28540d084b917ba31c44e484c115ba31ac250841b087e33ac6b8845e8bb310d46d345d38552130417144a5818e0bf4307434d859e0ab218fca150bb2318c26484bf18e2129418f834c8a7f10541818dc8894b31ac50a85d308e610fc20a802706060b4c5db86d90c1617a431486370c92190c252848f08be116c28b83d7031e137c29f45d9818e0bfc39e82d10ba7316c65685bf835e2d7a03fc07f00fa) (ReplayFast.packedGroup 6 0x271a101c4ef0406130412c84f30b8a06f40c68b39036d096601b85c881832b5c50680c118b906d6001849b0142000c0198151095a131425c84c1036a02b403f81c30b9219740de41b58006126c0508003006605442a184910936130425c84c5036a02b438484950b9229b40b7871f0e3a0cc415c872082df05bc6668cb281af05440b780d7199a17e20e9c401093d06de0db8b5a837b17141f7818f031613cc1978403036f2ad40de8b20836b36dc67f8336832f0aec334418185ee0c3c0da8c5915a606f45e8406b80d626f206bca250a8900ce01980d18972000a05ec3f1025902ce06b81d680d727a40d089da8067000c2f880bd0006176403580bd029e02cc6c68291021a00ca059c0b3000602f40358b39086a053c26281611b0a1124003800919f6151453680d1016a134468584551981034606880ad040502ce260800280ef11bc03b406b800602f42628449086a053c0b08007001201ac0598181052235fa0c0c00300d6131405e8003086a058400380090166323414f81b70d9501ae00180bd167213142ec814f01a202b403584ad0385032606180c880231314008416f8862365a070cb57152206845ea40bd817a000c26281b70f5103260648a34817f0c3405040bd80061304239401187d220b2001c003017a19740088338817b000c00880bd18de2f7418f81d2817b00446dc40ad817a02fa008c003015a004400180e101590046008817881c310040cb40118022065205dc1c50e6102b60708003015a08146db8c650bba02ec6ca8b37097e283c62f82d502dd02ee00180ad040a0c240708bd71b6e133463685dd0b2a3194549832f130a283c16980bb15b2016420e837f07ee0a340b08b8f001206ec2c280b5069221f205dc1bd01760b9c396834b0e5d038600180ad040a038459b8d950bba36dc2ed81810b2a0b4c0b7c4bf05c602f417e83170e7903860568003040a0c2c19781810bb60c244c2816f02f2001c0b08ca70872125c2a280e1031e02a20b7c227040a17742ca82d3082a0fdc21e816102be011c0f084a701c205bc08a82590b0e116a197cda707ee3692185c0ad040a36dc00142bb8a5614a2056c2570006364c18582bb0142000c18f84cd0696179c0568a0e8617000c15d80a1063e0c2c227825702f10c7e24289e50022177a185c4cd0696179c05685ce857b34043b3817a8577000c6cf8257800e0ed20e9c1a9152d070e39985a10e6d06fe4df8391160d06d6169846111e103860708a7e830326f40d489e882df14f458080e183522ef205ec0bd151e02ec56a40bd818e030451a40b9807a3592054cd9d0b463662046c7230b461c92013c051004d000e001802e80a7369c6d4830a80070a7c05e84c9097e02a42ee808d000602e4148810d11d203842ca85db1a0605bc06880b712020d2412b805309560b4c1a38398817302f426480a9011a026c2a284390b122b242928da713a202e205ec29f000602a42ee82fd062e02f414887b1030212ec0e941818f6223a4266842f1b5205840da8047023227442dd86f2817b023400180a90bba0bf418b80bc82ff10e46d340a9811a000c10284a102fe12fc26480a9094a14fc15d81c1037e22b46bc858a82ff000c0468181040a05fc6818cbf09de340c28180ff0121060600184a1040a02340c0809b0a7e17bc25d84730b210606046809b052205fc681408d8006023465582bd09061774102408d8af2000c04684fd066e081425081530a4e070c25f84c9115a02a42528dd50b0a07040c082e71109070e0018579011a13f419b82050aee15e427d84cd08de19dc17e87b102ff0fa4280408d811a23a4046831f038613242bc84391b4e0cdc2ee80030af21624292817f13a2014c3a4431f8af210e40b0800f066e13dc0a785a90aae104447483b9090e33420bfc5790b1214940bf41c3800602342ee82fd0af210e46d383370b121494474817f863e27440da877b03221e2a046c003040a128404684bf099222b405484a50a7e07041a640a9894211cc46c8d03038602c2046c003040a024c250808d1a9617bc2bb88d9065e02a42c5408d800608140468577000605fc18f408d800608142bb8003099a081404984a108360b1418f84190a02117404681c28837234c4ee43bb8776160215ec3bb1a5905fe26682fd057a106c676843f02fe2d6417f8a48887f283c17f89bc861710e42a241b596f22ef40c189e88067194c07040039b5e000a014c83d0b3e20fa001c003008635041858b9f17ba2b740da85dd18b636b46358c6f0142121417b80290066133450a834b1ae90c2e0018043196215e46a082ad061612fc068816e8617000c6d680431a8232c42bc82ad0136222c68181d387d22e54613818518b9000e6dc8003097e10fa001cdb9014210fc26483470006059c06841b787d206da001c0a1099a0d2c185844303a600e400145ef8aee17ba2fcc7670a97152c1d380788bef36544c28da28bdf23640e145eb8c0e25e22f3c0390c3114066de8c2689b32ef461581a31681106e2f38a0a836f2e545e981b718c1106620c8b851711106620c817f1b7e2d0220cc9db02fa27fa056c41b099a0d1c18584190886140416985c91072213c056871c887f0fa421f44ab93d2136450840e1829e0382239c4ab08e630a40be8b568bcf2d540bf8b9480c71c7c42680630edd178e00385df87ee)) (q (ReplayFast.packedGroup 6 0x13401240eb809a22fa074c04d02b9039e02681b881cb03a407240b781d20b22056c04d043d02a623383ca811b16c416e407f8a42112a02ac04d1919000e2cd8002809b09c402a804d0152207202ac055009a056a02ac05500fe01343fc80a9011a026c02687eb103234cc12587b880ff015405680ff009a02a4133828d197601fc048810d143604ec09283cd0236016409987cd01361fe40c8827f088e29ac28b865e80ab0154056c04d0eba0134327406f81fe2fc2026c04d00de1dfa026c04d015201bc3fd404d809a0bc4056404d81ce038c133806f009a15442cf87f70fc21f0402b82850ac90136133806f009a03fc1ca85510b3e0f5c1468cbb0fee04ec50d83cd00ae02dc3368675023a32bc319837d00b221dc6b183ea809b1d4402687f681cf0154056c06f0155015607f85b700aa378a038cc390a3205f45b2406f80e202a408f80eb053a03fc14b813b00aa0bc407180710aa602a4133881b0b4602dc02b84e100de047433a83a90c4616e41b0405589463284056805501ce01da08fc7a702821c3a056cb070a8a086c4664071852e01c42cf80eb015a0a1c14e80b503222f942f88daf11d231e41758a9a816b1e4c0a086fa815b040c08680ad00fe27bc6d289dd07ee369c14e837717ca2d940d08a9a80ff040c3b8807f023102b6081810d04ae05e4228807f144e04641d485e6811703fc08d8d25023101c62cf80eb04ce01c4045829d011a02b426e881f0cda32bc6518ccb0fd102b6046859f01160a5c17880e300de028463d8a9b09c2197a046c27b04fe1efa037cd1f079a0ef407f813b05e201bc1a3808d1a820c6432d84b9068902361e683bd01fe039c08c811b1a3901be68f83cd077a03fc50d813b01220bc42a9826702ce02d4039800700de046432d80b7041a085c26484c50f6e0a4c12e86d104c603ea045c0ff197a16dc25180e70436311c2a2851500ee005400b805509d604d409285fc80e303ac07f809105e2038c1ca859f0aa60f5c133828d1976047c6eb813b143604941e68059021a04cc050816d011601c449b841d04160fdc20082cb093e0cd412e83eb04fe18bc04680ac82db1a6c13f85fd0c06145c36f4133868e049e165841c821b08e4120820d1199016611a80b500b204fa075c0eb0152038207dca73035e2cba075c10d01f603ac2cf82670e8e1d3c09384ed0e9503ee08681330286167c37f86fb194619fc2fa80fb0df104ce2cf874f194619f4339856d0eaa099c40f84dd0aa60f5c3a581330eb610b402b80e307421d4c1a186ec82671d2c3a785b719e6151423281770e920244068410d826604342cf80eb0e8e049c0b6413399760494084828d021a167c0cd816d0e3609fc0c885fd177e1454089813282db1d2c3ad85170bf90596339881e821b0434060413f9bae3444120413380fe0efa086c52302120a3409d8d290482083c14e83ae81f31c2c026c5510b3e244c02640e18ebe050c38740ab83aa1d42054c0ab015220d410d80e10a3e35341d58d4281c300340078650815302a407080a901d60a5c086855f11ea1a3a075c143027e1bda070c5ad05220bd425982350abe373444540d786a60e8c02e40d58b5604a2068c16903222e0a060c8f50e8e050c37b40ad9102326443c40ab815602a438686b90d7613940a087a4815702a405586b50d6e13940ee40ab815202ac35286a709ca1dfa055c2670b4602b415f80d101c61bc407c838f01561e5c3c982771a66092c3c840ab8b46049c0e782790282030437d86010c061754382813312f602aa068c39d0b460f5c2a9856b0cda19d42fd863307d6030437b833d06860d043cf879b12de1e72060c12702821bfc37d82790cc502de06c80eb0c42038a056c5af01a902a60b588f501521d6c3a385a30b5e0a443a889f50e96023c2f9874e815305b447a85a30b5e050c38086f7052227d40cd86fb0be61bfa047c5770a7d00ce2a885550ff100be0178032811b19cc02b407f841a08f2035c6fd113e1c22031c9bb089a279a02bc3d90ad501361ec84e1072e08ea017c02f03460684556403397de29c40d78b2a805f2dbc0d48a52805300bc001c033009a00a46d284531b46000c6ca84c500ae0a3403982cb079a32ea02bc0b70b9a023c195404d8052000c0198059009a12e4262841d10da0fdc2008453093e144c05b80b502120a3450d404d809a00a400189c9006619640a884c5095a126c43680a100d6038441682d500ae03842e485a700fe14f41a0885280af19e468085c900c60d0438e404d806600a4001841d08a6100421a816100122cdc02c804d093e131428980b4809b0c24287837e805300a401989ef0006176404685f7015a223405489dd00ae367c6ca804c815b369422880571b3e0af42a5408d806600a402b80031b2a17644f78d9f092a065c24d84c501ae0284174882d019201fc0de81c2809b06dc2e2818b07dd00a600181b501a200a426084c5009a02b406085d7167209642c887b70a7a0fba026c003036a00a401984c101a20134046898506121722026c0a9009a131412c8b39015900a606881b50066000c26284c1005205940c080ad167221bc14882590ec10606019800301a206d4014800302ca1304437898505220c242e486ee805313042628531040602b406085d71672096401484f303020b040bc83f703a509662e880cb0186) (ReplayFast.packedGroup 6 0x156010869d04d2053c131834e80431a741348153029e05545d88b2103ca2ef200ec0031bb5005e0db81971b820582007c23507c601ac02a800f07be0c8c02e882b0d2a1a140a1868d074a0e32007c6bb08120ff44148017093e1ab41eb809d073a003c091833507d61a143178143060a08dc346401780aa08d415182a707ba0492007c06b0d6e027c0b1846717420da40078021003a10141fe80171b661a6c19d817902c2081409b804d02fa097425a821904a20c0204fc6bb0b4615840358235001e102401082a5003a0ff400b859f0dd225ec3448ba10dbe127c04c848d1b661b5c53781910d35027603586b680ab049c06e840d00d60ff404e850b046a003c20482a5003a01544bd86c50b5e027c24f816101ca05940d74055881a01ac1fe809d0a1608d400782a70812007402a82c50692066404f849f02461b7c40384bd09c205840d74199846a0a9c02a82c50af60d24151800f1a8212e418b4055813a1aa402a80e30d7a1a140cc86a282cb01343664127813a1aea091c2a3089212f40fd40dd881a01ac1fe809d0a1608d4151800f054e007409386e70dca11dc2d081230c12027c370868b0dba026415580dd0a69049e04e806b046a0a8c00782a708120a9400e83fd0b46167c37186e90c1225ec34486db013e1b7c24f8099110d02761b4812701c61af4007801d013a0174351868502ca0a8c1538335068207bc35641998686059621b862d195e328c353412786d201ac35e85a10d6d048e11a82a3054a324c4bd86ea80d708d415382a500d60cb445c84bf066501ae204801d0332003c04e806b07fa049c0b181610246013410c83290d0e086c3264163898a12e42244127803a003c04e83fd024e058425c8137852e048a093c00f003a02741fe844902c20a5c072c4c50245037626486c480d701ac19d83ab046a0f8c332800f1a62328409381c280d71aec0358685046a0eac15182f30d520d0c2db83e30cca0374026802881bb08d4007840d00420ff40ed869f02c6037435e828b186609f4072862e81bb03741e04125868e0c52091c409003a0664102410987ae2422080c3ad064d03e66dc80f916e6069c59740f9833e06b45f940e191be36aa06bc0d7146606c455c40d7835a06ac51b405d80aa035c2878ce700ba048c06cc1dd0b42047a06bc05519ce017406084cf015b03842d0820f0e15017602e850f00a901763bf80550182048c0ee8d0300ba02b42c18a6504d2170a056c0550b6a0154060836f01c60f4c26d8ce7023e048c0ee8517073a040c19d805d053e09d46658765016a19f419a812508c6074c06b83a90c3e289c6d380d9015a0d8c32b82a90af213041638d0681af088c38182c3067e1c1c054870480bb030402a804d0b06048c053829d00b3340c50b81dc80ab016402a816a80b3015402c815a80ab01542cf80d700ba0134080800280bb01542b0805c81af01542cd8561051e13e46eb804d000609b410686a705f1017608682710005015602e80550b5e27d2035c26d0d4d01562b0805d00b2042414680d7021a01ac05580e11436015413681950b6e03e40a185bb0e9609fc5e740f981c603e4376410184da1fea035c561021a017402c8109051a035c07181ed04e2040440f86750c9a02ac3118cb9026e164c3e1806b06c20f3419a834106860cf415487550ea61d5c18982c5096e00a2080c1bd0b6e00a202cc28d00b20ca202ec0c1038e013408083250a560a3c2d7824d04d6165c1e384b3097212fc6c9802900ba243c12b826d07521ffc1dd87f08203035c071811f0202077427082250efe19ec13681650cf9071e06081f70202093a0dec4e109ce1f6a06bc0d7038e0424146804d197204dc02a813b033606f41e684c3099608146a082b7014106f613381bd126d071e0608ce501af158413881f701ae071c120427184de09b43e9424f83ba2994681811f04de093a135c57709063022133c5dd06d9094e21d8424849f138c1288d14835f2dd464381af1561035e06b81010181073e05a8283039d08961bb82250f31086e12782430e9d085e10b820b0fc107e6121824b0fb507b63fd875f04361f7a0f1c253049e21120c0c1ed030207e40f18ae082ef1d9c0bb4259971630f40c38a0084470504111424183ba026c08f80b514ca145c271881f0cda32bc6ac89d50f3101ae03586ec847714841d38468844b0a04144418996da31040c48a2a81730eac05c85450a8e2dec3b8422386861e6a10fc73b02861e0210dc553043508563fb87e10ff21fec1058214843709ac1a8421784161efc13f87ec841f050c3ad420d8fee168c3fc420b841609dc14287fa84171f0413d87ce84070fec0ed405d82060f94295805d064907de2d784f883ab05a453140f3802603ca0e9c155029e02b205cc5890172046205bc729016d039633982b0816f0ea405b834b07ba0acc1b580e5062a134c29d41c380420a8c25880f4827f270c544818f1555049e57e84f509fa14742ec81b680b332ec1e680ff051a286c09d8055097a132c2248059024e04fa06bc109051a0f9c29180d7048106f62ee8470817b021405e41b980860ab2072c2a701c902de23380b6815302a465541b7809a24d20dac04d0449065e02685c0830307dc2e5417d809a163a0b6c04d19f504d628e82cc826701342884125809a125a08ec04d044504360268272804b))) (q (q (ReplayFast.packedGroup 6 0x40c1328d3d047a077402c8d9504a22d2c0258b428027003c060801f1bba003c14e80a70026036402c4013802615d42b9800f003e006c6ee8297009a003414e83ab002a00641ac80fd197a048406980f3047605540ca80fb04ba038423e811f0b0a00ba00ac3ab002615d42b78573014e003c68181590042007c00d8297053a01140038009025a005401d877100d20484583838b1ac20f44049825d04321b0c09b824310bd0056053805511a2024c00a4045875613ec02680f5119a35346a140138042007c6ee800f009a003414e80a7040e01142a280d50ee2004c01d818101e9004e009800b00ed011614e80a701b209f2010c00f009a017405981d700f6004c005814d0181007e00d8ddd009a057c653895d00dd006e007801b008200e400ec1190181006e12b83f1009a0a5c007801b0182040c1d9401b809a00341f882570046022400780bd014204cc0ae8ddd053a029c0eb8d030182056400d80151b060e940c08d2700b2044c4c38120802b081c00a856f07a1003e026800d001e0a5c00e8d4102d900760078daf009a028414b81b702ba029c0d78423003e0ca424e81330012011401c808b192602ac0b3813902760f341c083130c0a13240718509026e1b1c1cf819104861dda007c2970336352c0268297035e01bc053800f0ae600740468b1d165a07a458f401d809a0a5c0d7829d1a9601bc053800f0ae609f400e8049018a2cf45228537004206442b9829d093613041738545110103160d080e4809329d40d08b30803b013414b81af1a9601bc053800f0ae601241f682630936007453c80e48093013414b81af1a9601bc053800f0ae607940f48b6314aa098c010c49b14f1003e6a5804d052e06bc03780a70d8608640f281e90042013414b81af1a9601bc361825d043208a4053805500920034062826301da03c40cc800f037a24dc128889c81db0a5c026800d06ce003c05540c5809a0a5c082854d035e1b0c10c81e5025e00345218b25165204ac1ad836706ca003c30880ed021600ec4eb80c5022e0512095c297020a01340d7800d01e203d4007803b037a24dc24e813680ab081c2b986c30432007c0f3805480df0a74053804d0bba08c42138d8519aa22fc654858306e61514214806b01c606a428680db0ebe1d243ad85a1027d0126341807b014e32a414b8105027204ec095838101fe0124078857309f60654361825d043208a4348806e837b06dc65487af0f76017403d87ad039209ec14b88d9166a29dc0d08bb2836f0fc40208d251a8203b404286ce835f041419481d680df078c3c3400f801e01ba0b7c00f02dd068e00784988333003c16d418d801e341a0c4c00f05dd06060078dde82ef003c3294171801e344a0b6c00f08fd05ae007855e82cb003c3284163801e34220aac00f1449054e00786448047003c01140fb853a0dc44d681a301f505462e98a0a826f275c58b8183163d049e26b87c4824b2e5c5d481b1034e297c6aa8b7c813f027c240412380060fa404fc09f035a06c4526411b8312046c0c5818d1409046e4f08b4e822703fc06c404981da03c4024847a81ef06b40d88a4681cb039454381f314e903960f281ff14f5035650e8c4701e1028e1bd83890a8d02360468bcb03ca2ee2046c1ff03e62eba00ec4c509862d141f48b4e80230a5c007801110ca05b427d800d003a03540468ca101fe12442ad8091040a19bc05140d5802205b443284f1003a0a340ec84fb01ca19340788180803b0044432816d001a149c14a858d01ca1bcc13485e48023003c2db805d00220a5428f80d5003a2c1c26086530ab2081200ec11300ba004414a86f30a3e16dc11780f6802332fc00e80110ff1007605885b700ba06440898177094603fc048801d04da046c1ed8a5903562c5a089c0e5021f09b40b54011802236bc08784a301fe046a087c5b700ba09d41eb87fb0b3e154407c84890982151426e85690cda32bc338821e802302ac07f8091040a004406f40f7801e1a9427440e585360a5c01440df85360a5c06f80e5033e16ca072cb5f034a295a05fc0bf16be295c0d88b72817f17840d680be81bf0a6c14b8a73165e06ac6ed40dd8282082205fc1ab155d027e5b381ab154902760898117136901ae035809d17fe07d4622409d80d608040f38c1c80d72c5457f81e91611015602a8ade80430084596405595d206a451c402196e206a452a401f803e07c40fe8b3b03462eba00fc42103462bbc0f28aec8037191c498891703ce24b200ac933125e079c48c400d80420a740108055014e054c0a7815500ba003413e8573052e05c400a8b3f1776068c60f401582a6053c0a881d111361b4a006c05d0d42008402a80a7052e01ac35f80a7052e37740a9801f001a006c0aa8015039235a404e827b0725027614b8153029e055459a8bb307d2068c0d08c0f182202fc53b406b829e05440aa815904862d0c2978b1880ab0434010c69d00d6054c0aa809f01ba053c001809d004201540878b330346130c47f409d801e0554207840b029e007c006801b02a20ffc04e834f01be1b4c11480f6813f01ac34e829b013e037613786b880d71a7403586a504d20a6c04fc14f02aa000c5af8c0d03ca1572035c06b0d4902760a9815502a230145d88b8703661b02035c69d02a6053c0aa82690042015459981a311fe000c087857103d5) (ReplayFast.packedGroup 6 0x28c1c28549009a017c045808d036206a44c4899712f2263400083030a7219744298185128502360308083043a0844051808d009a264404f80910cba0002051c42f032d027e0308083130608444bb894704560e141c3823f043a0de42a48095134e02c4422408b80c2020c10e83c7076e01342bf808d0422017c1c2838711f2239c47088e311d623cc04885670002197411f88db0456229468d82fb114e23b429c84c911dd020e04183790706022a048c1a7034a23ca041c17f0106023602f80a081070de41c1808301170b9426482e081071764030804d00f50206473856711f101ee0408031014a01ec0d888f881030d4c071407b806202940d888d706be23aa039c8d711f207d4470406187060de445f8cd505c9017e1a5838306f20b846d482de80ab17c4050803500be006c26285b500a9017e02f8035002a02b4020802880bf00d4050805f098a0156416829f07d2037a020c10f015500d6007810c802b00546d7805d002a095c01a89150106022c69285af07e2004c14d81b50c9a075c10b8054806b0a7414d80130b5e130c02080b50d06085a00ecb61153206ac626401580260a6c14e84c3097a131c265805f002a066c68140158952022404f818b002a22bc039801d01ae00d40618b61012204c40e2819b0e2500765ad8ab516a2032400e403581ae06c40618a531496007619080ba802b0224254818b031e26dc2e481b113bd004e14d829d0b5e130c25e84c7099616d42db85dd002a23a403d8013003a001c01a805d02e900760b083f7171e177401a841d014e02d2009c06100f61774171814f13ca010c1fb82571a8205e40b6801d016a0774065801308b21c0a03dc14f00f6010c6a0816d1a0501ee5c78dd90f5100d618b806105c6007401a80cb00f6028c16a82d1153901ee03081b105fe031c2e9873c806b02cc3408c3b031e31fa00ac8e90bba01ec6d388bf07ee104c21c8da5002a00d45e28bc717862f045de8b7717922f2c17d82cf0d5e159c39a888310f60cf41a28888806b17740a58081185230ac6118b89184e3094617847508820a8417d82cf011a00d458182110472371c5fb408d8c1617a41fa86490c86123c26f845a8103069c6218b8d186a31140dd825f0e5621cc43a81430282138405e8779104e0bc4110403d985606a453f40159b4e0fdc6d2843907f222fc01e801501022de45ed8185019d02060408b91173602e45ce4081830a1edc3d481b3011900562ee801318ba31540928c6918ca2f5411681b305f61ea4040873310d2050c00a877c8103177462a81e104aa02f438b8c0706aa16f4587403d9b4e0fdc6d2843907f222fc01e80810026049412f822d03661ea44398255017b219c00a87788103069c04081a717462eb45d580b98a7206ec3e54081830a1edc3d48539036631da01ecda707ee369421c803d17d22dfc47b81850f6d00f66d383f71b4a10e41fc803d117e053c0408013024a2fac5f6822d0382159c435873502a6005406e408181022e045f18bf5030a07043d440818a72159c40c407b8bba055c17180b9010201ec05e80c113e627b40d882cf137232c44fb85390ace22d2060c5dd034e069450c8a2d143e27040dd82cf196221e429c8a2e817b02e42ee82e3141e281c4f48a1102a206a40dd8879137a14e46588a1280f701ec4ff40b9945228340d389f0811b313c0468c22816b017405a81cf023e0a143cb40b792f2033c4cb40ad8bb202b408c40b395522a140c28a608163260c0c2894680470e1c1c183590045010602085be815b10d43e240a78d0604ec083817a811302242d24091955a31b40d58b6e80af024402b40a38e7e123439e409381420812048c0bf095214f4044c0f7150a06ac5a44057817e12a4580853d0b3101261d5852c8017329c0af800b0405010602081a7033e2d82020cb23035a2f82006c00d14c900be01c80410231003602e87d107ce1bf4006864d0fa600bc2cd85b70b5e16d43ed87df0fba00cc1ce8d3904f6328c1388089009219f41a187d70ce61f5402b80b701c500be32687d301fe05f400687bd0122064401782710fba352c3ef80930b421f6c0cc80b90021024e0be87d30f7a064401782710fba01743e885f300362f343d5801103f1021620084070109023629c8c4a803b018400e40898b3e0422042c18d02c615f202fc4c30409008e02f802280ff322c242407b9406069c4f3406d89b201b458f81ad178d01b60cf81a7169101661e383c500b201b44c6407792ee079c493406f917622f41e840599352269c1e84055828e096a025cbc5187e06a4541404987aa09ec65187650cfa0d04339856d0e71011620a8441030e117a01dc003133100de1a984fb074613fc0518cf3026a01fc0c4402f80062f72010c3c907860f3c04289d319ea046200fca1513f206944e1401d84b2060c0c78ba6803700746a5802f00ba0c240078021016223a42da83370af213d42c48439003e369c014801b01561d3c3a480ad01a10076017800f003a369c21c8036803b00bc007801d0b1200de2da8578805f01741848435167200dc0b08da7008e046406080ab004202c40c881110e9e1d240b48a5909360ec2010c00f0b6a0a7a00fc5890872141a00dc375034e044200ac239063a0844513401398ea2f7c0d38c4a801f003c14e80a7052e007c0108013047224dc68180c102b2)) (q (ReplayFast.packedGroup 6 0x1b3a000c00100fd0016002800f0b5e1c0435280ab028205c43cc400580161a9401a8003000a1fe42cf82710ff605940b582910de5001601a87af0b6e01743f080051aae0032002c01b0486009400280548017005c3a885b700ba1f84352800b08de11ac3f7801d0f5e019c0268249140a369c03a8026801700d42db87af002e1d4400f811b0d4a009c03a85b70f5e005c3a8801f02361a9401380390cf208ec3f08941049232740058472804f16dc05f8055092605bc03c401f8f5e29b42a281b90462177421c81611b4e0024236813f0fde019c057801f03620674518401d8f5e1f4c0af841e802f1a9400b801d02ee21ba00bc5b7012e29e4013805d0fc21ebc01580170a8a00b402680bf00a616240df402d8f5e1f4c5648968802f14742db846b0a82005c1ae87d302be09f2015ca79004e00b404b87010b6e353458387ef08ae0e6c1a1806507d618c430b82d905ae0aa426a87f2804f16dc02486a5034614742608b06803b003c2db83ab00ba007400785b7075601743f087af0372082c0088070803b1f8447e88fb0f821ebc02d81d4801f1fec02e87e10fee00ac1ce801d00aa1fc4380877f01420d046bd862f0c6219cc31c80ab004e038c17887d312ae0d5c3fc84dd0b6a003c2bc40278b3a20bc3fc817d001a16d405f85250af1007601587f70ff601743f0851b0e021dfc05580310ff200cc013801d05e213743e98271048e192a018c7f7015601743bf870100561fec3f0851b0d4a126c2da800f027a195405482990a9e1fcc105833d020100b62db86a507ae0f4c3fc803701c5009e3fb80e30ff21fec02e87e10f5e092c10584ae803b01743f087f7073a1a941ee81430ea20e943308cdd0fa6094c15a820b048e0854699849b0b6a021400e4025802a003c044806d0142120c655401d817e355407c400b979a067c5a74007803a001c0d881ad1495001e2458b50800b001424d83e1001615e2002c49b07c2001c2658004801732c4222806c800f00fc0444005898a132400280890afa15e421c81610012326a002c2190096001c002806301d6002c53381a714fd002e0d481b11779001600380270432001400581a903622ddc5de804d02be0fdc20e807d157d002e52d8a67034e29fc026815f0bc6329a002c007004e00b41508415043205242208051055e002c30e8227004a299c0d38475032629fc0be89eb000a29d2012c007004e061c16980250089009e10c8027035206c45e0808d1779009e10c8a8114ce02340d3803c801717b431582d30089001e10c8bc7150a069461580eb00c6001c1188c44800b072c0e68004800f0694615808d187605f402684dd10c6057c6538b0900d60fdc00384170016182c11381730c3a05e45c6402585a618fc321860d0b8e23c404c80268047005414f401389360152000c35301c6008c000804d1b0900060118b39004a008c2ec88e506a6017c1f98013007617c40008031034a08cc47188e1013a09843a8403180620694475806111ad009601180470bb20d4c1ac806901dd008e1a98359004a013c012835300be0fcc0378073042601ec037835300be0fcc0128073042600c402c814f0086069c011800080e70334012406f804a0134066406186be23e202cc02506a6017c1f9835900b202941098c9e80b30d4c1ac804f808e084407a4025809e260c4bb802502fa01dc0f48589135d0096027897713060d4c02f83f313460f141db802506360e141c380910002197411f894704561f943f1404f804a013c32e8001012205f44318231035201ca027c35306b20e1c1bc806f008e018402c804d009d0166030806f070a0e1c11f83c5076e0d4c02f83f3004a0c6c1e483c7010e02540538589045615fc04081b11312265c467830303d22284452889505a6028c02c408186a6017c1f988eb0102229415588a280c301bc1c28387047e0f141db835300be0fcc012831b078e0de407585890afe36a4053812700c2022c0d88567010501be012806f01d605fc04f406f878a0edc1a9805f07e6009418d88e5070a0e1c11f835300be0fcc037804d02fa3354056897d11c6232c48f897f06060b4c06d878e815b02b412280b301622382059c1e70456246a058c35300be0fcc4b988c912ea0c0c169878e815b0d4c02f83f3015a02c406d81e70a6625ca058c35300be0fcc491892511820c0c16988a0815b0d4c02f83f311d6235c06d853280df23941c28387047e0f241e383c5076e021c04a80a704561d3c2f581b111ae045403740a791c606c44bc409592e206c44704087928606c446d4025810e000405380250b1202540d3805f004a25e46d6898d015a0e141bc85890a9202da056c18f030a233c2f38942812b0e141bc8dad0a920f1c1db857f010e00044bb8095132226bc13088ab0ac6004c4d840a7810e00046d6804306a6017c1f980ad11ca02c44d18983124e25dc05289a711aa186c1698115014e09843c440b181d2069c05340ad9962047445f40878086053c011c65d010e355446c83f91b4e008a053c35300be0fcc6588030813f0d4c02f83f300f5017e2ee805e812302444c881a911cd0236026843a811723e40d889ae810723e447088ef11b608ac29c88a680c30e141bc85491312265c4bc898d11ce250c1818539030a214a02fc0610106084410e838306f2028c17285d906f20184041821d0422) (ReplayFast.packedGroup 4 0x15000e003c00580010f9a064400240018002000c006801100120282005c00300160034003800f0036017418483db1705004601a801708f10036474800b806a000400180208003005401a802b00aa000c00980150be2001c00787dd000a039c02e870d0002002c262800c80170cf400582ed102100365f381a5154d00061868307062200d41f8870d0016007c41281df0001002e19e83431022200c25c82c4800f00d40144003800a00d400580110036000c134859b001a004c2bc813d0012017410b8006801300d41f08433004d001e01a8013012602840ca88d9000e002400c8295036a1b3c012400b806a004400d800304d2166c6a5800b03ba004400d80350b36004c4b280a100ae1324091400b8252002c02a84f50019004601a8003001e0044016801c802300d4001805d0b36026c011829500820eac07f812100a60042016c29102b5009e00d800b806a0f84013802d12ca20cc02e803507e2008c0da82950016254a016c03509360812013c49b004d00ae00282690051009e01a801501f2000c00682690009009621580ee804302fc6d780f8803f00d45b48c63033e2f9a00ec0350006166c007850500ba1fac002808f0f9a06446a383db1081005e00b8bf3036229ca00bc1a5034e2aba007c26d0009002e01780211a82)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18537 : (runProg 6 (evenMask 217) (s18537,get4 s18537 0) p18537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h72 h78 h84 h87 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u96 := (R u88 (R (R (R (R Z1248 u72 72) u84 84) u86 86) u87 87) 88)
  have u120 := (R u88 (R (R (R (R Z1250 u72 72) u84 84) u86 86) u87 87) 88)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s18537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5159 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1323,(R Z6842 u92 92),Z1323,Z1323⟩,⟨(R u113 Z2511 113),(R Z7695 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R u1 Z206 1),(R Z5563 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1588,(R Z6994 u92 92),Z1588,Z1588⟩,⟨(R u113 Z2720 113),Z7829,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3884⟩,⟨⟨(R u107 Z547 107),Z6116,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1961,Z7246,Z1961,Z1961⟩,Z2987,(R (R (R (R Z4757 u14 14) u72 72) u78 78) u93 93)⟩,⟨⟨Z993,(R Z6552 u92 92),Z993,Z993⟩,⟨(R u107 Z2230 107),Z7499,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3210,(R Z4991 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5197 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1355 u92 92),Z6869,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2529 49),Z7732,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3710⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z5672,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7020,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2787,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6198,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z2006,Z7414,Z2006,Z2006⟩,(R u107 Z3033 107),(R (R Z4792 u72 72) u84 84)⟩,⟨⟨(R u22 Z1101 22),Z6628,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u107 Z2270 107),Z7540,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u48 Z3270 48),(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5351 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1411 u92 92),Z6915,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2579 49),(R Z7762 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3797⟩,⟨⟨Z360,Z5962,Z360,Z360⟩,⟨Z1782,Z7098,Z1782,Z1782⟩,(R u120 (R u88 Z2879 88) 120),(R (R Z4378 u87 87) u93 93)⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z6352,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u48 Z2064 48),(R Z7444 u92 92),(R u48 Z2064 48),(R u48 Z2064 48)⟩,Z3080,(R Z4901 u72 72)⟩,⟨⟨Z1166,Z6727,Z1166,Z1166⟩,⟨(R u109 Z2320 109),(R Z7590 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325,(R (R (R (R Z5104 u14 14) u78 78) u87 87) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5518 u87 87),Z141,Z141⟩,⟨Z1471,Z6955,Z1471,Z1471⟩,⟨(R Z2653 u56 56),Z7784,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3859⟩,⟨⟨(R Z485 u14 14),Z6058,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1885,Z7191,Z1885,Z1885⟩,Z2958,Z4644⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6432,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2176,Z7464,Z2176,Z2176⟩,Z3158,(R Z4921 u84 84)⟩,⟨⟨Z1307,Z6792,Z1307,Z1307⟩,⟨(R u109 Z2363 109),Z7608,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3495,(R (R (R Z5127 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5169 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1330,Z6849,Z1330,Z1330⟩,⟨(R u113 Z2516 113),Z7701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩,⟨⟨(R u65 Z227 65),(R Z5570 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1592,(R Z7000 u92 92),Z1592,Z1592⟩,Z2734,(R Z4040 u72 72)⟩,⟨⟨(R u107 Z557 107),Z6136,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1981,(R Z7253 u92 92),Z1981,Z1981⟩,Z2991,(R (R (R Z4762 u14 14) u72 72) u78 78)⟩,⟨⟨Z1003,Z6574,Z1003,Z1003⟩,⟨(R u107 Z2236 107),(R Z7522 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3234 u47 47),(R Z5003 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5232 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1361,Z6874,Z1361,Z1361⟩,⟨(R u113 Z2549 113),(R Z7736 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩,⟨⟨Z308,Z5706,Z308,Z308⟩,⟨Z1731,Z7027,Z1731,Z1731⟩,(R Z2810 u56 56),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u109 Z657 109),Z6298,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2032,Z7419,Z2032,Z2032⟩,(R u107 Z3042 107),(R (R Z4814 u72 72) u87 87)⟩,⟨⟨(R u22 Z1105 22),Z6676,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u107 Z2277 107),Z7557,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u96 Z3294 96),(R (R (R (R Z5074 u14 14) u78 78) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5367 u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1421,Z6937,Z1421,Z1421⟩,⟨(R u113 Z2603 113),(R Z7768 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3816⟩,⟨⟨(R u16 Z368 16),Z5986,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u107 Z1819 107),(R Z7118 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 (R u88 Z2885 88) 120),(R Z4418 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u120 Z2081 120),(R Z7449 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3102 u92 92),(R (R (R Z4905 u14 14) u78 78) u84 84)⟩,⟨⟨Z1255,Z6740,Z1255,Z1255⟩,⟨(R u109 Z2324 109),(R Z7594 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359,(R (R (R Z5109 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z162,(R Z5529 u87 87),Z162,Z162⟩,⟨(R u22 Z1524 22),Z6962,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨Z2662,Z7789,Z2662,Z2662⟩,Z3866⟩,⟨⟨Z500,Z6068,Z500,Z500⟩,⟨Z1889,Z7198,Z1889,Z1889⟩,Z2968,Z4728⟩,⟨⟨Z941,Z6440,Z941,Z941⟩,⟨Z2201,Z7478,Z2201,Z2201⟩,Z3179,(R (R Z4938 u84 84) u87 87)⟩,⟨⟨Z1311,Z6809,Z1311,Z1311⟩,⟨(R u48 (R u16 Z2455 16) 48),Z7623,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,Z3501,(R (R Z5135 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5176 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1341,Z6853,Z1341,Z1341⟩,⟨(R u113 Z2521 113),Z7708,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩,⟨⟨(R u65 Z237 65),(R Z5586 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1608 96),Z7004,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u120 Z2762 120),(R Z4060 u84 84)⟩,⟨⟨(R u16 Z576 16),Z6156,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1989,Z7261,Z1989,Z1989⟩,Z2996,(R (R Z4768 u72 72) u84 84)⟩,⟨⟨(R u22 Z1044 22),Z6586,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u107 Z2240 107),Z7531,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3258,(R (R (R Z5057 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5257,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1385,Z6880,Z1385,Z1385⟩,⟨(R u113 Z2553 113),(R Z7740 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z341,Z5793,Z341,Z341⟩,⟨Z1756,Z7036,Z1756,Z1756⟩,(R u120 Z2819 120),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u16 Z732 16),(R Z6310 u92 92),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z2047,(R Z7434 u92 92),Z2047,Z2047⟩,Z3052,(R (R Z4819 u72 72) u87 87)⟩,⟨⟨(R u22 Z1115 22),Z6698,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 Z2309 45),Z7579,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u120 Z3301 120),(R (R (R Z5080 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5387 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1428,Z6942,Z1428,Z1428⟩,⟨(R u113 Z2616 113),Z7775,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨(R u1 Z423 1),Z5996,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1850,(R Z7134 u92 92),Z1850,Z1850⟩,(R u49 Z2902 49),Z4464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6414,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7453,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3108 45),(R (R (R Z4910 u14 14) u78 78) u93 93)⟩,⟨⟨Z1276,Z6755,Z1276,Z1276⟩,⟨(R u109 Z2328 109),Z7598,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3413,(R (R Z5115 u14 14) u78 78)⟩⟩,⟨⟨⟨Z182,(R (R Z5536 u87 87) u93 93),Z182,Z182⟩,⟨(R u96 Z1558 96),Z6968,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2678 u84 84),Z7795,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3875⟩,⟨⟨(R Z508 u78 78),Z6084,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u109 Z1925 109),Z7218,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2973,(R (R Z4737 u72 72) u87 87)⟩,⟨⟨Z960,Z6498,Z960,Z960⟩,⟨Z2205,Z7484,Z2205,Z2205⟩,Z3195,(R Z4945 u84 84)⟩,⟨⟨Z1315,Z6813,Z1315,Z1315⟩,⟨(R u49 Z2496 49),Z7628,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3553,(R (R (R Z5140 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5190 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1351,Z6859,Z1351,Z1351⟩,⟨(R u49 Z2525 49),Z7725,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩,⟨⟨(R u22 Z263 22),Z5597,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u96 Z1655 96),Z7012,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u120 Z2772 120),(R (R (R Z4134 u14 14) u78 78) u87 87)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6176,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1993,(R Z7401 u92 92),Z1993,Z1993⟩,(R u43 Z3009 43),(R Z4781 u72 72)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6598,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2246 43),Z7535,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3263,(R (R (R Z5062 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5331 u84 84) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1407 u92 92),Z6902,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2557 113),(R Z7747 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3767⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5852,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1778,Z7078,Z1778,Z1778⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z774 u80 80),Z6336,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u48 Z2051 48),Z7439,(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z3067,(R Z4836 u72 72)⟩,⟨⟨Z1162,Z6718,Z1162,Z1162⟩,⟨(R u109 Z2315 109),Z7586,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317,(R (R (R Z5086 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5415 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1436 u32 32),Z6946,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨Z2648,Z7779,Z2648,Z2648⟩,Z3843⟩,⟨⟨Z459,Z6044,Z459,Z459⟩,⟨Z1863,Z7141,Z1863,Z1863⟩,(R u113 Z2937 113),Z4589⟩,⟨⟨(R u22 Z894 22),Z6422,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7457,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3137 109),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨(R Z1302 u93 93),(R Z6783 u92 92),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 Z2335 45),Z7602,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488,(R (R Z5121 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5556 u87 87),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1584,Z6988,Z1584,Z1584⟩,⟨(R u113 Z2708 113),Z7814,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩,⟨⟨Z512,Z6094,Z512,Z512⟩,⟨Z1950,Z7239,Z1950,Z1950⟩,Z2983,(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6534 u92 92),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z2226 107),Z7492,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3206,(R (R Z4968 u87 87) u93 93)⟩,⟨⟨Z1319,Z6817,Z1319,Z1319⟩,⟨(R u113 Z2507 113),(R Z7689 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3585,(R (R (R Z5146 u14 14) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5163 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1324,(R Z6844 u92 92),Z1324,Z1324⟩,⟨(R u113 Z2512 113),(R Z7696 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩,⟨⟨(R u65 Z221 65),(R Z5564 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1589,(R Z6996 u92 92),Z1589,Z1589⟩,⟨(R u113 Z2725 113),Z7839,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3885⟩,⟨⟨(R u107 Z548 107),Z6118,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1962,(R Z7248 u92 92),Z1962,Z1962⟩,Z2988,(R (R (R Z4759 u14 14) u72 72) u78 78)⟩,⟨⟨Z997,(R Z6554 u92 92),Z997,Z997⟩,⟨(R u107 Z2232 107),Z7500,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3211,Z4993⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5207 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1356 u92 92),Z6870,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2530 49),(R Z7733 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3713⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5678,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7021,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2807,(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6206,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z2017 u47 47),Z7415,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u107 Z3035 107),(R (R Z4796 u72 72) u84 84)⟩,⟨⟨(R u22 Z1102 22),Z6638,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u107 Z2271 107),Z7542,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u48 Z3276 48),(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5352 u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1415,Z6933,Z1415,Z1415⟩,⟨(R u49 Z2588 49),(R Z7763 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3799⟩,⟨⟨(R u16 Z362 16),Z5972,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u43 Z1789 43),Z7101,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 (R u88 Z2881 88) 120),(R Z4412 u87 87)⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z6366,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u48 Z2067 48),(R Z7445 u92 92),(R u48 Z2067 48),(R u48 Z2067 48)⟩,Z3099,(R Z4902 u72 72)⟩,⟨⟨Z1167,Z6730,Z1167,Z1167⟩,⟨(R u109 Z2321 109),(R Z7591 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351,(R (R (R Z5106 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z159,(R Z5519 u87 87),Z159,Z159⟩,⟨Z1477,Z6958,Z1477,Z1477⟩,⟨(R Z2654 u56 56),Z7786,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3860⟩,⟨⟨Z488,(R Z6062 u92 92),Z488,Z488⟩,⟨Z1886,(R Z7192 u92 92),Z1886,Z1886⟩,Z2959,Z4684⟩,⟨⟨(R Z933 u84 84),Z6434,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2177,Z7466,Z2177,Z2177⟩,Z3171,(R Z4923 u87 87)⟩,⟨⟨Z1308,Z6797,Z1308,Z1308⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7610,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3496,(R (R Z5129 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5170 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1338,Z6850,Z1338,Z1338⟩,⟨(R u113 Z2517 113),Z7703,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩,⟨⟨(R u65 Z231 65),(R Z5571 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1594 u32 32),Z7001,(R Z1594 u32 32),(R Z1594 u32 32)⟩,(R u22 Z2743 22),(R Z4044 u72 72)⟩,⟨⟨(R u107 Z558 107),Z6140,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1982,(R Z7255 u92 92),Z1982,Z1982⟩,Z2993,(R (R (R Z4765 u14 14) u72 72) u78 78)⟩,⟨⟨Z1004,Z6580,Z1004,Z1004⟩,⟨(R u107 Z2237 107),(R Z7525 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3236 u47 47),(R Z5004 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5233 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,Z6877,Z1362,Z1362⟩,⟨(R u113 Z2550 113),(R Z7737 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨Z309,(R Z5750 u93 93),Z309,Z309⟩,⟨Z1742,Z7030,Z1742,Z1742⟩,(R u120 Z2815 120),(R (R Z4157 u14 14) u78 78)⟩,⟨⟨(R u109 Z659 109),Z6300,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2043,Z7420,Z2043,Z2043⟩,(R u107 Z3044 107),(R (R (R Z4815 u72 72) u87 87) u93 93)⟩,⟨⟨(R u22 Z1112 22),Z6682,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u107 Z2278 107),Z7561,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u120 Z3295 120),(R (R (R Z5075 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5372 u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1422,Z6938,Z1422,Z1422⟩,⟨(R u113 Z2604 113),Z7771,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨(R u16 Z371 16),(R Z5990 u92 92),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u107 Z1827 107),Z7125,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 (R u88 Z2886 88) 120),(R Z4420 u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6406,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u120 Z2087 120),(R Z7450 u92 92),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z3103 u92 92),(R (R (R Z4907 u14 14) u78 78) u87 87)⟩,⟨⟨Z1257,Z6742,Z1257,Z1257⟩,⟨(R u109 Z2325 109),(R Z7595 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373,(R (R (R Z5112 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z164,(R Z5530 u87 87),Z164,Z164⟩,⟨Z1526,Z6963,Z1526,Z1526⟩,⟨(R u120 Z2665 120),Z7790,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3868⟩,⟨⟨Z501,Z6074,Z501,Z501⟩,⟨(R u45 Z1892 45),Z7200,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2970,Z4732⟩,⟨⟨Z957,Z6442,Z957,Z957⟩,⟨Z2202,Z7479,Z2202,Z2202⟩,Z3181,(R Z4939 u84 84)⟩,⟨⟨Z1312,Z6810,Z1312,Z1312⟩,⟨(R u48 (R Z2456 u47 47) 48),Z7624,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,Z3503,(R (R Z5136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5180 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1342,Z6854,Z1342,Z1342⟩,⟨Z2522,Z7711,Z2522,Z2522⟩,Z3639⟩,⟨⟨(R u65 Z239 65),(R Z5587 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1617,Z7005,Z1617,Z1617⟩,(R u120 Z2763 120),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R u16 Z577 16),Z6160,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1990,Z7264,Z1990,Z1990⟩,Z2998,(R (R Z4770 u72 72) u87 87)⟩,⟨⟨(R u22 Z1045 22),Z6588,(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨(R u107 Z2241 107),Z7532,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3260,(R (R (R Z5059 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5267 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1397,Z6886,Z1397,Z1397⟩,⟨(R u113 Z2554 113),(R Z7742 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5794,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1768,Z7069,Z1768,Z1768⟩,(R u120 Z2821 120),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R Z750 u47 47),(R Z6312 u92 92),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z2048,Z7435,Z2048,Z2048⟩,Z3056,(R (R Z4823 u72 72) u87 87)⟩,⟨⟨Z1159,Z6700,Z1159,Z1159⟩,⟨(R (R u45 Z2312 45) u47 47),Z7580,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u96 Z3303 96),(R (R (R Z5081 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5394 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1429,Z6943,Z1429,Z1429⟩,⟨(R u113 Z2617 113),Z7776,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3825⟩,⟨⟨(R u65 Z437 65),Z6012,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1853,Z7138,Z1853,Z1853⟩,(R u113 Z2924 113),(R Z4470 u93 93)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6416,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7454,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3115 45),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨Z1278,Z6758,Z1278,Z1278⟩,⟨(R u48 (R u45 Z2330 45) 48),Z7599,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3417,(R (R (R Z5116 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5539 u87 87) u93 93),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z6970,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2682 49),Z7796,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3876⟩,⟨⟨Z509,Z6086,Z509,Z509⟩,⟨(R u109 Z1930 109),Z7219,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2975,(R (R Z4740 u72 72) u93 93)⟩,⟨⟨Z982,Z6506,Z982,Z982⟩,⟨Z2206,Z7485,Z2206,Z2206⟩,Z3202,(R Z4946 u84 84)⟩,⟨⟨Z1316,Z6814,Z1316,Z1316⟩,⟨(R u49 Z2499 49),Z7629,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3569,(R (R (R Z5141 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5191 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,Z6860,Z1352,Z1352⟩,⟨(R u49 Z2526 49),Z7726,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3680⟩,⟨⟨(R Z269 u14 14),(R Z5605 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u96 (R u88 Z1660 88) 96),Z7015,(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,(R u120 Z2774 120),(R (R (R Z4136 u14 14) u78 78) u87 87)⟩,⟨⟨(R Z613 u80 80),Z6178,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1994,Z7402,Z1994,Z1994⟩,(R u43 Z3018 43),(R (R (R Z4785 u72 72) u84 84) u87 87)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z6600,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7536,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z3264,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5337 u84 84) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1408 u92 92),Z6906,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2558 113),(R Z7750 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩,⟨⟨Z354,Z5954,Z354,Z354⟩,⟨Z1779,Z7086,Z1779,Z1779⟩,(R u120 (R u88 Z2873 88) 120),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R Z775 u80 80),Z6340,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u48 Z2054 48),Z7440,(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z3068,(R (R Z4838 u72 72) u93 93)⟩,⟨⟨Z1163,(R Z6721 u92 92),Z1163,Z1163⟩,⟨(R u109 Z2316 109),Z7587,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318,(R (R (R Z5087 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5416 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1439 u32 32),(R Z6949 u92 92),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R Z2649 u56 56),Z7781,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3847⟩,⟨⟨Z475,Z6046,Z475,Z475⟩,⟨Z1876,Z7142,Z1876,Z1876⟩,Z2942,Z4612⟩,⟨⟨Z907,Z6426,Z907,Z907⟩,⟨Z2155,Z7458,Z2155,Z2155⟩,(R u109 Z3139 109),(R (R Z4918 u14 14) u78 78)⟩,⟨⟨Z1304,Z6784,Z1304,Z1304⟩,⟨(R u45 Z2337 45),Z7603,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489,(R (R Z5124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5557 u87 87),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1585,Z6990,Z1585,Z1585⟩,⟨(R u113 Z2714 113),Z7817,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩,⟨⟨(R u43 Z522 43),Z6098,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1955,Z7240,Z1955,Z1955⟩,Z2984,(R (R (R (R Z4754 u14 14) u72 72) u78 78) u87 87)⟩,⟨⟨(R Z988 u87 87),(R Z6536 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z2227 107),Z7493,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3207,(R Z4971 u87 87)⟩,⟨⟨Z1320,(R Z6829 u92 92),Z1320,Z1320⟩,⟨(R u113 Z2508 113),(R Z7691 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589,(R (R (R Z5147 u14 14) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5164 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1325,(R Z6847 u92 92),Z1325,Z1325⟩,⟨(R u113 Z2513 113),Z7697,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3610⟩,⟨⟨(R u65 Z225 65),(R Z5565 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1590,(R Z6997 u92 92),Z1590,Z1590⟩,⟨(R u113 Z2726 113),Z7845,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R (R Z3980 u14 14) u72 72) u78 78)⟩,⟨⟨(R u107 Z551 107),Z6120,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1967,(R Z7249 u92 92),Z1967,Z1967⟩,Z2989,(R (R (R Z4760 u14 14) u72 72) u78 78)⟩,⟨⟨Z998,(R Z6556 u92 92),Z998,Z998⟩,⟨(R u107 Z2233 107),(R Z7512 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3220,Z4994⟩⟩,⟨⟨⟨Z35,(R Z5223 u87 87),Z35,Z35⟩,⟨(R Z1359 u92 92),Z6872,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2531 49),(R Z7734 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3719⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z5685,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7023,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2808 u56 56),(R (R (R Z4146 u14 14) u78 78) u93 93)⟩,⟨⟨Z618,Z6214,Z618,Z618⟩,⟨(R Z2018 u47 47),Z7416,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u107 Z3037 107),(R (R Z4797 u72 72) u84 84)⟩,⟨⟨(R u22 Z1103 22),Z6660,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u107 Z2272 107),Z7545,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3291,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5360 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1416,Z6935,Z1416,Z1416⟩,⟨(R u49 Z2590 49),(R Z7764 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3800⟩,⟨⟨(R u16 Z364 16),Z5978,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u107 Z1815 107),Z7102,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 (R u88 Z2882 88) 120),(R Z4414 u87 87)⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),Z6368,(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z2076,(R Z7447 u92 92),Z2076,Z2076⟩,(R Z3100 u92 92),(R Z4903 u72 72)⟩,⟨⟨Z1168,Z6735,Z1168,Z1168⟩,⟨(R u109 Z2322 109),(R Z7592 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352,(R (R (R Z5107 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z160,(R Z5520 u87 87),Z160,Z160⟩,⟨Z1490,Z6960,Z1490,Z1490⟩,⟨(R u120 Z2659 120),Z7787,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3861⟩,⟨⟨Z489,(R Z6064 u92 92),Z489,Z489⟩,⟨Z1887,Z7194,Z1887,Z1887⟩,Z2962,Z4688⟩,⟨⟨(R Z934 u86 86),Z6436,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2178,Z7467,Z2178,Z2178⟩,Z3173,(R Z4926 u93 93)⟩,⟨⟨Z1309,Z6800,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7611,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498,(R (R Z5130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5171 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1339,Z6851,Z1339,Z1339⟩,⟨(R u113 Z2518 113),Z7704,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩,⟨⟨(R u65 Z232 65),(R Z5584 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1604 96),Z7002,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u22 Z2754 22),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z559,Z6148,Z559,Z559⟩,⟨Z1985,Z7257,Z1985,Z1985⟩,Z2994,(R (R (R Z4766 u14 14) u72 72) u78 78)⟩,⟨⟨Z1005,Z6582,Z1005,Z1005⟩,⟨(R u107 Z2238 107),(R Z7527 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3241,(R Z5009 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5234 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1365,Z6878,Z1365,Z1365⟩,⟨(R u113 Z2551 113),(R Z7738 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨Z310,(R Z5751 u93 93),Z310,Z310⟩,⟨Z1754,Z7031,Z1754,Z1754⟩,(R u120 Z2816 120),(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6306,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2044,Z7421,Z2044,Z2044⟩,(R u107 Z3045 107),(R (R Z4817 u72 72) u87 87)⟩,⟨⟨(R u22 Z1113 22),Z6692,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u45 Z2299 45),Z7562,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u96 Z3297 96),(R (R (R Z5076 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5382 u84 84),Z88,Z88⟩,⟨Z1423,Z6940,Z1423,Z1423⟩,⟨(R u113 Z2605 113),Z7772,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3821⟩,⟨⟨(R u1 Z414 1),(R Z5992 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1837,(R Z7128 u92 92),Z1837,Z1837⟩,(R u120 Z2887 120),Z4448⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6410 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z7451 u92 92),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R Z3104 u92 92),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z1258,Z6745,Z1258,Z1258⟩,⟨(R u109 Z2326 109),(R Z7596 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375,(R (R (R Z5113 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z165,(R Z5531 u87 87),Z165,Z165⟩,⟨(R u22 Z1528 22),Z6965,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u120 Z2666 120),Z7791,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3873⟩,⟨⟨(R Z506 u78 78),Z6078,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u109 Z1918 109),Z7216,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2971,(R (R (R Z4733 u14 14) u72 72) u78 78)⟩,⟨⟨Z958,Z6446,Z958,Z958⟩,⟨Z2203,Z7482,Z2203,Z2203⟩,Z3182,(R Z4940 u84 84)⟩,⟨⟨Z1313,Z6811,Z1313,Z1313⟩,⟨(R u49 Z2490 49),Z7625,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506,(R (R Z5137 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5181 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1343,Z6855,Z1343,Z1343⟩,⟨(R u49 Z2523 49),Z7722,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨Z244,Z5590,Z244,Z244⟩,⟨(R (R Z1624 u87 87) u93 93),Z7006,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2768,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z579,Z6168,Z579,Z579⟩,⟨Z1991,Z7288,Z1991,Z1991⟩,Z2999,(R Z4772 u72 72)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z6592,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7533,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3261,(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1401,Z6892,Z1401,Z1401⟩,⟨(R u113 Z2555 113),(R Z7744 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5814,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1774,Z7073,Z1774,Z1774⟩,(R Z2839 u87 87),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨(R Z772 u80 80),Z6316,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2049,Z7436,Z2049,Z2049⟩,Z3063,(R (R Z4824 u72 72) u87 87)⟩,⟨⟨Z1160,Z6714,Z1160,Z1160⟩,⟨(R u109 Z2313 109),Z7583,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u120 (R u96 Z3305 96) 120),(R (R (R Z5082 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5402 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1433,Z6944,Z1433,Z1433⟩,⟨Z2626,Z7777,Z2626,Z2626⟩,Z3830⟩,⟨⟨(R u65 Z440 65),Z6014,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1856,Z7139,Z1856,Z1856⟩,(R u113 Z2928 113),Z4504⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7455,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3121 45),(R (R Z4913 u14 14) u78 78)⟩,⟨⟨Z1284,Z6760,Z1284,Z1284⟩,⟨(R u48 (R u45 Z2331 45) 48),Z7600,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,Z3465,(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5540 u87 87) u93 93),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1572,(R Z6982 u92 92),Z1572,Z1572⟩,⟨(R u49 Z2688 49),Z7808,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3878⟩,⟨⟨(R Z510 u78 78),Z6088,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u109 Z1931 109),Z7225,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2976,(R Z4748 u72 72)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6514,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u43 Z2212 43),Z7488,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3203,(R Z4966 u87 87)⟩,⟨⟨Z1317,Z6815,Z1317,Z1317⟩,⟨(R u49 Z2505 49),Z7630,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575,(R (R (R Z5142 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5192 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1353,Z6863,Z1353,Z1353⟩,⟨(R u49 Z2527 49),Z7728,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3684⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5660 u93 93),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u96 (R u88 Z1666 88) 96),Z7017,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,Z2777,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6182,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1995,Z7412,Z1995,Z1995⟩,(R u107 Z3028 107),(R (R Z4790 u72 72) u84 84)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6620,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z7537,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,Z3265,(R (R Z5065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5338 u84 84) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1409 u92 92),(R Z6907 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2575,(R Z7754 u92 92),Z2575,Z2575⟩,Z3793⟩,⟨⟨(R u16 Z355 16),Z5956,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1780,Z7092,Z1780,Z1780⟩,(R u120 (R u88 Z2875 88) 120),(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z776,Z6348,Z776,Z776⟩,⟨(R u48 Z2058 48),Z7442,(R u48 Z2058 48),(R u48 Z2058 48)⟩,Z3070,(R Z4868 u72 72)⟩,⟨⟨Z1164,Z6722,Z1164,Z1164⟩,⟨(R u109 Z2317 109),(R Z7588 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320,(R (R (R Z5102 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5417 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1467,Z6950,Z1467,Z1467⟩,⟨(R Z2650 u56 56),Z7782,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3854⟩,⟨⟨(R Z480 u14 14),Z6050,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1879,Z7144,Z1879,Z1879⟩,Z2946,Z4616⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6428,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2169,Z7459,Z2169,Z2169⟩,(R u109 Z3143 109),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R Z1305 u93 93),Z6787,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2360 109),Z7604,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3491,(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5558 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1586,Z6991,Z1586,Z1586⟩,⟨(R u113 Z2718 113),Z7822,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3882⟩,⟨⟨(R u107 Z542 107),Z6100,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1956,Z7242,Z1956,Z1956⟩,Z2985,(R (R (R Z4755 u14 14) u72 72) u78 78)⟩,⟨⟨Z991,(R Z6542 u92 92),Z991,Z991⟩,⟨(R u107 Z2228 107),Z7496,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3208,(R Z4976 u87 87)⟩,⟨⟨Z1321,Z6833,Z1321,Z1321⟩,⟨(R u113 Z2509 113),(R Z7692 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591,(R (R Z5157 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5166 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,Z6848,Z1327,Z1327⟩,⟨(R u113 Z2515 113),Z7700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨(R u65 Z226 65),(R Z5569 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1591,(R Z6999 u92 92),Z1591,Z1591⟩,⟨Z2731,Z7851,Z2731,Z2731⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R u107 Z556 107),(R Z6132 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1979,(R Z7251 u92 92),Z1979,Z1979⟩,Z2990,(R (R (R Z4761 u14 14) u72 72) u78 78)⟩,⟨⟨Z999,(R Z6564 u92 92),Z999,Z999⟩,⟨(R u107 Z2234 107),Z7513,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3232 u47 47),Z4999⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5224 u87 87) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z6873,Z1360,Z1360⟩,⟨(R u49 Z2532 49),(R Z7735 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩,⟨⟨Z300,Z5705,Z300,Z300⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7026,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2809 u56 56),(R (R (R Z4148 u14 14) u78 78) u93 93)⟩,⟨⟨(R u45 Z634 45),Z6218,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z2020 u47 47),Z7417,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u107 Z3041 107),(R (R Z4798 u72 72) u84 84)⟩,⟨⟨(R u22 Z1104 22),Z6674,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u107 Z2276 107),Z7552,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u120 Z3292 120),(R (R Z5072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5362 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1417,(R Z6936 u92 92),Z1417,Z1417⟩,⟨(R u49 Z2591 49),(R Z7765 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3811⟩,⟨⟨Z366,Z5980,Z366,Z366⟩,⟨(R u107 Z1818 107),Z7105,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 (R u88 Z2884 88) 120),(R Z4416 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u120 Z2078 120),(R Z7448 u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R Z3101 u92 92),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R Z1169 u24 24),Z6739,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2323 109),(R Z7593 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357,(R (R (R Z5108 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z161,(R (R Z5521 u87 87) u93 93),Z161,Z161⟩,⟨Z1519,(R Z6961 u92 92),Z1519,Z1519⟩,⟨(R u120 Z2660 120),Z7788,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3863⟩,⟨⟨Z499,Z6066,Z499,Z499⟩,⟨Z1888,Z7196,Z1888,Z1888⟩,Z2965,Z4724⟩,⟨⟨Z936,Z6438,Z936,Z936⟩,⟨Z2197,Z7475,Z2197,Z2197⟩,Z3176,Z4934⟩,⟨⟨Z1310,(R Z6808 u92 92),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7622,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500,(R (R Z5132 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5172 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1340,Z6852,Z1340,Z1340⟩,⟨(R u113 Z2519 113),Z7706,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩,⟨⟨(R u65 Z233 65),(R Z5585 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1605 96),Z7003,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2755 u56 56),Z4054⟩,⟨⟨Z565,Z6152,Z565,Z565⟩,⟨Z1988,Z7260,Z1988,Z1988⟩,Z2995,(R (R (R Z4767 u14 14) u72 72) u78 78)⟩,⟨⟨Z1009,Z6584,Z1009,Z1009⟩,⟨(R u107 Z2239 107),(R Z7530 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3252,Z5021⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5247 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1371,Z6879,Z1371,Z1371⟩,⟨(R u113 Z2552 113),(R Z7739 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨Z320,(R Z5752 u93 93),Z320,Z320⟩,⟨Z1755,Z7033,Z1755,Z1755⟩,(R u120 Z2818 120),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z724,Z6308,Z724,Z724⟩,⟨Z2046,Z7422,Z2046,Z2046⟩,Z3047,(R (R Z4818 u72 72) u87 87)⟩,⟨⟨(R u22 Z1114 22),Z6694,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 Z2300 45),(R Z7578 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u120 (R u96 Z3299 96) 120),(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5383 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1427,Z6941,Z1427,Z1427⟩,⟨(R u113 Z2614 113),Z7774,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3822⟩,⟨⟨(R u1 Z420 1),Z5994,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1849,(R Z7131 u92 92),Z1849,Z1849⟩,Z2893,Z4460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6412 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2102,(R Z7452 u92 92),Z2102,Z2102⟩,Z3105,(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z1275,Z6751,Z1275,Z1275⟩,⟨(R u109 Z2327 109),Z7597,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3412,(R (R (R Z5114 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z176,(R (R Z5535 u87 87) u93 93),Z176,Z176⟩,⟨(R u22 Z1537 22),Z6967,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u120 Z2671 120),Z7793,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3874⟩,⟨⟨(R Z507 u78 78),Z6082,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u109 Z1924 109),(R Z7217 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2972,(R (R Z4735 u72 72) u84 84)⟩,⟨⟨Z959,Z6448,Z959,Z959⟩,⟨Z2204,Z7483,Z2204,Z2204⟩,Z3191,(R Z4944 u84 84)⟩,⟨⟨Z1314,Z6812,Z1314,Z1314⟩,⟨(R u49 Z2493 49),Z7627,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3540,(R (R (R Z5139 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5182 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1350,Z6857,Z1350,Z1350⟩,⟨(R u49 Z2524 49),Z7723,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3654⟩,⟨⟨Z247,Z5595,Z247,Z247⟩,⟨(R u96 (R u88 Z1653 88) 96),Z7008,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,(R u120 Z2771 120),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨(R u16 Z582 16),Z6174,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1992,Z7398,Z1992,Z1992⟩,(R u43 Z3005 43),(R (R Z4773 u72 72) u93 93)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z6594,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2245 43),Z7534,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3262,(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5329 u84 84) u87 87) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1404,Z6897,Z1404,Z1404⟩,⟨(R u113 Z2556 113),(R Z7746 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5851,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1775,Z7076,Z1775,Z1775⟩,(R u120 Z2868 120),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨(R Z773 u80 80),Z6332,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2050,Z7438,Z2050,Z2050⟩,Z3065,(R (R Z4825 u72 72) u87 87)⟩,⟨⟨Z1161,Z6716,Z1161,Z1161⟩,⟨(R u109 Z2314 109),Z7584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u120 (R u96 Z3308 96) 120),(R (R (R Z5085 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5405 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1434 u32 32),Z6945,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2628,Z7778,Z2628,Z2628⟩,Z3842⟩,⟨⟨(R u65 Z446 65),Z6034,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1862,Z7140,Z1862,Z1862⟩,(R u113 Z2934 113),(R Z4544 u93 93)⟩,⟨⟨Z883,Z6420,Z883,Z883⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7456,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3134 109),(R (R Z4914 u14 14) u78 78)⟩,⟨⟨(R Z1301 u93 93),Z6780,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u48 (R u45 Z2332 45) 48),Z7601,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,Z3472,(R (R Z5119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5541 u87 87) u93 93),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1583,Z6984,Z1583,Z1583⟩,⟨(R u49 Z2694 49),Z7813,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3879⟩,⟨⟨(R Z511 u78 78),Z6092,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1943,(R Z7238 u92 92),Z1943,Z1943⟩,Z2979,(R (R (R Z4751 u14 14) u72 72) u78 78)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6518,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7491 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3205,(R Z4967 u87 87)⟩,⟨⟨Z1318,Z6816,Z1318,Z1318⟩,⟨(R u113 Z2506 113),(R Z7688 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3582,(R (R (R Z5145 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5194 u84 84) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1354 u92 92),Z6865,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2528 49),Z7729,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3708⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5662 u93 93),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z7018,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,(R Z2785 u86 86),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R Z615 u92 92),(R Z6194 u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1996,(R Z7413 u92 92),Z1996,Z1996⟩,(R u107 Z3031 107),(R (R Z4791 u72 72) u84 84)⟩,⟨⟨(R u22 Z1100 22),Z6626,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7538,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,(R u48 Z3267 48),(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5339 u84 84) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1410 u92 92),Z6908,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2576 49),(R Z7759 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨Z357,Z5960,Z357,Z357⟩,⟨Z1781,(R Z7097 u92 92),Z1781,Z1781⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z4270 u84 84) u93 93)⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z6350,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u48 Z2060 48),Z7443,(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z3075,(R Z4874 u72 72)⟩,⟨⟨Z1165,Z6725,Z1165,Z1165⟩,⟨(R u109 Z2319 109),(R Z7589 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3322,(R (R (R Z5103 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z139,(R Z5509 u87 87),Z139,Z139⟩,⟨Z1468,Z6954,Z1468,Z1468⟩,⟨(R Z2651 u56 56),Z7783,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3858⟩,⟨⟨Z483,Z6052,Z483,Z483⟩,⟨Z1884,Z7189,Z1884,Z1884⟩,Z2947,Z4640⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6430,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2175,Z7460,Z2175,Z2175⟩,(R u109 Z3145 109),(R (R Z4920 u14 14) u78 78)⟩,⟨⟨(R Z1306 u93 93),Z6789,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2361 109),Z7607,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3493,(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5559 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1587,(R Z6992 u92 92),Z1587,Z1587⟩,⟨(R u113 Z2719 113),Z7823,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3883⟩,⟨⟨(R u107 Z545 107),Z6112,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1959,Z7244,Z1959,Z1959⟩,Z2986,(R (R (R Z4756 u14 14) u72 72) u78 78)⟩,⟨⟨Z992,(R Z6550 u92 92),Z992,Z992⟩,⟨(R u107 Z2229 107),Z7497,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3209,(R Z4980 u93 93)⟩,⟨⟨Z1322,(R Z6839 u92 92),Z1322,Z1322⟩,⟨(R u113 Z2510 113),(R Z7693 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3594,(R (R Z5158 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18537 ok18537)
