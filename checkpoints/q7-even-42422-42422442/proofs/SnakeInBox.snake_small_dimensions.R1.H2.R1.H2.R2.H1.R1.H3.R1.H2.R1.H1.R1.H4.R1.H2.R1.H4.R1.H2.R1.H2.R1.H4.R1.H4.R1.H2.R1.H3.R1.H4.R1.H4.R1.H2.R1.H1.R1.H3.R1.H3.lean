import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s39761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 8707691946493453205524) (lf 57349)) (node (lf 97318524510375) (lf 138551552360572) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 8855256906177794457646) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 1062972117136277518) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269899) (lf 3228003) (lf 765703200144965670) (lf 1269899)) (node (lf 16443138213) (lf 954868679756480536) (lf 16443138213) (lf 16443138213)) (node (lf 8117540287063797563540) (lf 7600923349557583544374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347121) (lf 1153037514895786032) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5973155865) (lf 123156241842200) (lf 9445831937515448074282) (lf 5973155865)) (node (lf 138001528610995) (lf 7084369466302363254814) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956932425629850) (lf 9298059838636526469184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956283609) (lf 738665109706276872) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31338833174565) (lf 927848738104918074) (lf 1153049056546455612) (lf 31338833174565)) (node (lf 8657575997) (lf 1135002771930857512) (lf 8657575997) (lf 8657575997)) (node (lf 15906676933) (lf 9298276018015710412876) (lf 15906676933) (lf 15906676933)) (node (lf 70927023743041) (lf 8781713103371979554824) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9445480653445977653284) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 100059182333976) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679563) (lf 7600923345159537033262) (lf 1679563) (lf 1679563)) (node (lf 62129856929871) (lf 90166329311268) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113810124955787) (lf 3375473) (lf 8707691956389057855526) (lf 113810124955787)) (node (lf 34638307581975) (lf 1117004865827602456) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023635) (lf 954863185017077814) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 122608297689148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302559) (lf 878307491057238046) (lf 9002866888664269963312) (lf 1302559)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 8855392024062220468288) (lf 1810637) (lf 1810637)) (node (lf 8523833403) (lf 9002758780282980319240) (lf 8523833403) (lf 8523833403))) (node (node (lf 57728186064937) (lf 1080971125838446656) (lf 9445795923012080205892) (lf 57728186064937)) (node (lf 565315) (lf 1116994970222805032) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9150666041026793046100) (lf 16577781927) (lf 16577781927)) (node (lf 141304224686273) (lf 747675607495917582) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3391821) (lf 8781442902787499622436) (lf 1105927)) (node (lf 4362477615) (lf 918829986595848216) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 8265060175009817395246) (lf 16040714383) (lf 16040714383)) (node (lf 1080995317913796814) (lf 122606687060006) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149536802717704) (lf 3187075) (lf 7010555475006696325162) (lf 149536802717704)) (node (lf 9076626847213796245654) (lf 1135030259721961496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 8855301948771138011194) (lf 6510288921) (lf 6510288921)) (node (lf 16712114389) (lf 1062972120357503038) (lf 16712114389) (lf 16712114389))) (node (node (lf 532505) (lf 109964249595944) (lf 8560145031993947045938) (lf 532505)) (node (lf 34638307647519) (lf 8265060166213724373022) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 8855355999663247949896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658419804) (lf 8707655911099364409352) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7315267627) (lf 954875282128011340) (lf 7315267627) (lf 7315267627)) (node (lf 8412670172895966150788) (lf 1135017065582231592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803301) (lf 116009886015530) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 8781451897892126474254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3408215) (lf 1098968476816998436) (lf 1122313)) (node (lf 16107700401) (lf 1116992771199516696) (lf 16107700401) (lf 16107700401)) (node (lf 131956429390024) (lf 8855446057362144362542) (lf 131956429390024) (lf 131956429390024)) (node (lf 13577312605488510992432) (lf 1044951123436044330) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408773) (lf 107215269134371) (lf 855777391849996330) (lf 14295408773)) (node (lf 11511308769138242289688) (lf 1008893184392364062) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 614427) (lf 8855446063959214129210) (lf 614427) (lf 614427)) (node (lf 66528440295481) (lf 1153055659991761012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125355399856260) (lf 107214061682734) (lf 9445795916415010439224) (lf 125355399856260)) (node (lf 864796144299327662) (lf 9298167906335885885470) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8929278100447367282850) (lf 9298276015816687157320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609204256988) (lf 1044909887320457224) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 26941189316623) (lf 1117009268907638868) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101532535098123534404) (lf 1117015860944044072) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 1062972116733624328) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 9003074035555431710734) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1062930883168141332) (lf 1138821)) (node (lf 105015240155303) (lf 837756396002066456) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980235) (lf 7084387489496965791790) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 116008409333780) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 3260777) (lf 6567833615037838524454) (lf 11476787339)) (node (lf 16443187349) (lf 1135012667535654936) (lf 16443187349) (lf 16443187349)) (node (lf 778329) (lf 9298023804341949300790) (lf 778329) (lf 778329)) (node (lf 16175145137) (lf 1071979318806954034) (lf 16175145137) (lf 16175145137))) (node (node (lf 1302683) (lf 131948912074776) (lf 8560118009296671146032) (lf 1302683)) (node (lf 138001260109995) (lf 9150404802561591132190) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 8265060184905422045248) (lf 8389402717) (lf 8389402717)) (node (lf 136905641107641) (lf 8707601867903835865096) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26940786663433) (lf 1135009371618508858) (lf 1099009158747635772) (lf 26940786663433)) (node (lf 8657575985) (lf 900819985864507432) (lf 8657575985) (lf 8657575985)) (node (lf 15369543845) (lf 954876379156611150) (lf 15369543845) (lf 15369543845)) (node (lf 70926889590849) (lf 9445831918823750402056) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 765702100633337892) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 112155286634520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810637) (lf 9150449847353957941294) (lf 1810637) (lf 1810637)) (node (lf 61029808201775) (lf 1044957720103157796) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 113811198697607) (lf 3506545) (lf 1062940778772791334) (lf 113811198697607)) (node (lf 101717107957927) (lf 1008919572671741976) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 1008906380545622070) (lf 1826967) (lf 1826967)) (node (lf 66528306045013) (lf 127558314950716) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 105014031999119) (lf 954870333990141982) (lf 8707908134668730171440) (lf 105014031999119)) (node (lf 69823350956091) (lf 8265006123018195828766) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 8855446067257749012544) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 6789167505832317108232) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959808043) (lf 105564056043584) (lf 9003083092232709718120) (lf 3959808043)) (node (lf 1663171) (lf 927847081589604392) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1117009264277127252) (lf 66528037642343) (lf 66528037642343)) (node (lf 141303956119745) (lf 765690006005432334) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 828752495416639524) (lf 4764852231)) (node (lf 532529) (lf 1080959575597105176) (lf 532529) (lf 532529)) (node (lf 16174932173) (lf 918829989951537198) (lf 16174932173) (lf 16174932173)) (node (lf 1076488969238724782) (lf 1062972118746890278) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013707411) (lf 3416479) (lf 8781442906086034505770) (lf 12013707411)) (node (lf 35737953558569) (lf 131949851967512) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 8265042167208377647162) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618513108) (lf 1153037516237963332) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1297089473536049176) (lf 136350381572136) (lf 1062950674377441336) (lf 1297089473536049176)) (node (lf 96111964126363120197550110) (lf 918821193858514974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876163) (lf 9150512912042392404040) (lf 1876163) (lf 1876163)) (node (lf 114852675792886373586534460) (lf 8560090965708674318344) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4094042149) (lf 1117004868713644108) (lf 4094042149) (lf 4094042149)) (node (lf 13893181639) (lf 1008918473160097832) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579048063176) (lf 1004393985495842824) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375377) (lf 8781478919489890746382) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899151881) (lf 3391835) (lf 9445588739837034741796) (lf 4899151881)) (node (lf 11289920815357025861650) (lf 900822184887795736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 9150666020136072118318) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 1071972721200316458) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 107214061027352) (lf 1071950177185005610) (lf 3691241495)) (node (lf 16711688377) (lf 86869874638878) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 9150666026733141884986) (lf 1810635) (lf 1810635)) (node (lf 70926621024345) (lf 6493893499862860808200) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 88859811084653856798556166) (lf 927848737836482614) (lf 1062953972912341052) (lf 88859811084653856798556166)) (node (lf 860289795624386718) (lf 1080950780444147742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7047258181) (lf 9150512914241415659596) (lf 7047258181) (lf 7047258181)) (node (lf 115457138711704186097745982) (lf 1152996279987961864) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 25841409253391) (lf 1080987068958376032) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 1135039055815114792) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 1153044109281198088) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 6272640672762163413028) (lf 1138823)) (node (lf 131404458762415) (lf 927828389891653656) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 7822257252446690033710) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1004393987374891044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1679493) (lf 3178861) (lf 8707655927592038826022) (lf 1679493)) (node (lf 134152768077972) (lf 1008916274136809496) (lf 134152768077972) (lf 134152768077972)) (node (lf 581655) (lf 7822338321638029361206) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 1004407182856798264) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 138549404860440) (lf 882802288551755824) (lf 10671579283)) (node (lf 1126004372998013082) (lf 7379535385880762466334) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 918839885556187200) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812360888) (lf 6494001586253917896712) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57727112241161) (lf 918839888039215168) (lf 8707908142365311565886) (lf 57727112241161)) (node (lf 141300197744817) (lf 1080963973643681832) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 9298239990318203011150) (lf 7449927719) (lf 7449927719)) (node (lf 70926621089889) (lf 6125057700878335901710) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 8781415881189735350308) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 131948911853592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906611405) (lf 7600959373956556062766) (lf 15906611405) (lf 15906611405)) (node (lf 110621361574202983892762670) (lf 1099000915631702052) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 927837190347636870) (lf 3252619) (lf 8560145025396877279270) (lf 927837190347636870)) (node (lf 135802102669479) (lf 113258154016792) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 9298276005921082507318) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250566740) (lf 130856849883196) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 999903581552427150) (lf 1116999920575774750) (lf 9003074054247129382960) (lf 999903581552427150)) (node (lf 69823350956079) (lf 864777998329970718) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 9150666030031676768320) (lf 1826975) (lf 1826975)) (node (lf 70926889607277) (lf 8560054936911655288840) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 129205167055019) (lf 954873085252239432) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115941660810297348) (lf 1116998268757737512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1080987064327864416) (lf 66527500509225) (lf 66527500509225)) (node (lf 1157563659344150720) (lf 9002776797980024717326) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 8781478931584518651940) (lf 11208302727)) (node (lf 62126769446953) (lf 837769590141796376) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101173961) (lf 9150512897748741242926) (lf 15101173961) (lf 15101173961)) (node (lf 62129856946225) (lf 950357389318963242) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243006692703223812) (lf 3539325) (lf 8560090984400371990570) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 783713199668396062) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 7822338323837052616762) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 1071986468652433516) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 918841538044854318) (lf 8560145035292481929272) (lf 417827)) (node (lf 106115691405471) (lf 9298086841542593069086) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892547) (lf 954873080621727816) (lf 1892547) (lf 1892547)) (node (lf 141304224719085) (lf 7010591485112017682440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351139265060618276) (lf 954876383787122766) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 13893165191) (lf 1008919572671741992) (lf 13893165191) (lf 13893165191)) (node (lf 1117024664621465800) (lf 1004399483054063624) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277077) (lf 1062927584633257998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9195012228) (lf 3408225) (lf 9445777891021384646692) (lf 9195012228)) (node (lf 12550824083) (lf 1008908577555300376) (lf 12550824083) (lf 12550824083)) (node (lf 64327403610181) (lf 1116988373556199470) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074417) (lf 1153044111562899498) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282224791) (lf 105564055535640) (lf 8707718980185845383210) (lf 12282224791)) (node (lf 34638710399019) (lf 7379481342685233922078) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 1116994970625966138) (lf 2056415) (lf 2056415)) (node (lf 113643749955258445950812216) (lf 9002650693891923230728) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 127005875364007) (lf 1080971125167358006) (lf 1044942872669356092) (lf 127005875364007)) (node (lf 70922862583869) (lf 819750793317302312) (lf 70922862583869) (lf 70922862583869)) (node (lf 7852564549) (lf 9150539935839179931724) (lf 7852564549) (lf 7852564549)) (node (lf 70927023841401) (lf 8560172030501967134728) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 61026049810447) (lf 123156242088032) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490495625) (lf 138546921832488) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 950352989393338382) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 6494019607249497178132) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 7010510435711887654948) (lf 1204363)) (node (lf 131403384971431) (lf 1116979577059786776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1495254455082893380) (lf 9297996778346138517550) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1135039063399416012) (lf 1004399484933111844) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5301854223) (lf 3211631) (lf 8707664934791293583398) (lf 5301854223)) (node (lf 34638441930803) (lf 109959619084312) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777863) (lf 9298077847537477845046) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 1062972119954849848) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 107212987236382) (lf 1098975073886765104) (lf 12550627467)) (node (lf 68723839311931) (lf 8264979101420431556638) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832804045) (lf 9150512907644345892928) (lf 14832804045) (lf 14832804045)) (node (lf 9445854496202495295672) (lf 7010510420318724866056) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31338833158153) (lf 954870336271843392) (lf 9445804926912800079934) (lf 31338833158153)) (node (lf 140750441922744) (lf 864793387331960872) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 8855446078252865290324) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751857) (lf 738668408241160206) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1613957) (lf 3408201) (lf 792723698397610020) (lf 1613957)) (node (lf 4362477615) (lf 819750793317302296) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879339945998) (lf 9150485876150976970798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192058031) (lf 1004396186532397094) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122889) (lf 3449251) (lf 9445795906519405789222) (lf 122889)) (node (lf 135802505322663) (lf 1135023662652096536) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 7527136375461634375738) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 140751649374268) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6509813785) (lf 100066497314856) (lf 8707691962986127622194) (lf 6509813785)) (node (lf 69823216705591) (lf 9150485867354883948574) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821465) (lf 1116998269160849472) (lf 17248821465) (lf 17248821465)) (node (lf 70926889558077) (lf 6789194527430081380360) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1053944578863022218) (lf 1135017068199903304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670172896167502018) (lf 927851479636181032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751456828358694338600) (lf 9298276037806919712880) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293443) (lf 7231916388498450808846) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 882795691481989156) (lf 13355835527)) (node (lf 12886352046) (lf 927841584031383576) (lf 12886352046) (lf 12886352046)) (node (lf 123159128408264) (lf 8855392014166615818286) (lf 123159128408264) (lf 123159128408264)) (node (lf 70926084186217) (lf 122606955495466) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14295408787) (lf 3441023) (lf 8560118005998136262698) (lf 14295408787)) (node (lf 66524816023577) (lf 900806791724859422) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 8265069188806141919290) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 1153051261945249900) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 1080971124630487086) (lf 8707908139066776682552) (lf 1466531)) (node (lf 105015911309487) (lf 9150539910550412492830) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925283) (lf 1008916276150272072) (lf 1925283) (lf 1925283)) (node (lf 1153060609606975724) (lf 9002839845076273135624) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 26941189349415) (lf 1135020368882270286) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 1117009263874179112) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 122604673794056) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 8707908115977032499214) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13422895238) (lf 3514795) (lf 9445804912619148918820) (lf 13422895238)) (node (lf 12416606373) (lf 102263037575192) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632852) (lf 8855274924974350483510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 1004407182319927344) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677893641) (lf 112163272884248) (lf 9445777894319919530026) (lf 1677893641)) (node (lf 32439015923739) (lf 9150368773764572102686) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728667) (lf 7822320312737077985344) (lf 1728667) (lf 1728667)) (node (lf 141303956300009) (lf 6125057697579801018376) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1035923583015338118) (lf 864793393975787578) (lf 1153029265336860732) (lf 1035923583015338118)) (node (lf 70922862583857) (lf 918829986595848232) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443580645) (lf 9150593979034708475980) (lf 16443580645) (lf 16443580645)) (node (lf 70927023808625) (lf 9445615746041636225032) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 61027123585039) (lf 1135039060579942512) (lf 61027123585039) (lf 61027123585039)) (node (lf 15638012041) (lf 7527091332868290822190) (lf 15638012041) (lf 15638012041)) (node (lf 62129722662989) (lf 122605076447246) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309863) (lf 792714902304587796) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3391789) (lf 9445561709443177447444) (lf 155655)) (node (lf 105015240155307) (lf 86864103194648) (lf 105015240155307) (lf 105015240155307)) (node (lf 7181295691) (lf 9150404811357684154414) (lf 7181295691) (lf 7181295691)) (node (lf 110016824881924623630630988) (lf 1071979316391034894) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1400971) (lf 3309923) (lf 7010528451209908797478) (lf 1400971)) (node (lf 16443138197) (lf 1008911876090232856) (lf 16443138197) (lf 16443138197)) (node (lf 9003002018649834406036) (lf 8265006136212335362102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177905) (lf 1153044111965552688) (lf 16175177905) (lf 16175177905))) (node (node (lf 84628054252196339615170568) (lf 123158389325848) (lf 801737494722134064) (lf 84628054252196339615170568)) (node (lf 105015911211163) (lf 7822239229252087496734) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 900825487046672448) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 7010501413119470108680) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 22542605918217) (lf 1008913531397734458) (lf 1071986461069115452) (lf 22542605918217)) (node (lf 4362543153) (lf 95665967710248) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 1117004866230616140) (lf 15906676901) (lf 15906676901)) (node (lf 70927023611969) (lf 9003074032256896827400) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 6494019616045590200356) (lf 2483101701)) (node (lf 131404458746023) (lf 102258474024984) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980293) (lf 7822284274044454305838) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574799) (lf 122606552842276) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697611) (lf 3408241) (lf 855775192826740774) (lf 113811198697611)) (node (lf 93696104730989123407855638) (lf 1135019264605519896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 8855446061760190873654) (lf 1728663) (lf 1728663)) (node (lf 66528306159701) (lf 116011630624828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 4228112399) (lf 900827138461597726) (lf 9445588746434104508464) (lf 4228112399)) (node (lf 35738356244535) (lf 7527136360068471586846) (lf 35738356244535) (lf 35738356244535)) (node (lf 2072797) (lf 9150539929242110165056) (lf 2072797) (lf 2072797)) (node (lf 16980599027) (lf 9445480638052814864392) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727649128457) (lf 1116999922857476160) (lf 8781713156148537688168) (lf 57727649128457)) (node (lf 581699) (lf 102263037575208) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9298239993616737894484) (lf 15503777959) (lf 15503777959)) (node (lf 141304224555201) (lf 8707610878401625505806) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 9002803831672416895012) (lf 1006706695)) (node (lf 7583703087) (lf 927837185984806936) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 8855355985369596788782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796782) (lf 1004407181648838694) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 3219847) (lf 7231916403891613597738) (lf 1204243)) (node (lf 9076653869361651826838) (lf 123153758814232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 9150449853951027707962) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461525) (lf 1071979319612260414) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 794649) (lf 113262784528424) (lf 8707718984583891894322) (lf 794649)) (node (lf 69823216672815) (lf 8855355976573503766558) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 9150503904843137646664) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419772) (lf 9002803816279254106120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4093992997) (lf 954875284275494988) (lf 4093992997) (lf 4093992997)) (node (lf 1630279) (lf 109959619084328) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1004380791356112904) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 828740400788733966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020807) (lf 3424599) (lf 1153011673150750756) (lf 4899020807)) (node (lf 1466419) (lf 1135007169977434136) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242032) (lf 1044957720505810986) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1237015) (lf 107212987154456) (lf 882798990016872490) (lf 1237015)) (node (lf 12953526455) (lf 1080950779504033822) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 9150593969139103825978) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926621122665) (lf 6051171642093026263048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1368103) (lf 878304194132918326) (lf 9445831945212029468728) (lf 1368103)) (node (lf 864796144299327646) (lf 1008893186406088734) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 1117002667207360584) (lf 1876069) (lf 1876069)) (node (lf 70927023726655) (lf 1062924286098374664) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 61026184060967) (lf 1135023667417153620) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101460469257547055112) (lf 1135030259721961512) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 1071972718918615048) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 9445795893325266255886) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1153002877057728532) (lf 1204357)) (node (lf 97318524477583) (lf 864777994168942616) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772278987) (lf 7379535394676855488558) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 1062965520469164052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3309929) (lf 6789194543922755797030) (lf 11476885643)) (node (lf 16443023509) (lf 105561572507672) (lf 16443023509) (lf 16443023509)) (node (lf 729159) (lf 864791192469504054) (lf 729159) (lf 729159)) (node (lf 17248952497) (lf 1153044112099770418) (lf 17248952497) (lf 17248952497))) (node (node (lf 1269907) (lf 131954482479128) (lf 8707691961886615994416) (lf 1269907)) (node (lf 855786745484361882) (lf 9297978755151535980574) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 8855355995265201438784) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185273) (lf 8781388844198808289288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57727649128487) (lf 107214866989114) (lf 1153052355081388092) (lf 57727649128487)) (node (lf 96718788228421268288241712) (lf 927841584031383592) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074085041038983332) (lf 8855446074954330406990) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926889525345) (lf 6272559595874242691086) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7010528450110397169700) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 113254932480024) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1941709) (lf 9298023799943902789678) (lf 1941709) (lf 1941709)) (node (lf 69826438094895) (lf 1062965521542905892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198828687) (lf 3391859) (lf 1071947978161750054) (lf 113811198828687)) (node (lf 105015777091751) (lf 1080977167783411736) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 9150666024534118629430) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250681444) (lf 129756532932668) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 999886538786652302) (lf 1008913529518686238) (lf 8781695110963702595632) (lf 999886538786652302)) (node (lf 35738356211743) (lf 8855301933377975222302) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 9150593972437638709312) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 765686707470549000) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959775243) (lf 107215269642304) (lf 9445804950002544263272) (lf 3959775243)) (node (lf 1613893) (lf 954868679756480552) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1135023662786642004) (lf 66528037642313) (lf 66528037642313)) (node (lf 141303419248833) (lf 7231889366900686536718) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 7010591500505180471332) (lf 4765048839)) (node (lf 7583834161) (lf 1116988373152940056) (lf 7583834161) (lf 7583834161)) (node (lf 15101190345) (lf 7822347324439237607470) (lf 15101190345) (lf 15101190345)) (node (lf 1974385) (lf 1071979318001647654) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 3441021) (lf 9002803834970951778346) (lf 12013756563)) (node (lf 35737953558553) (lf 1135043453861691416) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 8855337977568157040698) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 1062977069569114216) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 136352529055784) (lf 1071957873766400056) (lf 303139)) (node (lf 96114251527134608588390430) (lf 8265069173412979130398) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876131) (lf 9298086864632337252424) (lf 1876131) (lf 1876131)) (node (lf 141304224768245) (lf 8707664918298619166728) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 7315267621) (lf 1117004870861127756) (lf 7315267621) (lf 7315267621)) (node (lf 15503794375) (lf 1080976068271767592) (lf 15503794375) (lf 15503794375)) (node (lf 1117024664621465828) (lf 950352988990685192) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 855761998687207438) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899282953) (lf 3490139) (lf 9445615761434799013924) (lf 4899282953)) (node (lf 12550856883) (lf 918836583665713176) (lf 12550856883) (lf 12550856883)) (node (lf 1990867) (lf 9298239972726016966702) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 1071979318270083114) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 107214597963800) (lf 1098971775351881770) (lf 10671546515)) (node (lf 136352328261814) (lf 6715398556030482104350) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056413) (lf 9298239979323086733370) (lf 2056413) (lf 2056413)) (node (lf 70926621024313) (lf 6789041405042750504968) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 88859811120682653817520134) (lf 954870335600754742) (lf 1071961172301299772) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 9298275992726942973982) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 9298086866831360507980) (lf 7047258149) (lf 7047258149)) (node (lf 115457138711701987074490430) (lf 8560145008904202862600) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 61026049810471) (lf 1117015865977405536) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512009) (lf 131949851967528) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 950349690858405902) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 6493992585651732906004) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 6494001601647080685604) (lf 1204359)) (node (lf 131403519221903) (lf 954849988058529816) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 8264979110216524578862) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 950352990869733412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13691338884) (lf 3195245) (lf 9445525690541763067942) (lf 13691338884)) (node (lf 134152365310100) (lf 1080973869248479256) (lf 134152365310100) (lf 134152365310100)) (node (lf 103367511432038938879508502) (lf 8265060179407863906358) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 1044951124375568440) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 138551552344088) (lf 1044931877553012784) (lf 10671579275)) (node (lf 1126002723126591642) (lf 7527109338470707314718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 7822347334334842257472) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812229816) (lf 6567788562548890320904) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31339370061861) (lf 918841539252813888) (lf 9445777905315035807806) (lf 31339370061861)) (node (lf 141300197695665) (lf 1116992771199516712) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 1080977168723214414) (lf 6912794663) (lf 6912794663)) (node (lf 70926621089857) (lf 6272631653468280750094) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 9002776810074652622884) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 136347495235608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 7822320302841473335342) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 1153037514090479652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927837191354310794) (lf 3375481) (lf 8707718977986822127654) (lf 927837191354310794)) (node (lf 105015642841255) (lf 1008922871206674456) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1116992771602710582) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 134154579509308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191210140077751713934) (lf 1134996726899245086) (lf 9445795912016963928112) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 7822320294045380313118) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 9298239982621621616704) (lf 1843297) (lf 1843297)) (node (lf 70926889607229) (lf 8707628889501600137224) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 837765199679471754) (lf 1008916280780783688) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 97926681115943859833552900) (lf 1135012667535654952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820872) (lf 9298276029010826690656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 1157563658807279808) (lf 9445498655749859262478) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 9002839860469435924516) (lf 13355786375)) (node (lf 7583703081) (lf 864791188308672536) (lf 7583703081) (lf 7583703081)) (node (lf 16174915785) (lf 9298086850338686091310) (lf 16174915785) (lf 16174915785)) (node (lf 70926084202601) (lf 950360687853895722) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1243039678052057092) (lf 3359103) (lf 8707664936990316838954) (lf 1243039678052057092)) (node (lf 66524279136281) (lf 819741997224230942) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 8265060181606887161914) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 1099008065611399276) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351843) (lf 927848737299611694) (lf 8707718987882426777656) (lf 1351843)) (node (lf 106115691372719) (lf 927828393113272350) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892515) (lf 8855446071655795523656) (lf 1892515) (lf 1892515)) (node (lf 141304224653533) (lf 8560117987306438590472) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351139265865973802) (lf 1008919579315667022) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 15503777927) (lf 1117005965339246632) (lf 15503777927) (lf 15503777927)) (node (lf 1117024664621449416) (lf 1004403881100640264) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293461) (lf 1071934784022216718) (lf 3293461) (lf 3293461)))) (node (node (node (lf 109960357789828) (lf 3440993) (lf 8781713118765142343716) (lf 109960357789828)) (node (lf 16308986035) (lf 1080966172666970136) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 1135002772065714222) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952559) (lf 1004403883784994864) (lf 17248952559) (lf 17248952559))) (node (node (lf 12282159239) (lf 107215269134360) (lf 8707746001783609655338) (lf 12282159239)) (node (lf 33539064487979) (lf 7600842271570151194654) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 1135009369135480890) (lf 1826971) (lf 1826971)) (node (lf 113643491687329514818043960) (lf 6272559592575707807752) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005338427527) (lf 1116999922186387510) (lf 1062957271447273532) (lf 127005338427527)) (node (lf 35738356228145) (lf 837765192095219752) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 9298113888429124780108) (lf 7852564517) (lf 7852564517)) (node (lf 70927023841393) (lf 8707745983091911983112) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 34637770711055) (lf 123158389571680) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 6863008546213539004462) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712141) (lf 1004396184921784334) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162407) (lf 6789167512429386874900) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3195197) (lf 8560036937906308562980) (lf 1335435)) (node (lf 105015105904783) (lf 1134993975837704216) (lf 105015105904783) (lf 105015105904783)) (node (lf 1495254456089550922) (lf 837765196658720814) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1135037413930598604) (lf 1004403882979688484) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301985295) (lf 3244399) (lf 828753594928267302) (lf 5301985295)) (node (lf 31339772796967) (lf 954875276826345496) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 8265069186607118663734) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 1071972722139840568) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269909) (lf 819744752982736926) (lf 1153018270220517424) (lf 1269909)) (node (lf 8389107771) (lf 8855274911780210950174) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 9298086860234290741312) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 8560036922513145774088) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999397) (lf 1008911880586788928) (lf 8707908145663846449220) (lf 57728185999397)) (node (lf 140750441922736) (lf 900822184887795752) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257831) (lf 9150593983432754987092) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751841) (lf 8560027918612425900046) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 7010555471708161441828) (lf 11074183301)) (node (lf 401455) (lf 837765192095219736) (lf 401455) (lf 401455)) (node (lf 12322920488879339913230) (lf 9298059828740921819182) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507191861423) (lf 1004399485067329574) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3288457225) (lf 3473785) (lf 6567833617236861780010) (lf 3288457225)) (node (lf 7010591510958326464662) (lf 116556688949272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 7600923351756606799930) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028053) (lf 140746079068220) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 532511) (lf 105564055535656) (lf 1044932977064640562) (lf 532511)) (node (lf 34638576082975) (lf 9298059819944828796958) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153045214564942040) (lf 1135012667670364224) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889492541) (lf 792708305234821128) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8633913991695749628042) (lf 1135017070347386952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7822338331541218279556) (lf 954873077803057192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803303) (lf 1117024657439916144) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8707655914397899292686) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 1044925280483246116) (lf 11208417415)) (node (lf 16107577518) (lf 954863182198259736) (lf 16107577518) (lf 16107577518)) (node (lf 131955221430472) (lf 9150539919346505515054) (lf 131955221430472) (lf 131955221430472)) (node (lf 62129722695729) (lf 950363986388828202) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220741) (lf 3473791) (lf 8707691958588081111082) (lf 1220741)) (node (lf 66524279021593) (lf 918821190502776862) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 8855392020763685584954) (lf 1007709) (lf 1007709)) (node (lf 1117028513516142774) (lf 1153052355081388115) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 9003056044246666379320) (lf 1351717)) (node (lf 105015911309471) (lf 954849990877544478) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 9150666034429723279432) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975708) (lf 9445561702846107680776) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 34637904994347) (lf 113262784921678) (lf 34637904994347) (lf 34637904994347)) (node (lf 40136939708425) (lf 1135023662652096552) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 1004407179635572744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490073) (lf 8781695092272004923406) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13422895236) (lf 3539297) (lf 6494019617145101828134) (lf 13422895236)) (node (lf 12416606357) (lf 900825483422728216) (lf 12416606357) (lf 12416606357)) (node (lf 102762974708232082422267924) (lf 837769594705231926) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177961) (lf 1044957720908464176) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825410069) (lf 113262784528408) (lf 8781713122063677227050) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 9297942726354516951070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 8265042170506912530496) (lf 2056395) (lf 2056395)) (node (lf 141303956299961) (lf 6272631650169745866760) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1035927981061849222) (lf 878307492936286266) (lf 1062977062656868412) (lf 1035927981061849222)) (node (lf 4362575929) (lf 954858784151683112) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 9298167931624653324364) (lf 15638241477) (lf 15638241477)) (node (lf 70927023808609) (lf 8707908112678497615880) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 91276186993368266130636814) (lf 131954482593904) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 7600878309163263246382) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 1004407180038225934) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326247) (lf 7010555462912068419604) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 855765297222090772) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 783713199668314136) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 9297978763947629002798) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091627) (lf 1153044109683851278) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1663115) (lf 3178857) (lf 8560054953404329705510) (lf 1663115)) (node (lf 12416491669) (lf 1080969471201902616) (lf 12416491669) (lf 12416491669)) (node (lf 9002984002601856041108) (lf 8855301946572114755638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952553) (lf 122607492366386) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269787) (lf 131948911812632) (lf 8707664940288851722288) (lf 1269787)) (node (lf 138001528610987) (lf 8264961087021922041886) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 7600977398250670227520) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238745) (lf 7231862342004387381256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112241189) (lf 1080971125435793466) (lf 1099008059235991612) (lf 57727112241189)) (node (lf 70922862534705) (lf 837769590141796392) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547845) (lf 1135019264740130892) (lf 16443547845) (lf 16443547845)) (node (lf 70926889590897) (lf 9445795890026731372552) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 6567806592340562624548) (lf 4630585349)) (node (lf 131403384938639) (lf 105557411561496) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480331) (lf 8265006131814288850990) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574767) (lf 1004407181514620964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911367) (lf 3457393) (lf 882796790993616934) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 112158642372632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 9150593966940080570422) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 122608700391484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86441664369572064459407374) (lf 918841536971112478) (lf 8707746005082144538672) (lf 86441664369572064459407374)) (node (lf 35738356244527) (lf 7600923336363444011038) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 9298113881832055013440) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 6494019600652427411464) (lf 16980599019) (lf 16980599019))) (node (node (lf 57728185999369) (lf 1135012670153392192) (lf 9003074085033454960744) (lf 57728185999369)) (node (lf 1614019) (lf 900825483422728232) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1080980467258097748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250849) (lf 8781397854696597929998) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 9445525689442251440164) (lf 2617319431)) (node (lf 401449) (lf 954858784151683096) (lf 401449) (lf 401449)) (node (lf 13893214409) (lf 9150503890549486485550) (lf 13893214409) (lf 13893214409)) (node (lf 1080995317913600174) (lf 1044957720237375526) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3422724115) (lf 3375485) (lf 8560081977201117233194) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1117024657037197336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 9298023806540972556346) (lf 5973286937) (lf 5973286937)) (node (lf 16980549861) (lf 1153044112905076798) (lf 16980549861) (lf 16980549861))) (node (node (lf 6510092313) (lf 123156241842216) (lf 855785088431390776) (lf 6510092313)) (node (lf 69823216672799) (lf 9150503881753393463326) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 9298077857433082495048) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658288700) (lf 9445525674049088651272) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7315218469) (lf 1008918479804039244) (lf 7315218469) (lf 7315218469)) (node (lf 5302198343) (lf 927853678659469352) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899593) (lf 950349690455752712) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 8560117990604973473806) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899020805) (lf 3473751) (lf 8560145024297365651492) (lf 4899020805)) (node (lf 11289668611578869858322) (lf 100064014286872) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 696403) (lf 9298167915131978907694) (lf 696403) (lf 696403)) (node (lf 13577380161132323209264) (lf 1062965521945559082) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 2080579607) (lf 10939072536) (lf 1044928579018129450) (lf 2080579607)) (node (lf 16711622839) (lf 1116979577059868702) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 9298167921729048674362) (lf 1827037) (lf 1827037)) (node (lf 70926621122617) (lf 6124958618387998687240) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 30239724216359) (lf 878307492667850806) (lf 882809985133166652) (lf 30239724216359)) (node (lf 864796144299262110) (lf 9150666011339979096094) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7315726437) (lf 1135017065716875336) (lf 7315726437) (lf 7315726437)) (node (lf 115457138711704186634747998) (lf 1071931485487333384) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 61026184060943) (lf 116561319805012) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101532535098123534344) (lf 123153758814248) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846282987) (lf 1071979315988381704) (lf 16846282987) (lf 16846282987)) (node (lf 3178785) (lf 9003083042754686468110) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 8707908119275567382548) (lf 1335429)) (node (lf 131403519221927) (lf 900806791724777496) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893197963) (lf 7527109347266800336942) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823949) (lf 1153037513016737812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624500363) (lf 3342697) (lf 792724797909237798) (lf 13624500363)) (node (lf 101167016476820) (lf 927851479636181016) (lf 101167016476820) (lf 101167016476820)) (node (lf 974937) (lf 8855337975369133785142) (lf 974937) (lf 974937)) (node (lf 9445818464107210014896) (lf 116010825252920) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269899) (lf 136350381572120) (lf 8781478938181588418608) (lf 1269899)) (node (lf 1126004372998078634) (lf 819742002056183838) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 9150503900445091135552) (lf 8389369941) (lf 8389369941)) (node (lf 136904835801273) (lf 9445471630853560107016) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174537) (lf 900825489529700416) (lf 1153055653616320572) (lf 31338833174537)) (node (lf 106115691389105) (lf 954863182198259752) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944167) (lf 1008919574685155406) (lf 7449944167) (lf 7449944167)) (node (lf 70926889525313) (lf 6493920524759159963662) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1122437) (lf 3260741) (lf 8560054952304818077732) (lf 1122437)) (node (lf 8781442908838841073806) (lf 116553870016536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738501) (lf 864786794422992942) (lf 14832738501) (lf 14832738501)) (node (lf 110621361578709332567834670) (lf 1062972118612672548) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 783713206178758790) (lf 3277173) (lf 1098969576328626214) (lf 783713206178758790)) (node (lf 135802505339063) (lf 1117005965339246616) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 9298239977124063477814) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316500) (lf 129757338239036) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 999903581552459926) (lf 1080953531370700830) (lf 9445777897618454413360) (lf 999903581552459926)) (node (lf 69823350956087) (lf 9150449838557864919070) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 9298167925027583557696) (lf 1843423) (lf 1843423)) (node (lf 1135045111048913082) (lf 7010528434717234380808) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 90068884532267569981440010) (lf 918844288233209928) (lf 9445804952201567518828) (lf 90068884532267569981440010)) (node (lf 46734412161093) (lf 1008911876090232872) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 9150666047623862812768) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157563659344281824) (lf 8560054940210190172174) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 8560118002699601379364) (lf 9597689991)) (node (lf 925745) (lf 1135002771930857496) (lf 925745) (lf 925745)) (node (lf 16174932169) (lf 8265069182209072152622) (lf 16174932169) (lf 16174932169)) (node (lf 62129856946281) (lf 950356289807319082) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 9445525692740786323498) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 136347898544152) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 9150485882748046737466) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 1071984269629177960) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 878307492130979886) (lf 1098979471933276216) (lf 319523)) (node (lf 106115691405495) (lf 8855364983772758523934) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 927851482857455688) (lf 1925351) (lf 1925351)) (node (lf 141304224768237) (lf 9002812823478508863496) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7315365937) (lf 1135019269370642508) (lf 7315365937) (lf 7315365937)) (node (lf 13490512007) (lf 1117004865827602472) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110461640) (lf 1004396184519131144) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490065) (lf 882783596854083598) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 8707908128071660404772) (lf 40134926082057)) (node (lf 12282388627) (lf 927843783054671896) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1080959576537169966) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 1098994318964588586) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 102265520603160) (lf 1153014971685634090) (lf 12282159251)) (node (lf 1531963) (lf 6862972508620426952734) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 1080966173606936634) (lf 1810587) (lf 1810587)) (node (lf 113643749955258445950943320) (lf 639585917903945736) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88859811120685952352403462) (lf 1008913531129298998) (lf 1098982770468175932) (lf 88859811120685952352403462)) (node (lf 35738356260921) (lf 1116979577463177246) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 8265096220299510841420) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 8707718961494147710984) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34637770743823) (lf 1135030262339436640) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147913) (lf 1135043453861691432) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 1004392886386851854) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 738671706776043540) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 6789149506826970382372) (lf 1335431)) (node (lf 105015105904807) (lf 1008893184392282136) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124504285601153092) (lf 8855274920576303972398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135039063399416036) (lf 1004396186398179364) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3309933) (lf 801731997163995174) (lf 1171471)) (node (lf 134152767963284) (lf 1117002666804314136) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777875) (lf 8855355989767643299894) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 1044957721445335096) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550660251) (lf 10939777048) (lf 1062946276330930224) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 7600896314765679738910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 8265069192104676802624) (lf 16980386013) (lf 16980386013)) (node (lf 9187586568371679461560) (lf 6789149491433807593480) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786647049) (lf 927848738507571264) (lf 9003074061943710777406) (lf 26940786647049)) (node (lf 106115624272048) (lf 1135007169977434152) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040927463) (lf 9298276019115222040654) (lf 16040927463) (lf 16040927463)) (node (lf 70926620958785) (lf 6493992582353198022670) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1220741) (lf 3342663) (lf 9445498667844487168036) (lf 1220741)) (node (lf 1450033) (lf 138546786926616) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339946054) (lf 8265042160611307880494) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192090799) (lf 1153044111160246308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 927837191354310790) (lf 3408249) (lf 8707908129171172032550) (lf 927837191354310790)) (node (lf 135802505322675) (lf 1080980466318344216) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 1135007170112225334) (lf 6510288981) (lf 6510288981)) (node (lf 16712114419) (lf 134155384815676) (lf 16712114419) (lf 16712114419))) (node (node (lf 253977) (lf 1135014319085289502) (lf 9445804919216218685488) (lf 253977)) (node (lf 34638576148527) (lf 8265042151815214858270) (lf 34638576148527) (lf 34638576148527)) (node (lf 12987084341976450695256) (lf 1080969472141819968) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732084797) (lf 9445498652451324379144) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1053944579064422562) (lf 1080973874818842696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 117111747322053) (lf 105561572507688) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820840) (lf 1117015861346893920) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 1157561459784024256) (lf 6789194530728616263694) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 9445561718239270469668) (lf 10134610055)) (node (lf 7583834161) (lf 900819985864507416) (lf 7583834161) (lf 7583834161)) (node (lf 16175079629) (lf 927837189206294574) (lf 16175079629) (lf 16175079629)) (node (lf 62129856913457) (lf 1004403883382341674) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243039678253408260) (lf 3383707) (lf 828755793951522858) (lf 1243039678253408260)) (node (lf 35737953443865) (lf 837756396002148382) (lf 35737953443865) (lf 35737953443865)) (node (lf 1117015867454554312) (lf 9150503897146556252218) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368227) (lf 954870335063883822) (lf 9445588750832151019576) (lf 1368227)) (node (lf 106115691372703) (lf 8265096195010743402526) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 9150593976835685220424) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 8707691939896383438856) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351139265865973796) (lf 1080977173353726030) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 8486430125394151096454) (lf 113258154016808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 74772361216008) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 1098956382189092878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109960357789828) (lf 3473761) (lf 9003074047650059616292) (lf 109960357789828)) (node (lf 133603213631667) (lf 1116994970222805016) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 7084387493895012302902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 116010288382000) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13745439023113) (lf 109962102112280) (lf 8707908131370195288106) (lf 13745439023113)) (node (lf 33539064487963) (lf 8264925058224903012382) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728715) (lf 7527172407557188288576) (lf 1728715) (lf 1728715)) (node (lf 113643749955258445145505848) (lf 666607515668217864) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 819750800901554310) (lf 1135014320695902262) (lf 1071964470836232252) (lf 819750800901554310)) (node (lf 4362592313) (lf 864786790262095912) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 954875279644983372) (lf 6778560549) (lf 6778560549)) (node (lf 70927023841377) (lf 8781532959386884407304) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 61027123585063) (lf 1117024659922944112) (lf 61027123585063) (lf 61027123585063)) (node (lf 15638143177) (lf 7084369475098456277038) (lf 15638143177) (lf 15638143177)) (node (lf 8389501035) (lf 1004403881503293454) (lf 8389501035) (lf 8389501035)) (node (lf 3211559) (lf 765693304540315668) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3162431) (lf 8707610890496253411364) (lf 1597579)) (node (lf 131404458746027) (lf 86869874556952) (lf 131404458746027) (lf 131404458746027)) (node (lf 1495254456089550916) (lf 7379562416274619760686) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 1135039063399366860) (lf 90165524004900) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 43433863667727) (lf 3285391) (lf 7010591501604692099110) (lf 43433863667727)) (node (lf 34638441930791) (lf 1008918473160097816) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 8855364996966898057270) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 1071979319209607224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1810581) (lf 878301993499017246) (lf 7231979457584931782704) (lf 1810581)) (node (lf 8389140541) (lf 9297996769550045495326) (lf 8389140541) (lf 8389140541)) (node (lf 1810645) (lf 927847084810944576) (lf 1810645) (lf 1810645)) (node (lf 8523849851) (lf 8707610875103090622472) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727112224777) (lf 1008913531800387648) (lf 9003056050843736145988) (lf 57727112224777)) (node (lf 140750441873584) (lf 954865381221548072) (lf 140750441873584) (lf 140750441873584)) (node (lf 16577847527) (lf 9298167936022699835476) (lf 16577847527) (lf 16577847527)) (node (lf 141304224751809) (lf 8707601871202370748430) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 8560081973902582349860) (lf 13221666949)) (node (lf 7583703087) (lf 864786790262095896) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 900815591442022446) (lf 13893197967) (lf 13893197967)) (node (lf 131407411798191) (lf 1004403883113906214) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 401423) (lf 3506553) (lf 6789194546121779052586) (lf 401423)) (node (lf 9076653869361651925158) (lf 1080987063388209176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 7822284280641524072506) (lf 6510288969) (lf 6510288969)) (node (lf 16980582645) (lf 140752454680636) (lf 16980582645) (lf 16980582645))) (node (node (lf 794655) (lf 107215269134376) (lf 1062947375842558002) (lf 794655)) (node (lf 69823216705583) (lf 900806795349000222) (lf 69823216705583) (lf 69823216705583)) (node (lf 843877) (lf 7822338331533634011208) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 7231916385199915925512) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3288686629) (lf 109964250038344) (lf 3288686629) (lf 3288686629)) (node (lf 8412634141899923931268) (lf 1008916274136809512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 1135039055949430896) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326211) (lf 9002803819577788989454) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 1062939679261163556) (lf 13356032135)) (node (lf 131954281685166) (lf 1008906378532012056) (lf 131954281685166) (lf 131954281685166)) (node (lf 131956429406412) (lf 9298113871936450363438) (lf 131956429406412) (lf 131956429406412)) (node (lf 70926084186161) (lf 1004407181917274154) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295408773) (lf 3506559) (lf 9002839863767970807850) (lf 14295408773)) (node (lf 11511056563710617518104) (lf 927828389891735582) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 680011) (lf 9150539925943575281722) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 1153052361456877678) (lf 2039929) (lf 2039929))) (node (node (lf 10773348921001831055364) (lf 1135002774548742190) (lf 8781713129760258621496) (lf 10773348921001831055364)) (node (lf 105015911243935) (lf 8855446048566051340318) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990819) (lf 9298239987019668127816) (lf 1990819) (lf 1990819)) (node (lf 1153060609606910172) (lf 855758700152324104) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 26941189349391) (lf 1008922877850550356) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 116556688949288) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1044957718224109576) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 9445777878926756741134) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2885804043) (lf 3162467) (lf 6567806593440074252326) (lf 2885804043)) (node (lf 16443187379) (lf 918839882200645656) (lf 16443187379) (lf 16443187379)) (node (lf 134704470204565) (lf 7379562420672666271798) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 1062965522348212272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31337759285257) (lf 116559171977240) (lf 9003074050948594499626) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 783713205037154334) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 8855337980866691924032) (lf 1663131) (lf 1663131)) (node (lf 136905775456441) (lf 6493992579054663139336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486322024707295297670) (lf 900827140340645946) (lf 1071984262045827132) (lf 8486322024707295297670)) (node (lf 70922862567481) (lf 1008901980485435432) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638241445) (lf 1008918475173527628) (lf 15638241445) (lf 15638241445)) (node (lf 70927023808577) (lf 8781695088973470040072) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 91277957943850287122169870) (lf 1135043458626453624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 7822239238048180518958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389533805) (lf 1044957718626762766) (lf 8389533805) (lf 8389533805)) (node (lf 3162411) (lf 8707655917696434176020) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 1044916484390223892) (lf 1106053)) (node (lf 131403519221931) (lf 819741997224149016) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 819750798149206062) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 950352989795991572) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403045515) (lf 3211625) (lf 8707628905994274553894) (lf 10403045515)) (node (lf 16443187365) (lf 1116998268757737496) (lf 16443187365) (lf 16443187365)) (node (lf 9003002017000365523092) (lf 9150449851752004452406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314353) (lf 1062965522482430002) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3959676955) (lf 131952334995480) (lf 828759092486406192) (lf 3959676955)) (node (lf 102816351084699) (lf 8855256897381701435422) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 7822338327135587500096) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 8560027915313891016712) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31339370061863) (lf 1116999922454822970) (lf 1153051255569743932) (lf 31339370061863)) (node (lf 8657575993) (lf 864791188308672552) (lf 8657575993) (lf 8657575993)) (node (lf 16443547813) (lf 8855392031758801862734) (lf 16443547813) (lf 16443547813)) (node (lf 70926889590881) (lf 9445804897225986129928) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 6789167521225479897124) (lf 2483200005)) (node (lf 131404458745999) (lf 109955994943512) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679557) (lf 8855301942174068244526) (lf 1679557) (lf 1679557)) (node (lf 62129856700463) (lf 1044951123033391140) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113810124955783) (lf 3482023) (lf 1044926379994873894) (lf 113810124955783)) (node (lf 105015777091763) (lf 954876376337989656) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 9298167919530025418806) (lf 2023647) (lf 2023647)) (node (lf 68727597867093) (lf 127557509644348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014032031887) (lf 927848736225869854) (lf 9445615768031868780592) (lf 105014032031887)) (node (lf 35738356244511) (lf 7822284265248361283614) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 954868682575216704) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 6567806576947399835656) (lf 16980598971) (lf 16980598971))) (node (node (lf 1400875) (lf 1135014321366990912) (lf 9445795942803289505896) (lf 1400875)) (node (lf 1630403) (lf 918839882200645672) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 9298276022413756923988) (lf 1908841) (lf 1908841)) (node (lf 141303956250817) (lf 6494019603950962294798) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 7010564478907416199204) (lf 2617368583)) (node (lf 7583703081) (lf 1008901980485435416) (lf 7583703081) (lf 7583703081)) (node (lf 15101190349) (lf 9298077843139431333934) (lf 15101190349) (lf 15101190349)) (node (lf 1080995317645164718) (lf 1062965521677123622) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 3391869) (lf 8707655929791062081578) (lf 10134659219)) (node (lf 1515577) (lf 1135039055815114776) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 864793391492759610) (lf 8120901657) (lf 8120901657)) (node (lf 16980549845) (lf 1062965523690389572) (lf 16980549845) (lf 16980549845))) (node (node (lf 794689) (lf 123158389325864) (lf 1044936275599523896) (lf 794689)) (node (lf 69823216607263) (lf 9298077834343338311710) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 8855365006862502707272) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672121417788) (lf 801715504489578504) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7315365931) (lf 1080976073842098252) (lf 7315365931) (lf 7315365931)) (node (lf 98531217785703672605851654) (lf 954875276826345512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 1004392885984198664) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293449) (lf 8707691943194918322190) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 8707718976887310499876) (lf 2751668233)) (node (lf 11289920815357227327522) (lf 864793387331960856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1745107) (lf 1008901982499110958) (lf 1745107) (lf 1745107)) (node (lf 13577380161132188991536) (lf 1062972119015325738) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 3691192343) (lf 13086556184) (lf 1062942977796046890) (lf 3691192343)) (node (lf 136902151184567) (lf 1134993975837786142) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 1008908579568877626) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 6272532570977943535624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952419553314) (lf 918841538581725238) (lf 1044939574134423612) (lf 88859811120685952419553314)) (node (lf 864796144030826654) (lf 9298239963929923944478) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852597349) (lf 7822347340931912024140) (lf 7852597349) (lf 7852597349)) (node (lf 115457138711704186634616894) (lf 1098953083654209544) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34637770743847) (lf 1080987066810892384) (lf 34637770743847) (lf 34637770743847)) (node (lf 12101532535098123517960) (lf 1117024657037197352) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 1152996279988150280) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 9445831922122285285390) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 9445795896623801139220) (lf 1597573)) (node (lf 105015240155279) (lf 918821190502694936) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634004080183119200394) (lf 7600896323561772761134) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 950350791846445092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1679499) (lf 3457387) (lf 8560081975002093977638) (lf 1679499)) (node (lf 134152768077988) (lf 954873077803057176) (lf 134152768077988) (lf 134152768077988)) (node (lf 974919) (lf 900819989488533558) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 122607895019576) (lf 7852679219) (lf 7852679219))) (node (node (lf 1532059) (lf 136352529055768) (lf 855780690384879664) (lf 1532059)) (node (lf 1126004372998078618) (lf 7084387480700872769566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 9298077853035035983936) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360920) (lf 6272640657369000624136) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57728185999399) (lf 900827140743299136) (lf 8707746012778725933118) (lf 57728185999399)) (node (lf 141300197744825) (lf 1008906378532012072) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 9150666037728258162766) (lf 7047274535) (lf 7047274535)) (node (lf 70926889394241) (lf 666610814203101198) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8707628904894762926116) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 123151745089560) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480325) (lf 7527172397661583638574) (lf 15906480325) (lf 15906480325)) (node (lf 110620845065368920025317422) (lf 1071979317867429924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927828394254614662) (lf 3309941) (lf 1153012772662378534) (lf 927828394254614662)) (node (lf 101717107859607) (lf 1135020364117164056) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1080963974583681078) (lf 2023575) (lf 2023575)) (node (lf 13724936101522781798484) (lf 130856044576828) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 999903581552459918) (lf 1080971123556745246) (lf 8781713125362212110384) (lf 999903581552459918)) (node (lf 35738356146207) (lf 9298023791147809767454) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 1008911878103760960) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701))) (node (node (lf 102816082649227) (lf 927851487487967304) (lf 9445831973799331790956) (lf 102816082649227)) (node (lf 97926681079912863791333380) (lf 1080969471201902632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 9298240000213807661152) (lf 62129453998121) (lf 62129453998121)) (node (lf 1157563659344281792) (lf 8707628892800135020558) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 8707691955289546227748) (lf 10134560903)) (node (lf 4362477609) (lf 95665967710232) (lf 4362477609) (lf 4362477609)) (node (lf 16175079631) (lf 8855364992568851546158) (lf 16175079631) (lf 16175079631)) (node (lf 70926084202605) (lf 1004399485335765034) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1220629) (lf 3506557) (lf 6789203553321033809962) (lf 1220629)) (node (lf 31339772715033) (lf 138546921832472) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 900822188511789114) (lf 15101272265) (lf 15101272265)) (node (lf 8121147447) (lf 1153049062921994344) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 900827139535339566) (lf 1153022668267028536) (lf 352291)) (node (lf 106115691405487) (lf 9150512888952648220702) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990887) (lf 8855392028460266979400) (lf 1990887) (lf 1990887)) (node (lf 139105067245805) (lf 828737102253850632) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7315365925) (lf 112163273293900) (lf 7315365925) (lf 7315365925)) (node (lf 15503843527) (lf 112158642372648) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 950356287525617672) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522833) (lf 1044913185855340558) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 8781695104366632828964) (lf 79791760605869319544422404)) (node (lf 16308953267) (lf 954865381221548056) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 9298276001523035996206) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 1153037514493132842) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546503) (lf 107214866432024) (lf 8560145027595900534826) (lf 10671546503)) (node (lf 34638710399027) (lf 7084333437505344225310) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827019) (lf 9298276008120105762874) (lf 1827019) (lf 1827019)) (node (lf 113643749955258445950943288) (lf 8559928836122088685576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 100617059360903) (lf 1080963977066709046) (lf 1153025966801928252) (lf 100617059360903)) (node (lf 4362592317) (lf 1134993975972691998) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 8855392030659290234956) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 9002866866674037407752) (lf 2105473) (lf 2105473))) (node (node (lf 61027123585067) (lf 1135030264486920288) (lf 61027123585067) (lf 61027123585067)) (node (lf 15638012101) (lf 136347898544168) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 1004393985898496014) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 747678906030800916) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 747687702123823140) (lf 1597575)) (node (lf 96218744414351) (lf 1080950779503951896) (lf 96218744414351) (lf 96218744414351)) (node (lf 1495245658989871172) (lf 9150422825756193669166) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1080994218402152652) (lf 950356289404665892) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3154370575) (lf 3162479) (lf 8560090982201348735014) (lf 3154370575)) (node (lf 1499191) (lf 1135017065582231576) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 9150503894947532996662) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 1062965522885083192) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 13087260696) (lf 1071953475719888944) (lf 12550627475)) (node (lf 4362575931) (lf 7822257243650597011486) (lf 4362575931) (lf 4362575931)) (node (lf 1843421) (lf 8855365002464456196160) (lf 1843421) (lf 1843421)) (node (lf 9445854497302006923448) (lf 747672308961034248) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727649128485) (lf 954868685058244672) (lf 9445795919713545322558) (lf 57727649128485)) (node (lf 1153027620231119024) (lf 100064014286888) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577798375) (lf 1135020364251758670) (lf 16577798375) (lf 16577798375)) (node (lf 70926084087873) (lf 6789140487533087719438) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1351813) (lf 3375433) (lf 6789194542823244169252) (lf 1351813)) (node (lf 3288719401) (lf 8456044568) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423038629232654) (lf 8855337970971087274030) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192058063) (lf 950352991003951142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 8781695105466144456742) (lf 7600842271574514024582)) (node (lf 105015642742935) (lf 1117009263874179096) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 7379562422871689527354) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 140746078969916) (lf 16980549875) (lf 16980549875))) (node (node (lf 4362330137) (lf 107212987940894) (lf 8560118010396182773810) (lf 4362330137)) (node (lf 34638576148511) (lf 8855337962174994251806) (lf 34638576148511) (lf 34638576148511)) (node (lf 17248821469) (lf 9298276011418640646208) (lf 17248821469) (lf 17248821469)) (node (lf 70926889558125) (lf 6567833598545164107784) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1053937981793255562) (lf 1117002671837872200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117111478853765) (lf 918844280247222312) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 1135030259856408672) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3252619) (lf 792711603769704462) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 855774093315112996) (lf 11208351879)) (node (lf 132504104607919) (lf 918834384642424856) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079625) (lf 8265096203806836424750) (lf 16175079625) (lf 16175079625)) (node (lf 70926084202545) (lf 116009885728810) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1220755) (lf 3408255) (lf 7010591503803715354666) (lf 1220755)) (node (lf 66524816023593) (lf 864777994169024542) (lf 66524816023593) (lf 66524816023593)) (node (lf 778333) (lf 918836587021303866) (lf 778333) (lf 778333)) (node (lf 16712130743) (lf 1153051261139943532) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400995) (lf 1008913530592428078) (lf 8707746009480191049784) (lf 1400995)) (node (lf 106115691307167) (lf 8855392005370522796062) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925315) (lf 9298167929425630068808) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 8781478916191355863048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1433647) (lf 1117005970372755534) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 1080980466318344232) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 116007604027400) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 1152999578522845198) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109960357789828) (lf 3490145) (lf 9445795905419894161444) (lf 109960357789828)) (node (lf 8929061901273685835922) (lf 1135009369000722456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 8264979114614571089974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194289) (lf 122607358148656) (lf 16175194289) (lf 16175194289))) (node (node (lf 3825410071) (lf 109964249595928) (lf 9003056036550084984874) (lf 3825410071)) (node (lf 34638576115755) (lf 8855220868584682405918) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 7600959383852160712768) (lf 2056403) (lf 2056403)) (node (lf 113643749955257345633878072) (lf 8707529810309797806088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1035927981531652258) (lf 107214598553654) (lf 1098986069003108412) (lf 1035927981531652258)) (node (lf 4362592305) (lf 900815587817930792) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 8855446073854818779212) (lf 15906709733) (lf 15906709733)) (node (lf 70927023841345) (lf 9002893888271801679880) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 61026049777679) (lf 1117024662070427760) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270217) (lf 7379517380278345973806) (lf 14564270217) (lf 14564270217)) (node (lf 7315742797) (lf 116008006680590) (lf 7315742797) (lf 7315742797)) (node (lf 3227943) (lf 8707628896098669903892) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597587) (lf 3244351) (lf 8781397866791225835556) (lf 1597587)) (node (lf 131403384971407) (lf 95660598951960) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480331) (lf 7527136368864564609070) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 116009483075620) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 3342703) (lf 8560118003799113007142) (lf 96217938911371)) (node (lf 34638307680295) (lf 1080976068271767576) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 8855392018564662329398) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 1153044112502423608) (lf 2007157) (lf 2007157))) (node (node (lf 14765211796) (lf 878304192522305566) (lf 8707718983484380266544) (lf 14765211796)) (node (lf 1423205656265465914) (lf 837756400565698590) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16980353229) (lf 8265096213702441074752) (lf 16980353229) (lf 16980353229)) (node (lf 8389615675) (lf 8781397851398063046664) (lf 8389615675) (lf 8389615675))) (node (node (lf 31339370061833) (lf 1080969474624847936) (lf 9445777908613570691140) (lf 31339370061833)) (node (lf 1597507) (lf 1008908577555300392) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1008922873220038740) (lf 16040911015) (lf 16040911015)) (node (lf 141304224686305) (lf 9445471634152094990350) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 8707655926492527198244) (lf 13221798021)) (node (lf 3288719401) (lf 900815587817930776) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 7822338317239982850094) (lf 13893165199) (lf 13893165199)) (node (lf 131407143362735) (lf 116009617293350) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 401417) (lf 3539321) (lf 792726996932493354) (lf 401417)) (node (lf 9076653869361651925142) (lf 1117015860944044056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 8265006138411358617658) (lf 8120967257) (lf 8120967257)) (node (lf 16712114405) (lf 1044957721847988286) (lf 16712114405) (lf 16712114405))) (node (node (lf 6510092319) (lf 109962102112296) (lf 1153019369732145202) (lf 6510092319)) (node (lf 69823216705567) (lf 7822338308443889827870) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 8265060189303468556360) (lf 942183) (lf 942183)) (node (lf 68727329235005) (lf 8560081958509419560968) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4094042155) (lf 927853686511222860) (lf 4094042155) (lf 4094042155)) (node (lf 8412670170696942895236) (lf 1117002666804314152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 1135043453995942008) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 801718803024461838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 1071946878650122276) (lf 7305658333200028598407)) (node (lf 131954281685166) (lf 1080963973643681816) (lf 131954281685166) (lf 131954281685166)) (node (lf 131956429406408) (lf 954858786970566702) (lf 131956429406408) (lf 131956429406408)) (node (lf 70926084153393) (lf 950367284923760682) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1745045) (lf 3539327) (lf 9445561721537805353002) (lf 1745045)) (node (lf 11511308769138242404392) (lf 954849988058611742) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007691) (lf 954865384040333370) (lf 1007691) (lf 1007691)) (node (lf 70926621139049) (lf 1153055659186454644) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 15369281669) (lf 1135014320159031342) (lf 9003074058645175894072) (lf 15369281669)) (node (lf 105015642808479) (lf 9150593953745941037086) (lf 105015642808479) (lf 105015642808479)) (node (lf 1597603) (lf 1080973870188331080) (lf 1597603) (lf 1597603)) (node (lf 1139548161054703836) (lf 882780298319200264) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 61026184060971) (lf 1080980471888609364) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259970569) (lf 1080987063388209192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 1062965519663857672) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 8781713106670514438158) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171595) (lf 3195235) (lf 6789167522324991524902) (lf 1171595)) (node (lf 12013838485) (lf 927847081589604376) (lf 12013838485) (lf 12013838485)) (node (lf 9003002018649834406084) (lf 7527136373262611120182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952557) (lf 1062972119417978928) (lf 17248952557) (lf 17248952557))) (node (node (lf 3825410057) (lf 116561319460888) (lf 9445795908718429044778) (lf 3825410057)) (node (lf 105015911276715) (lf 6863008537417445982238) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 9150485886046581620800) (lf 2056347) (lf 2056347)) (node (lf 141303956283625) (lf 6789140484234552836104) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26940786663461) (lf 918841538850160698) (lf 1099005860212703292) (lf 26940786663461)) (node (lf 4362575921) (lf 1116988373152940072) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 9150666036628746534988) (lf 16443613413) (lf 16443613413)) (node (lf 70927023743073) (lf 9445777875628221857800) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 91277957943850287122137102) (lf 136352529105016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 8264961095818015064110) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1062965520066510862) (lf 7584194637) (lf 7584194637)) (node (lf 3195179) (lf 828743699323617300) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p39761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4a906d20d0522161c14653058a1a2152981c8c911690af610082bb857612bc15e48558e3a1b3423284b90d4e2152968d2d10dd94c0627584ed061d4bfe23286a708f14bf63638482a4ff14c493f52fb888202ca42ac47910aa216c4648879116a235c46786ed0eca19343a052f9a39622d297bc6cd24dd48162339204902f232440b52f588ca0eb423a52f38e3a4a42978c02d0125203e46a880ea5df148c08792c325db0a2408f52eb821e48f2974d29b11654b9e1e2885f91aa217c249520388ce480a412c82710494b96067811ea5c7236c427c8a7109d4b86363851b0eb54b7e3d192dd8a2a14ea96dc4c30b561bd213ad1d904e94a96294834725494b661a68394a5af0424951528f88d6140213ac359061e0c4413a928ea5ab027c01052cd8b764b34969c7230eb54a2e29684d125154b4624783e4a59f1b5c38952cd8b8215843abc6050e4a1d5a965c53106a246e2924c46724914b2627f875a902322e440847d991721f62369c6d50da61582963c0d900414b1629192c38e4e1d6a960c8d304aa23549605271a4e2234a960c82307154afe2bb85cc890b119c24252bd83e2445a23fc46709050ed61da847ea577119c23f487790f221da95cc5dd0cd2482a95bc0ef00f70f34258407980f2001c03d52b58a2a1d6a388c5950aee1c42959c61f0cc94ac635a86bf0ac14abe135830aa55b1c7c18c8744a5570ba41cc52a98a461d72953c26b061d4a963128768a54714c41aa80f102594836906828ca543134c2e38716a4f749ec42a52878a5a1344943529f8bc606da94ec86f25372354469529984d60afa94bc7270a3e183c3ae52958a521b441968766a5270e6c3818394a52314a436883450ecd4a3e0d88560a51b01c41fe52758a5a49d2945c5170a754a2646488c6a50f145c3d4853aa50b0f9c941c8552503232441c48579172215a93fc35b01e246e2937c5290e3a1ddc937876724fb231c93dc8c911ad49e642a88c90fad49d62689274a393472446352778d661ae42b047e390f21f8a93ac5150f3614ea939c87710f222f2938c8d5104549be3bb926d8e3a1d12935c6c1099a1c4a934c4cb0a3a12023f9c519076a120230ec083043218723e2c7f311821f122d0c5a30b4212c2933c5e90c8549962b386e30b6911f60aa85a308f9498e2ac854d00a205e23edc8790fb549862bb85caa41715dc30b48b182ae482a0aec7630ca618b20a5c14b02b91fde3fb87631162226c316525f806a0082929c59b24a549760458500a403020c900471982b21c6292dc007012549662cf866d0c85495e2bf875aa4ab134c258525380ae05f2928c67d0aee166c2e5524f8416166c914524d80aa12c2925c6750722097a924c511090549160449244a48f148c3ad482f90da20ba922c205036d490e91287e6a48309ec08f523f884a10c4280523d8a46047a91dc7631a75108e21185008fa7020c3e95239874211cc1d8523782b215342aa817d002609da38cc011003205f42a782768e2319a42e6447d80ba05ea01ec03d08f90466388849b0e31045e08c8117004148d628f875a915f1554321480d822e0c3a3eec5830c291f0e2f5850087830e9421783c087670e842b8847307651eee460880c8d5f1f0c3ee40d38d5e034c3dd88ae8eb31d642758760a46701642585231874a0f02917c05d096148b62ca85caa45720b4456c89d115948a602b8178a44f05d40bb80110a9a06ea912c8c10fe51ede3db87f6a447177c2f08500a443177432147ff91861ffa904c1530402487c0b085430a8a482290fc007001205e42a681b6a43b043c187521b82a6058290cc587242f054c9065215841e0972909c3a5007e16241de5211874a00fc2c483be8fa7178c0dc4485899a12123ddc7bb0fa5483e0a9857d241b00dc0b047fd91821ff2905c083037148260bc8011036d481e24e82c2a40b132c901c51d0905480610181b2a3ff054c01f858902c11fae45887eaa3fb17b404681b891031edc44085408c3b17a40db46198c32151430e47df829e011c0f48168816b23543ef40b38166004405a51fb85ae0b3416c8a20a3f30b4416d8a52a3e71b8c8f951f7808a163c0b451f597d22f9c3538bd6a3e7196439b8db8a3e3125c24a810d23df023428051eb8d2e15e43644f59a3d63d6c3718f58a3d71bac3738f88907b02242f181ba8f8347ac56c8b390b5a2cda3dfc8bb117a1efc3e0883d0fb60f942488102a3db229c41e51eba3d62b942d58ae2a3d716bc2d88b648ba71a142e8c5d30a8617428f4c68b04bd479e12a8241149147962968467099212c28f1c18b02fe3c1a8f0c52d09a21e9429d51df821204aa8eec2ff04ee15540dd51db8bd606da8ecc72b0e5215828ebc113004111f61d2847d0b0a0f028eac3a5084e162406f83c0a3a3075c04b91d0a3a7179c2f28500a3a3281404d8a10a39f042c0868020a39b21c48e5c8c910a947264648870a38f100420b440d881a110a8e2c7270ebd470e7888f39031e3cfa323c5e903751916323854d0c890c360d981b7021e17ac2f6850086170c3427f830aa38303ac0888132a37f08940be51bd8af217228ddc6090c2215828dcc115025946d626382d30de1135e26b8b2d1a5604e454344d7a36a2d7c09b8abe8913119424484d708f146de084812ca36b051409f8a18a367141c29284c10a6946c604080850a01) (ReplayFast.packedGroup 6 0xe41de53c590b61d0241ac52901ce1b4441a88dd0ec94e969d288daa78710d49718764a783029c8ef53bf80fe024a9dec0f123bd4eee20d84df0e814ee603083fca767043c39393b2a76f013403953b58f0a1c749d5c6cd275501ee02a807aa7671d743ad85010afe178430b53b18856024a9d7c6250ed14eb638e93ab8c461d9236cc6d904de1a729d4c4df0ec9124e8d8809287cb124c8f683e4a74f1cac92253a5909e10e29d1c71d0d9a1d929d0d29125d246d29cfc02f00e54e762bc91bd2507153c364426d87ce4a0c23a40ed81da09b29cdc02d01260044039533985a64ce29ccd31b272f4d243ad5395878a10da9c9c03307754e462bf86149173101c28040f381e622e28e6d1cd08e94e3e410841aa71b4b8c21a538b882a4e264228858a70f10ec9718768a70b11dc8e588710a49138e27188dca707037c364538181d600829bfc6cd26fb1c743b3537b825604541b053798bf6198a8dfd1bf07f94cde43088d90ed909b613680cca64f16141de53178d9e12ec23286a70a1a46d445988b510be472c1ed8474a60b14143c386a70a4a473423c52cd890e484c14a52b78e421d9a925c57b077947e68fc86eca3ef16ac1f351e390c6478c8fb83ab0d3e121a913c787243f1a9c8da51f9891e0f828fbc5ab0f221bda8f1c83b10c616ac3c883e1091e1bd28eec4010869475613582baa37f12ac38a48d5909210d2464c62506861daa461c6d70e29230602984b0917303b401048b78f324b32455c779264d21563bc88548f7f13143df430d82ae0c32453c4b7266d227e3689316913b1de4982415d8b1a057244bc03723a9224e0ac91dc911f14c495b488d82ae489a441c211249521fe16b91f890f306248f14827832247da29ac157243d099e0aa91be82a30544133426982a209a2132c15104c905a60a6816882db05340b64167829a059a0d6c14f03590ebe1d083ae87630e841d8447b88ca11ea21bc527086d11e6232847888eb119423a45258a4a14d23b3c5290ecd049629581248ed314a43b447658a521d923b6c5290ed910ee293843a886b149c21a44398a4e10e240cc8271031138e43c84e2906b21e441a47cd90f21f32432c8c310c920ae461882a9037230c40d47e991861fa243ec8c31125176e45385da908b229c4224805914e20123e5c8a70f95218645c886090c722e445b469191921a42420c8c910c52086464884090072324401481591aa20523dec8210f7921b6410889e90d720844464831904220c21e3c86d078d1f1e43687c69027227440947d1913a1f422a0c8c10a8121a64608896903b230440e469191561a422edc88f0bb5150643e854090cf220c2a0486590fe1502271c86b09c5218e43484e289272194249486190c6124a41ac867092520ce4308492878f20cc1e347bd906a0f1a002c7bd000914662c7816b829a05aa1dac4cb0a320ed23b5c5290ed546d636791b4a4d3119c93452df8a5a4b7a1d9c0290765494e0aa9252a48b055c922522982aa48a230ec1570c39477e29891de907b055c41e51db82ae476a206c52f0819191e0ab864687730e941dc43bf874a0efa34ec46b0d39033623680cc82f705540bd417d82aa05f20d9c157036505e60aa817882ef05540bb417582aa05d2243c467090d12062338480881f0ea420743bb874a0eea1dec3a507790f561d383d48377055c0dd41b582ae06d20dcc157037106de0ab81b6888714bc221427782b209da098c531026104ae298812a825b14c4096530f86b64c3a3e9c1570fa5493e0aa924ea3fb055c8fe51c18a6247029bbc5170a7714b4267853aa6eb14b4268853aa6e701340388009015d4dc608480f106be04ce2988132a59b148c35e92cd023146de29891b68907133424145c58a46134c35e871302321d6c36a85c52691120e28e846701be120a9b7c4eb023d4db61d683e289071b04241536b822a0d74097c531025d4da63cc85230d7a4c6c3ad876126914d9e97486f0a6cb00b403853638af21b249b0c54f0b954bf628e846701be4bf23b0c60b0d8a1d829afc52f079212c29aec191202d4d6e1f684b0a6b3094c3325357919e211e43c884690b7216c4675281878a471c1f1928110814d562be85cca6a70594857535185a21b3c378534f918e1d129a6c6bd0e254d2e2d886f4a6931c943918560a68f13b49a2c4ff0ebd20ee45c883aa687182c3028560a68314b428a879f0a754cfe37a88b311a7235429488d30ecd4b7629692dca67b1c8429483390da21d9a99dc2d126731b3c37a53378b6201ac1d683e6a66b212441b447788ca11da999c52d0a754cc60358f44a65f0eb48cf4809914e20240ff532d82a60a3a995c3ad07c10586147816105211ee6002886d0f71058601d8160a63f1bd4311931f1175216e43c885a8f9f209c3e74f1f9efa3c2c0c28f1e9093235442453298e4e1af43ad53278a521b34993529f82ae4a7a98bc343262d4c9e31286650ed64c9694d88a0876b119c1da47f388ce1fca991c5b1098601ac990c3c507c94c7e33288a5914e229298ec49d095e1c4a98dc6d50b761c3a98cc6c50ebd46e629891b8a387423c0d291c2a62f0594152531591b64c4e4538808a6071bc4463d303118d4c4697c86f0a58f035c92f40e181c24b1a987c53101e20454099530d895a12ac15f530b8f42095c1cb5309880a1402983c2950552)) (q (ReplayFast.packedGroup 6 0x15ec01983bea37f134c8df5407896e501aa93c5770afe1c3aa92c4bd2a47142429253af8e424ebaa90c0f106aa04c29eec6232a3e1d94246848f0a4a4f7421a551f91b623744278877086a122c292547da8fa36c2a8ec13d140d535e36694d6aa37081c0db5519aa2e413480d818d1e0d545ea8b818103323c6aa8bcf530306427aa8ac94711cf050c4735513914a21d2a77c5810b0a1d62788cf11032e062c0d18ef89e2353bc0ce81851e2153bea778efcaa235444872905b037a444aa88d511037e07248165511a07a070c86250978bd2509a7a4c3d7075d3c4e7a4819d030a3c4a7a4d09703063d22a87c2952a1b032413b504781f201ba812d04705e24092a85c5830eb15426853901b03864212a83d0f9038641c2a82c185031640e2a81c66924c154064f585ab136553fe215845ca077430481d81c3221d53f6a7e94ff20ce073482b54ff8392072c8b454fda076447c0e7910ea9f7160c90d54f9a9f20bdc17790e4a9f3459c17990eea9ef08640bb546fa8de52d60a194b4a9eb50ec2e554f382a6055c81a54ed835253b2a78c2070bd206d2a77c191202553b611b902284cf167c13354eb8a22132499954e98b2e1b6a23dca6508f54e9e08a830f06164e9c09752b78d9a4adaa73c5070a49539605380a10041538e220868ca9c3147495d538fa71e21c2a6fc51d292d10562878414a9bb137c21a53d1826213f42568442882b1c742fd84c90a224ccc3b78401276a235c4109289082a4f443a054db8802188c20d94030ec950d6a1a830ea5ab52cca6591b7021204bc06e80ef25a9536627584ed0621535e37892e90ec9535622f845d0fe7132c3f954d38a9a1722a68c34327194fe601a93f8a71b18ac1e28401271a1db2a67cf2501f23fc2a66c23b035242fa8ebd4b3026204bc07791d6a99714748db94b302121274077812f090201fc01c8020a9931c7c3a254c780fe02c2a62c14b0b6e21ac3f854c38212148408f54c186a20e6aa5fc72111a552f6291944d0eb552ee1a88115061d52e608a812ea96f127425683fca96b04f450454b3822203ac09654b18eea2b32a57c351025d52b629194ab8212047aa54c44108b9529e2008438a94b2b0c3bc8abca9471dec50e538181de4e02a50c4b909862a3a6c4cd890c4e317a973c52725cd0f9629383c507c9527e38f85fb0e8d5276055812ea9371c749d054998aaa185aa4bc10f023d501e28583ad280d52563679452a92718043a35491893a4cca679d49119e61dec67254918ee21e1c6735337a66e339aa47c1bd03960724873548d8386071488a548ba91652341a3833d15fd5236575833f17e5522ea448339068a2bb2a44c341066a0d0c58f5469958604d45b15337866e2d8a1eec4bf29110f6623283d910a621748e5885f0d5e22d408183dd0de51226367946888f71b4453043db878a4cda1ecc465091211ec1ed81030faa1abc42f88bf07b10f6e1ed83df10be22cc379529da53a1492a44c4b9098e2acaa43c50b08f10fa61fa83e9096152162cc85970961520e55b84c11b35520655e947f826a2d72a34c6cd28d22c32a3ecac902722da2a1dc579287551ee3c88b68a8f3070c0e490cca8ef141446954758c1e024aa39c6d111a7234c292547194ba04d4582546f963204d4538546d9db21cf4770546b875a11da42dc85b24d9463e30083ad231d51a609a8a64a8cf04d455d53678e3a4d9c3b354658d9a1b3c650546390ee1492939c6f124e61492532c6cd0d9e2992a30d45f143204f455f545f828604d45af545d8ef631941a18ca6a8b70c3c8ed830aa8b32b04a2bc13516c150161d69404a8ab04d45b5545389725146353850d2799513e0348102a89b13fc08f536f89fe4dba934d2e926790ede1db80dd24d1455616d833d22a9512e3628758a8930b9c36b941e91a7234c43754478d4e1bc2a22c2e90231510e0048072a59f0d4c1cb483185ce4b3a002c83100095106312876aa87f090c3128664a87b1af408c543b8aee1d62a1cc5a7046a199aa1bc4050156110aa1ac08923b550ce2fd841aa863150441447dd8bc61f72a17c291051e00eca16c57d243550ae390833d0ecd50a63d086bd072e508ea118758a84f020c0db542580a24d92a11c67d023150861d4850087b30f64379541f8f4e4a82a0ec257069e0e5a9d7c33d275d4836173826b24194a6624e849b069a4a62a0cc34d2831506e36686f0a833043c39392a6a82f17742b0541585760a3c904830a90cf219c41783aea82720c43f8541182260284095540f812a04aaa06c3d50961502e28b9332a81302649ca540788ea4e2420e54058a16471c9c48474a807211c46e52f9a5f21bb2a00c83f08354ffe36893fd90c223629fdc5850771206640c88d0a7f300e424053f78a461a7c3ad53f58b164fce01c83baa7e300e42c283bea7df0f148ee53858a0a12d41d69384a7db04cc9f5c09f014a00829a2c5232689099e02b8266a68b4d1491e53e98b624cea9f3c521239e047a968c06b0b624b429f2c43b017619929f1c6d126f94ace04a80bb2566110a9f0c58924614f7e273811ea3d70a348f58294a7bb213c43a53db807248c29ecc4df08354f5e1e4845ca7ab4a6c424871d0c461d94247843aa7a7177430b53d187561a7c95d53cf89924bf2942c3ad0a164a1423b53cda62211e29e5c69f08f14f2606f8480a78f) (q (ReplayFast.packedGroup 6 0x129c27284972af256441048e3d1c3600dc90d82810b061d7c38a96249c7b589c1b595792b2213cc27884a709ca125c130960f023e1a1c141875d0e26589270dce1b1c7a38a40c08e449c7b063c0cd8e109c3738f474a81851c35589eb13962f2c7358e476087d31cba070c71294fb806e53eab1cc1c7039e39747129637810658d60dc9633806e58c62a2921aac5f0dbcb1355e189e2139473f875f039e5782b13d6271d4158b634092ed0ebd58ae3af87b0ac53020c0d9562586d614b4298958b0f62589474f56278a5a589cb14813f06662b0ab14c53114120ca450e56278a5a14c40a2813716320ca45b1562585ae135ab11c2ab2c43166c0bb42698d1e09a2ad4d5a90f061e3c5f8561f8afa56eab0ec7150f69586e10a8366ab3313c4253852d09ca125c3af9598ab7700c490d5591894e12a429895909ba756ec6e98e1aac3321a44424dd39ba6067474a56178a9a185ab0ac4f109ca1d7c253852d092e1ec43d986870e29584e296868b0f65584629686810f65583e33e8260ac1b36f43c18daeac1714bc2988b6701323642b04c52d0a623af473882f128dd581e6ec81951c4557b6af68ddd032a38a2af6c1972bd939ce2cd8e72ac0b167c0bd4e738cf249826e8ce732c0a38640cc8dd0ac0b067c0c98dc69ce739cc70d81951ba5580e1fc8074aa3b5474a384cf399e633bab00c353072957fe2a88173004139ee70c8dd1033a39eaafec05100e157ee2cd817aaaf357ec1bf9578abf739dc1c18e8eabd30144026822cab1714b4ac595e90f1e1ddc6da55f9964e0eb459055a78a62569cafc95a12b37566c59855f9ab4e14c45808c8b2bef0cfc63a55f58b3657ce028817aabe31dfc63555ef8a5a14c46328afb02722932af6c1a31b8d56ce7478e230302066c0cc95b31c8157ae976875aabd314b4af4958b1b7e1e0c6d955e98a5a34ec696877b1a6d572e2978c2b1a7618ac68d559f9a5a04f459755978c46314aac6c5312b1a572cacb959eabcf167c0bb55e58a5a31cc632877b18dd578e2988c7315f60d1460255e1850e3862aefcc7118da1e44633546da8c21d8ca34879128f937f63b195589beb3a740cd81991d9a51b46f24dc39bea37b40cd81991bfa51b46e14e399c7207dc0f58df29c7337bc0f88e38abbb392c74e81811c5d555625384a92aa9576e02b8174abb30a1c1ce55cbabb25636ac695caabb314c4acf8b0f2b9b0d1c6634e3bab9a38ec6e881831c315736ae6817f0312371aae6cdc9032a3842acfc531185a567cae095ccabaf574463655d595e604f462655d38a5e14c457b8099189d57463ba877318c1573e04c8c20ab9b2fd4577832d15d52fd6199834517e9572e29895cb18360ccc57655cb8a620c9c1948afcaaef14c4ab18afd2aee301aae4c12315f9571e3c7877718cd571629695c518ce1e1c63855c58eea570e3b88c62ab8313cc27892a6ab7f30943ba8c2cab7b388c73b817f1c8156eeadd81a5033238a2addcddd0336371aadcc59b2b4556d6ada8e349bc337846ec55b780a205e274cce991d1d56d6711873b1c5956ce0bb81750b3601446ee4de980a205d26f0cde10e7637a2a36c0511dab166c0bc4eb59daa3ad475e87371d593a6674c873b1d3d3b56a36873b0e723b52ad8d5b12b6638440cb8e44ab67062c0bf8e28ab63386473d81851c753a261798e88ab5b56b43ba877117c156b65f6877b17c50d0629883412b5a2b441a28b70868314c45748341170556bead68ae906830d045cb55ad868e0d0c56955ab95a22df409c8a1eaae355c4ad5834706762e8aad5c53115d20cf456a557597c21dd45f755518a620b8caa8957515a60cfc5cb5243a48655eaad4c52d17ca1ddc5f155a78a62569c57fc333065a0ca457f55a78a62569c63d83271619569e298832306562c7aad2c4f309e2129c2548531061e0b041b355a382f2005c2b0556d8a6255b429895a315ae0cfc5da55a38a620c9c1948ae8ab430d1419c8b0eab3f14c46048aef067e30b2acec0452ac9566e19b8cc6ab331c543d8559786760cf4598559580a2564e2cf8178ab230d941b182090581563e3cb87810f1a36daac6c53106620cbc1928b1eab1714b43be95898f2a1e246db558789e214b427287b30f6a1af43af53738a5e14c49b95585885652a2ac1c52f0a6202caac0c6552aff16342db557d85fe0d8aabdc04703ee5592aa6c5312a9a0d9aabcc37b1ce555de19b8c1aaaeb14c419c833715d11a463488832aae70cfc56955518a622b54aa88ba2aae314c4ab7cb7317060cfc568556d97322b54ab5c333174555a62ca852f0bba19a432055678f6a38d2ab2c59102d15536aa68364aab314bc2989558aac714c4a4555618a5e14c45768099181d557e03f80aeaabb1dec6d7555b8a5e17a42cf8648aab32bf404c8c54aaaf14bc2f485950c91555617182c2aaa702243235551868a2e12aa6c4f309e25532aa7c7170e2616ec958554d84d60c4aaa5c1692a9316dcaa3c86b0ff5551602680aeaa87550457081431405550609e8135145d54fe13f811eaa7b14b42988b9f15aa04e4511553b85e651baa9cc28b023d54de2cf9228aa6b065c0ce8f38aa67022410b81b6aa63178c922552f87e2484aa96c21f036d4d363ce934caa5718ac3b4552993862704010537f8d9a1de43b2457b899a146c35d92ba87e71dc49bf403387e6) (ReplayFast.packedGroup 6 0x13be1a084ef0bde560c6f945ef89de17ba4afc67d04b517beac18df904b61a0c0e38e0089df0d0427984f109de17bc18896391d4117be1a0838d2a9913be04a8341094e125c27785ef12be38c40f88e391caa39c472e954d189a399ca7d8e151bfa1c5c9a6867d1c6b10ac30c4dfd827e14b429892511cc6163432986eb033615ac2da8889102637bea2f82e0989b0d0471881f11cb239c427884e50be21cec3ae961292bf13bc2f7834109e2139474c95a90eba3a544af8e591cce1cecb09495f83d2257c0e38e411bfa388a4afce991c9237f471645ef868217bc72e8def0a5e19d432245ef86820e44aa644ef868219c475a84ef0bde5564311868b2ba517be297852d0a625752277c34109de3af47388e95038653ec71a44ef89e214b427284ef0bde1d6c35e895dabbe2574631877918c125763bd877f18d117be2f7852d18ca57c463945ef8a5a5744633878b18d913be1a0867109e213bc253852d092e313438987170b7615e435e86b50cfa56a42f7955912ba56d43ba815312ae15824aec95d12be1582768cc25185a1dec6144c4d8a5e14b429895591da21dec57a809918993b46297853118a2026457c46718a5e13c425384e5092e191474c86750ce21d7474a87172b8a579275ac3411c6339ac75881c3038e38bca7d8ed09bfb14bc2cf81790c92001cb184def83e23b0a6e4c7632b910d061c38ee11b9213c425384e5092e0d043ae8e312b0637bc6fc8ebd1d6a56ccae282e90e2e555c6fe8eb09d6b07e40f98eb12ab639026f7d5831c620d047708dc91bde380475a81f903e63b44aad8e489d6b3b6427284f10eba56cc95595c49bdf560c6e48e3109ca13c41a0875d09e6073c6f795b31d6a0c6c39d95b51c0a0a0418795609bdf578c6f69209212e37bc0fa8e02abc707e40f990971c5e482472555b38a62578c57d8c732b820cfc60c4e3189ca13c41a0875d1b9213cc25384971d423b04762873b039e020c84b95831c4a06cc7618dfb24120c3c721828104f207dc38995e48683372427984f109ca047c04181b3061e09fc1a08ea11d82073c71243419b923b8427284f3023e13c404181b3061e09fc141875f2b82560c84b83932bde38c4ad98340abdf14b42988e011da207e40918af52b97050c5024e31839e37b47178e3103f21cf4af755998a6255dca44956316193b866e484f309e21394041929f03660c3cae58ee1023e09ec1419598ab9704fc27984f10a5a14c4272875d023e0a0c75a959eab2318ac68c4e998a5e19b43224df5836606d400496309b930e1c6e4839104b1378656b8bad027228926e4cdc924121394278875d1bea56d40ab813f010648040db959124c60d341558de11d32066407f8a249beb3724aad920902ae04fc04192012b220d3415595cb176637d471756138a5e14c404b95a581362d42ac3c52d2af356b45f84dc982ae13cc272808324024a7c17f95790722561cad2961325da3722abcc15724020bfc25384972af2584c1c687172c2b1a2412d56138a620d9c17295a4aaf355e41c68258aaf31394041929f09e21d740db85550a8a055c90082ff092e058436493f9243655e2b08cdad1b7257b63ba8dbaaaf3055c27884e50106480494f81b705fe1d742a28555051a4e0c1474e1b9db23af40e78e349bbb0c441c3c083253d04fe09f83872af2386c1b5826104b21a046ee96132c2957860ac8157062556a6ad48e59038a3ab2ad4c1c3039e399a413c14d104d4906920830e9d17376471181831c813726278852d09ca1a04b15413f827e386c7148dc89bbb13cc2788ddc9c8b13cc27882791bb938a627984f109ca047c13d8ddd861e080c1894dc9827e0dac12c4dc79b92384471481911b8d37267228dc9030a3772722c183033a391209fc13f1c360dac27984e524823a2a73dd5ed1cf556460bb953d8a9a06da745c4f309e214c418783130556586a09fce8b005a00dc71d813e9d3f3a0c71a81c91d793a2e74f8e8b027e13cc272870b2b6254ee142811e827f14b4298813f15c204dc517413f8a6204fc0a28a029d173a7c1b5852d0f6a1ec4745953b0cfe38f40e681c91c5954ee73b867f2bc13a2e13c8285050e3a2a767c1570372155c0104e8b89e213943af82930c16486a70dcecf0a620dacb1383631c360b9415584f309e214b42728e8b0f6254ec08f92ed050a1d7c3e986792b6254f418b8e771cb2562e0de8e22aa770dac298962706c6386c172852d1d161ec476784f309e21394b164e8b8a620dacb1383631c360b9415383650a5a3a7c10195912b163a2c75e953b1ce1564627984f109ca57aa767c53106d6589c1b18e1b05ca14b43da836b04c23a7e74f837f07023a0a74fce7707123af21c3c38707020dec74f43879d1e0e1c75e4e1b9c3655e271ecead1cee072c7114e1b9c3614c41b5962706ca13c427282031c7a3b3c770875d2b523a52770c6872b0d3b3e71e836b2c1d38f6298836b2c4e56441b282031c3638f47678ee12c2256a4b0ecebd1ce2070c71a4ee186d613c42728ee10eb6584e14184f309ca047a770c4a70a5a125c34087512c393b3e1b58e1b09e21394767875d0d16561a767d6270a620dac1b282032b52584c74acebd1ce2071c76c4e3d86d613c425384e5092e00dc90d82810b061d7c38a96152b523b3c75a8e9f1dc21b9c5f64e1b8a620dacb13836509e2)))) (q (q (ReplayFast.packedGroup 6 0x13961a0813f1696320433884e5072932066408d8d1cb2072470a4d8d837e562a640ce771c32070c7274671810617be94f834f0fa51396338813f068213cc27884e505d217bc74f95eb189b14b4ad6958717de1e1c5f245ef8ce204fc1a084f309e213941c785ef24825542338c3410ce256c471d8b4b07f210ac9cd4bd1ac0e39da338c341169604fca128e7b1ba20ba43384b8b800e2e160088092969738f45a581c9039e39fa5a5ce19039a38b2338c59b0cf6498209fc13f0ce10f0601c8581078119c6296853117a204f409a8a828bdf389475081c91cf113be31c86350ac112a65d88bab0d4e2eca1a0c5ef068212a41088c8109de3ac45a586710422080c735813f0a620e3472282791d122c3a338c2090422392c1018e6b027e14b42988e9d1b862b5c57081c704ae0e443388b8a96970d042548209042213bc725852d170a0e3474e8dc32a8113be5a5813d068212a4101820f1696313404c84ee989b14bc296813515512d2e626834104ae32046c6852f0a5a14c45ae8623169536365c586231b19313609f852d0a622e145e8cb290286282a5c2c3410952080c107813f09de14bc2968099170917be1a084a90422080c640852d0bde095c6e68bd12a8231326e6c4a90bde0e341c8834104ae0844107820304123204aee8dcd09e21394277961d1bf21d74ad4960b0c9e38b26e6c52f0a5a14c4277961d0eea1dcc5ae80991b1517be13083410952080c2f786832b5117be1a084a90406385471181c70bde38b25e8ceb11cd6070c7174b85827a3452254c4a917a217be3418260895312a42f78e911d420d0476081cf2c72391471245ef827e2f4425483410a6217bc6e68205040237ec7218b8501322b5a6e6c13f17a212a41a0852f0bde2ea41008b851c852f4664084a90682095c5e88dcd1d22376c5c28e43040217ba6edcc4d0bde081c7614dcd8a5a14c417483931d8a51843bd8dc78ef22d725e8c34109523a842f78205040237ec721963917a22e147148e9097a314bc2968099027a2f422f7cea109e613c42f74c818a5a14c46fe852d0a6204f4a344b85831e06040c68ebf1c4a587c6ed44ef89de37ca2f7c3112c7112a609f84a90bde14b46978531027a2cc22f7c4a9027e17bc2988a0b0a5a050c59445ef89520c841a0813f0a5a0cfc2f795c1197e04e453345ef868a0c8429784f309e2569c6408311040e08142f78c850132380c3b1868b1c0917be1a2852f1902188c6f244a989520d042f78b851c0204f46e383212aaa38c40a18dcc9c6314b4298833928dd37362988a069b8f095c298820d041608047358df30246371c3118dcc9c0317bc09e85311bd92e162f78531170a37b409e85ee970b0d0427984f106420c4410082072b8217bc12b813d170937960918e029b8706340c0818f1bca38bcb0f8ecc970b2e146c6c52f0a62370a5c2c531170a33660a18a06970b14c45c28dcc971714c46e64b858efe188c76e8e4b07260a7474e45ef8682095c25483210a5e13cc278852d0a6217bcae08311040e08141008b8517162d745a58b050c46392c14e8e9d05d20e4c5af87791db92e2e297852d068a328c64d86230132380a5c2c52d0a6251a22f7c3210a5e14b429885ef16c64cdc6c68ca90132555410582011be517be12b83210a5e14b429885ef16322d745a583390c462c14aaa820d040239aa2f7c257064214bc296833f068a338466c8c770c460264aaa820d0416380a254c321068214bc27984f10a5a069c18884a90bde0bc45c28e0119ce33641a2809918ee2e2c27746718efe19c2700c4f309e20c840d383110bde0bc409e8b849bf314bc29694fe9717082caaa4b858a5a14c458c8143141119c6297852d29fe3b622f7c341095213cc2788321034e0c442968531170a55442f7946f1d620bdc1068e8504f219c25c2cb8b1bf23a3c5c281230a6214b46fecb631bdb050c50e4b85971637e41a084a904ae13cc2788321034e0c442968531170a083475881231b8e188c6e9cb5d1b9b050c50b4dc78a5e14b42988b4b1b87050c5084c4d8a5e14c4571862315b92e1619085312aaa390414e8c4d2ae62e125c5c3410952095c190852f0426082c75895551c8217bc747829d189a2e445cb8623171531360c68181031e3764711961f1d5117be1a084a904ae13cc2788321034e0c44296853105d20e4ca36960889530d0427984f10642069c188813f094e12a4ad3956d0bde0b0c16282e504f231341198dc326e63a2a6e1c1c3038e38b4b0793731b8d313627984f10642069c188852d0ce2070c0e382f11c5a331c65f8cc30cda1decab346719c82388cad481852ad23aa22f7c13f068213cc2788321034e0c44106820b09de17bc1788eb104c219c43b1868b1d7919c629785311662026468e45ef8a62048c58744ef9bf2070c0e38ded29f638021a0c4ef09e613c41a08321062256342f782e32aaa560c0aa84a709520afc1379571189a370c3388e551c2a0664ad4819b1b9a398c93185772b7119c627984f106420c44ab881ed0ce2374c02881790b3637f417895609bfb3a3c754819b1c45374e6e98dfd038637640cc8e8e9bfb14bc7118e2f038e0bc47168c1b181e19f43118c14989b13bc27984f106820c84188958d0bde0b8c25384a9057e1394a9f45ef8a62558cabb959929120cec63d40b78a5e14c40038009016d) (q (ReplayFast.packedGroup 6 0xf149e1558d82ae020c010558ba07e4f148635587a292436c1799138a28743f48c281c320e944f6597813515113e767e88f9d03863eba869d0d321e2450c1799168a1a744f487382ef21a544f617b82f12279560e86d86e721f955de1d38469096155ce2ff8662aae349842bb9616aadb55b4896867b226555b6342867f2251559e10182010585558e2a2854d0b9d45b61d685b1233d44860ac815505814476291944c86ff0dfc1bb836f1ff7444488c84731ff10dfe802837f22423fec239911ca00b40148b2847322d92c361938b0caac3013498fc02d00e92356085815904ee156c8e746f78276051c5aa46ef88ca142c420448b8c461bbc332848b11aa2282377c6cd263d1236377848d0ded556e2d59284aab31b34aabc6232aab1dac97194a69c0312e4700491d852a0a3434b82768147028c206491b923624740104933926624d4010526f86520c64937555186ba46e2a48c12f026213b4a4852c7a58e48f2748d28910421a9c748554d8a3a043ca9ac0df023d4f0e36687210c464f0aa96c50b075a131c96d85ab116a22ec8e591ed08ee03e41f35529862e092c1c5551ba5d600d4a8d526f8d9a142c353926ea483143c1d69240aa371c9ca8bc3112a1b06bc04955018a2e5402a81c13b1435540626480df08fd53fe078835f236d53de3118662a943092418b838aa93f142ca3540c781de031c010548d8b5a16ac5134b0d86460ca458654898276051c50a548382aa568a9eec77f27b951b6287949ea7ab1dcc9ea5285896e4a12a31c5e30c2d517e0aa95fea85f0cb4ad04bf5868e2fd2a14c19b2a69232636888c8a79303ac09553c5837a52329b9c3dd29054ce617494288f7b131c99c43a387461ef21e3c3a3078d49a63be92689c0714147014de58e3a37929a6c5952a054cde2cf94f6a62317a4a8d5305898e528294cc2e3253148060ab9200a60714a444e4df3899237ca934c72106524942931c62329ba1da2928c6cd0ecd4906353931108e942de366930324d9423e14a828d0d2e1b2280dc1150a621c9c28f85009fcb04540954fdf874a14749e44fdb8e424f727bec319293d3c7e3d194ea9dcf1e74770c6bd0eb13b661a78394939f273c4e685ff13f13b362d691a49d83518c4674e918a1e4eea73dc4cd29c1273e30085fd138d26f62e48e3d234926be1269114935b235c9448740928317eca6d4855928e0e942ad8549250e3b0442a8ecd250e3a442ab85510a2e26bc4d689410bf614ec320801d0242005c05789cf1db2275c4ff80991379273e7f08123017a46541c89130935b251c4d649af90aa4a1c4a389af139a114473d49af803a048400b8855015e3b342ab85511dc23b644d78451137e02644e786410c463f92770c01d0242005c0578ecd250e3a442ab855113ae02642fe89ff0c8226f63118fde935f4a1c2a485510b920074090801710aa02bc7668e911db226f404c89af0b5617f48d249bd8bfa3f8242acecd250e251c2a885490896172422389bd139a3b8476c8854937b112c4a38941135b04d448948558f0a0e94761800f003e007400b852b0a2e111ca9489ad0a1a12e42d5919d137a1b3442a86ed019e22cca4b929b12fe0cfc1f94ee1888e272a4a0d287128204d4487494192823b661d28ec30d4e04d447f4941a50e15242a885c91d9a17ec74891a50b5616b44a04ecd826a242a762c35304613b0e264851125753b0675a86c89d7f0e9475ac4c90a224f22758c211073139ae7358f1f0322067480f4ea18a264cca73dc5510aae190400e8121002e02bc2a485c91cf53a6639685009d2315242ab89470c2939ee4fe89f9140227644dd85ab1cf538063538e00928f251c3d18e709d1f14bc7274e8b8d9a52fa744c6430885251e4a38e71827a04d448149478a46251c733800f003a14ec7388e85888e024a738c1350aa2155c320801d0242005c05785490b92242c48b8e7111f639ee31180991fb5251e007801d027a39eca3a875905120e740498455128d39fe341839c9cf7148c007801d023e13fca3a875c9cf313fc3ae4e71921e16ac47b4e6b9efa42dc0c1906e9c7b54044f448799e2238f443c901b032a3c6a733c79d0aae152417486bd073a1d6408c867d0856185a731c8fb0286274a4a3c5231206003c234801d002e0d0412b894700e2024c7278957061a019c22489830352274c058809b1dcd397618185009cb319c41cd4e558e4e1d72727c523075211a4725c10f1c931c9c2804e45908a21d2721ce430f2a1e0c4ff4e4393461dec4d54e3d9e223cfc81e8183211d38b63b785611c4a38b43c587970efe28044d5856113fe0ba435e8119258a38f449b94ad25ae5434a174e3d8272245a71dc4cd1c7314742404e31899a1202717c671062538b62b08e2d133a1e044f94e2d8ac238b471289eb0ede27cc3b989ef05d20e64325801f0d7a1d6430b851f265209dc1aa8e199c32240a716c5611c4a27ac174816113e61af43b989ee9c530d3c1cd4e258f221de44f94e19826a24aa70ac993075a26624dec9cf137a0eb44f24e05838a22c486a4e03896a1492700c50d278a11e26fecf112a2e37f4826819f1e0d37f6a8b903c9bf70a041854df38a2212026f2c777252917962ca85e50ac11d261268dda8e871d0c26d87489bb717f43314dd1897e4c126e6c0890bd254b26e1c4c724d24ce26c6c6710729) (ReplayFast.packedGroup 6 0x281419095d4ac7f1a7ca435609871a453aa5ac5e3036937760a180cf1ba2037c5094757882228543ab94b516c21e842918b632c125744393869f0eba46d42f888b3116a4a6c4108ddd064217e49285609819e131c36782d316c6039c58c8339267a236443187d910221ef408182a503222b82a5ac2d30d9e033ca2980df16a91d5e50a8411160a52d45b085230eae0d346ee475796c61b3429187a1098e2c6439082e30ead57062d887bea96b285406780df16aa2d8c36694b528a54c2e09e95c104c632b4b04813515821e84291930b021e5744393875d050638bc187530b81d2033c5388337020e2b0c99e88d711ba037c8e587e307ba2acc092850b013251ac985563d85060c4ab1dc7bd020658b60c882a4ac13033c287813515864bcc46b91cb01be0f7497f8ab2ab8304f4ae04ddd821e1e84393951b1bb9581eacc86f0ab97020c04955c184c632b409a8a5d1586033cae08a71021e0d3406f826b28322acc1878ac10e364f2aae0c52b019e041c19f872124a2235c8e580df07ba2acc28586ef28d6100498555ad8e3a4f2e3008e00a5c3472c9e552cdab6a235a3b0c761067e0d1c609476199ce0cec6334263995a4b341318761142a4b84ad692eb16c156b650a8b630a1e4b84a6f8b550d4e46d49a8c8b5251252fa970d2e116c2148c3d08b1916c64cf446c886326a246d2970cb1916c64cf446c88630f7a46d434f86a715c22d542d8920516691d8613192cd195a1d8409a8ac325c24bcc46b92890a1e537ca5f8ab2a7ef15fc36452e1a5d62b023b0c761026a2b0429187a114e2041c19b80e915864cf446e923d0fc613fc09292e1248e1d7404c8ab30d3e17c4a03930b955211345485155a1da43340e490348ec304d45388ac30a1e4bcc46b92890e850f461e8844284c74b346568263160a1d841a6826b163b4c04a4b476185c628542638b190ec22d843d0852316c61b343908757963a0c841a9925111b2218ca5a8af516321bc434f8757036a06a486f4b1d8f424c2c57a915515c11d861718a15098e1044397876106422d8c3668b1d11b2218c9fb86f1296b0b6c57053f78d3e1a9cae08b548ec30b8c5b186cd1632143c3a188c5253650acae58af485fb14742804263a59a32b409a8a5d27ee2b043d0852315860b8ca0c876114e2041c390833f24a2235c40b94b506a6291c0d482fd04c6485c14654b58f420e629fbc4112c0e29c4561871f0a1e0cfc1f988d7251258229a8c11f0d3e4b229a5c5f1280d4b36a5a8cad2c5a04f425f86cf02862834283852510e6218c9a5886f253610449668a1b0f4256b45098a1d239a4fdc99e872714114b363678a0d10e6218c9a5841126a21a7c3538a130a3a4b329a5c2c7269558e64108416ac5f1474243562da96a32b409e8143097e141c292886f10e64a6c431962d1436287499e8a092ba21a7c9a8562d90e6218cb169351a6a2280ab16c69f0d4e4814509562b83524332b13d6251576231494d92f2ac4b1d0c537561d89d213f408f534ba696280ab0dc1a921d9584e46b83f2ab070c841f954b5a96a32b2970c7a125c11d0e38f960885f729e45278acf0c020c6c38f81a905f61d0a903c49b240d03b608580ec9bbb37743ae54b5a96a336240cd58321e90bee40c82fa963b49441f987211639583e0a18a12ab97095c1ca54b58822581c17184bf0a0e1494437929b027a583c36694b50e4250ac9288321072a095cae5560f827a37b2b05c33f256d582618d9492ac0f0b8c1a695ff84d60c2c14695f1810657be01b8092a97f1a9ca5f55d584ae0e6a66cc13d19b1574e300841aaba31e849624cad9ba632b46948143150932b696b8cad2ba22af46518d53098e0b4cae980cf25ae328c4f389e901be036c6cc850b28d6214c94d95dd06a236c499e8ce0aba74b5c65186cf021252b46d792411b32147408f55d1aba25754ae955eb8d9a32baae8d5d50212047c28e95d0abab57ac06793852ba957ae25f8507295a57548e686a7236557560a18a92995b32b455e95d51b32579606f851d2955575696b8ca301ce0b4c4f389e92baa036c6d895dd06ae0d446308ce1267a2364408889f17bd578e9df91deabab4b5c651850b295a36bc35391b5116a4a246d78db1297f1c743008740995b52fcae994bf195a1a7c90295d0a97f575406d94bf097e141c292886f2536050c48395df06a2242caee55df94e64cf456454bf897e141c96b896f12e232bc36695dd06420d44a5f8c78abbb0424aee91b6abab32b435394ad2367050c5634cada5ae32b48d995d4abbb04bc03f80c6abab042408f95d381be57460a18ab4a367147455a91b3193d32b625f8507195a52b40678479239621c4a734cada5ae57445638cad236746d445e88772365574625f94e72b5221c29ebd3d707f9572638e88d2ab8b014403a55b5a512472c28784b90d4e11d4ada86eea39b0eb48e68524ab831474ad955b988860f2423055b3ab6611faadac4130e8156ce26592ccab534a24410850f0c024eea6e9d5a91ba556c60d482faab5b148c06f86c7259956a609e948098f704e454948c78be21a7c3af448d918e1232586c32b064e31ea57fcaff161a2c7aa80c69f0d4e540452d55a7800e002405655a3819e037ca298b9ca7b32284451929b10421d9c2fcc4db27b117ce2fc85f310c956861ac91d4ab33231c3a053c38802))) (q (ReplayFast.packedGroup 6 0x137c422841aa82b12e497f529995760b4c6505157935a400eb21871f1c02519a77bc0b508223b363259626972f434ca374263a2ae413ca2982628faf037c17d4693826a28da21ec43d0a01098e0158575076220bc3f7814a81cb153430940b5819e143c39786dd01be2e5c16380b51dee098c35391f505c62ad464f86cf01ca3694979834511b21f5c43188112c75098e5cb80df016a0b1c06782e3253102d61b5812104c6145c3d59333092a115c06f8b9700f2113c16386930a5a104476686a701b609ec1719465016a024cae591b106161c6c1a78135157654045538a8f29a2291205ac6a728ca01e409a8abb2a02400c5378345020e02d2766cf8901b602e49df8fe6972f033c06f8ecd026a2b2438e8b96a7970d3496c826b28293b36349836b0242098c3d5839d0d061a2476693cb0dce460439e91a6a79718048d74cdb945a0b4452d469381be0a0c06d869f019e1a4c66d529997ae514c55a8da52936327a676c49b093a0afa66dc41119b6043cae583130e3604d45cb4cdb8a1e18046768e011b4a336c19f89ac972f4f2c55a47d78faa1f5c94d91cb07e64bfc6d246938dba1cbc06f828901b656d4208803d0d3e0dac09082630a2e033c28787ab08ae4ccc1ce8399092a1a0c34483210d264a647668b97248218044d65241957628dc8b68a98972f0b4c16d8b8d2b5a2e5a766c60122c11a4e208872f0d261d5e34a872c8d27145c2968492891b026421b42fb891a1d5c349924108220becaf7850f0bf61cbc30c82e3058e145c08f810d0216525c36e8093000e00dc016829304ee151c2a785cb02f6581c76683930d4e21e4966c13514593b3676692ccac83013403856258822024a4d6c71d1359577e55d83ad153149063ab8517292e1234b1282c7023e041417182fb2bbe4902b12c6930eae57be28b811f021a1044af78294abbf1a9cad9c13515691a4e3ab8517292e123417d872f08221b7434f8de7023e041434982e3050e4d8cad985fb2b6a581c1c995deac0f14ec8d381352919577e28b811f021a525caef52cdabd64b34b0384b9098e28b2af5c6cf0d9a2e5aaefc1b9049a562aadac5450aaa1b22ad9c2c724833bdc2958ced17ae1bc445a95b5193e2ad49d08da49def12e42638ab497af1b3caf546938eae145c36e848d0e5e104417d8de70d264d8c90c908f17ae15142fd8ef7072214ec8b091a7201e03eca464ef78a2e525c45885fb023e043420892411ded4b3638f871d17454906049802d1bfa49042d6906d03323dea920ca371446457618d833f22d13bde8a490db0386413a5ebc6dd0e5e145ca4b82fb26c6047c08681050822379cad9852b0822024c300802d1dee45745eb82db067e29ca77bd159209e06747aa4dfd81f603fc77b4b7381f6402252cd15302463f1a349c5170dba1cbc08f810b08220bec6f39497072a1a4c2fd936324321cbc36e908f051a150c2a2854704ee0d4c0da864314b22dcc2d6906d032644a25b9d58b047a49045b946938dba1cbc1ca8517023e043408584f9020a104417d949726c656cc6fe81530502161c01b86c90ab61a4c8e7839d19da14acb128135156a297c96695deac4b054c29680f30582017429c84b09bfb423c146854704ee0acc9788dfc97af33b4287915d07e6235c94495b52c4a0b6c5eb515d95920b6c5f54a59a216456432a915c8eaf0dac090930b0bf6123417d872f08221d5c52c96132c8218648d75641ac2629641c996272262094caa056138d4e500e09a8ab294b31cbc36e8de726c6500c52c91a68eaf0dac090930b0bf6123417d872f08221d5cb09861922c2403c8d780fb0d4e2acab09c5fb0e5e104436e869f1bce4584807839901f60c84ad496131585537e01695caa7b716149ed4de79bce4fdaa01c72f0dba1eb2246c411091a13249248df329be1a7c1d58585278e112ca0185fb2c821c7c38e9643826a29e2a01c2fb026a29cc564833f0a1e2aac56491c728060fcab20c50f083a4d5c3a04ced8e3e1c7467655b3826a28c2246c51d292e0dac090930b0bf61d5c208850f05f656ccb1382c70dba550424685ad0d3e469c90285d0ac4f1cbc30c55d18486291aad9c4110a3a56cc34f875706d6048498585fb0a1e537c1cc832128de51a438f89ad935a0fcaa15c4970a011236090946f2a821c7c2d6848d0e81490618d948f20b940062bf8581090d379e2a385550c25377680080f91ea929662d6954090830c6c53847578dba1cbc17d87ac816b143c29580b50d4e2aec5538a8f25e61c74200806b11ae379c42040b581d21b3c982850f0de222cc45a80b52396049404c875685f70dac090864b04c6115c3d594eb0a56145ca4b811f020a043417d82c714b204d46ee5003a60a28b49208a269bbb4c142878ddd0d4e589a6eec6cf0de256a445a4a598a560dac090864b04c61eac22b8517292e53ac08f8105021a0bec1719305089e04d4a808a5b14aa501452c42fb8a1e1cbc208839d0732095c34183212736024c01b82950d3e377417d871d07e6235c94495b52c4937766ee860101fe3e126eed00301f23d6a3abcaa725ea2a32131ccad04c6033c98587570a0e12fc6ee814314361e84291942b021e5744393869f0eba17c429288711042472c20d948707fe10045098a1108ce14bc280542b94361e8425f850714121494437929b143a1b34390942b11a6) (q (ReplayFast.packedGroup 6 0x2a1436685170b560f0c5338727075a142c25c92eb019e51ac42c91cb108a22d420e88c70dd90f0e19f83c2ab83112c53d55ada79e4b428fcc47510b2472c8f688b523f14b4609d92d0ab4717b420743ab87563ad2968c1351512568c54292d114fe100404c8a8b276a188c9d252d188964b42ad1c45725a304d4544850f14f6130cad18a81075a1a9c23a8859239647b445a92d11449568e2088ef6aa2f1004a04441b919e211c20d550f8b561ef29ddc82125124eea1d1c16907461feaa80c4a3093e017a77bc0df0a2e13249fc8ef6a9a317fc20d549b837a418a8f7d1ef0619526636782cd0de1519e09a803d15060484a4447438a1e1d0aa32c2950afe423a3dcc7b90ff14f864278858a79b16840bd532f8a9215442e55327a0da45640c090b481cb150c07252b38aa2156c36d95769d33156c2ab83a91d3149062a485510b913a262a883a70aae0ea47444fdd80d616c49424a6f8a96154c2e5452b89724f3205ac07f0169138e42988592536211492883e189be105a17dd561089a02ba05ac04d015900f601e82fb016a138c09a83e108221e8c96f84cf0772145c24a864b0a5a1b7422d948d0ba201e49208f7f0a5602e47ee80bf088244b48d58625147e083c8c993b3067e29a2295ca6f07ff01ac51643e1807a0bec05a813509c6145c2088acf0d9a0f842258aaf0132188caac94a706420d1c19f884f149a29dc46d810f292e1d9438d80352a2d0f8601e82fb016a04d455c84e30c96104436e8a970b560eb49f98a350ba201e40358f7087870eb42d584b90a56041c390925111ae236446d88dd0dde20ec45287e307fe0f841f383c309224acc092516d807e4f82537c5ab265d229e07d80ff2ab5138e20886dd09c604d445392df0f46133c1dc8a6f08221e8c96f84cf0772145c259844f0d061a243ac875d0d3e1c6c27f8727023e490406786cd05120e64190946524a2235c46c91cb10c6521c37685b1151d229e56387ab08ae2a5c51a80790d1216c40358f7e89c7104436e8135114e4b7c3d1930b073612cc26782c71aa20c841dc84e314df2ad48b68a9289c710441dc844f00f214aca32946714de29a454784e3151929be2d8806b264e3de41d68a6ea8cf577c54c806b1ef151962958a2d144628ac51b84e388ca142c27148a7958e2ae422b844f152e2abc2008099078a10dc426883b114e28d28b6ca310ba245b2271c1070e4210042719250877353bc1dc530b8f460e7205ac2fb007a0dac090930b07ba02d41638135158228bc6a885ad14e22b0c993c6cd0e420cfc99f4d51821e148c975827b1aa1104e2a2854d0b9502d620880b5082604d4a32932714e1519609a8ac3082608d41b5812126161c8419f925111b6229451785ad26c717fc3335327a64e1c9c08785230722525c7da963d25854c9e393810f06223ed62918ed9a92e1bd601a95ca88270bec1b5812126160f7409a8ab30dea2b0c7da8ed90d9a142c232852b020e1c8419f925111ae236446d88dd23961bbc45287e307fe1004554960114ba03a40928861012a02f41e184430c3e199433186e7082611d27daca472ba20d1c99388aa8deb0dac090930b026a0bec1ee841115863ed437a8ed99db229c237ac6cd0e420cfc92888d910c61bd4993c5ad145d3ed63258a472ba2025c312910d29523ed297fc24318cd4bce1fc85d0a533543c147524b80fe02b2924c5450a8e1cb28aec51d090e481480093c69bbb152c2ac8616816b00f405a42fb9bba0bea34cc6990db545460ba817700b61682801c13514693f168c29131039241d277bc4c924924c9c6f94ecda2a2048c7e24ddd81be37726fec11b0a013776264852d0a3a119c208811f27f213fc24945858b0a4f1a17dc0df05f535463938313061e19c41c7875c99b7151ca4c4ca1839241da52dc5e30371106620c84d90839296694d92508faf1f5c19f833719511f5e673834518ed0bee1b5812126161044325851d023e043404983b708c1098e6fe8ddc816b04d4560403d85f600f43eb8ecd14b2145c13180350d4e02d4067841104f60b8ca3282c706420e3c999853b0966492c52d4a5984c600d4353869f016a3bdc9e58a59171b336c16d82d3171929662fd841122c2024c03f8a591f8e0e4405e910a94b72aec5ee8ca11aa216b43de806d2b81098e05a80cf1dee296c2fd864b2532400c353826304b604d466d8a6f06a64572801c6a72005296e17186a70bf604d45168abb14b6094c2d692f3264a199a94cc39506421a9c2fd92ff07e6236c4528135145a094c2d68666a4971b341f988d910c64b6c37a91958b5a2eea8abd2e925b5400e8b083912006454c09a833f14dd3b363eb96130079379e3d6839c913b0fbc925403d85f602d42fd84110fae00f444e80351d9a46bc1c9838f226246540918fe12c8202fc7c1489d807a02d42fd80cf0a1e104477b915f113a00d46f389ad02464efc7f04de7819e4f2c94c489d8bf6143c295889c84c72f7416d8aba807b02d42fd864b019e143c39784110dba00f46f3936301b60a0c145828922ae5194190834d135a4a648ac85ab0b5a57ac1315465ab960c2a8abc5fb019e143ca32832122ad51962fd80cf0a1e14aca32889da5fe22744d6833f14de0b6c5ce5465a292454c89c915905de16b45d186cd2b454a662879298a5ff17ec8015299a53212e497f8e0110b2) (ReplayFast.packedGroup 6 0x4b5c0848bef17260f8c5e9843516fe113c5f384dd11424a6c464876f2d95137626e83e317a65b54b658be08f931dcc9bc44dd946605045d8813515ca04241f18bd3086a2dfcb6a8be117de113c5f3862504861dbc3d186630bfa2fb221ac35729390f8e519814117625b545f083e3177e11442678457275a2f3496f8be711ae10045f688210a1e50ca1f1ca3302822ec4b6a8be1026a2b945f792d717261b4407385290212145c4a58949098a01a41e2843510be218441b87c911b20f8c26e8bd9075a2f3408f8035011e5774063835723be2dfc04a823b018113765198141176204d457292d717265b545f08bef2a9a53ac5d0876f267910d61e296d7146605045d896d517c22fbc23284dd17b210d4a7586230f562f9ab6bca3302822ec409a8ae517de4b5c5c986d101ce14a4426884f11b64eb45df84c5078a218423295e517b14eb6519814117625b545f0813515ca2fbc96b8b930da2145c267853b08ae4b7c3b78be7275a2fb2b6ac14314655b4e94d88490c4610e40919262ada31dcc5f356cf809a531ab66c0ab26e15b2e28b844b089e17445f38bbf29d64ccc519807917b2111c24e8069179a0eb49f98f791ee2194c09a8f7515ca11048ef56c98e6e2fb2b63c0c501a1424e0c1819521255afeb5f93d708c15226a448a0b027a2a0ab62cf6907be45e2b61c3cb07f95b0600e800f0125003600d800d01255afe26984d108c15af6015882b0bfe0eba205c40b08855aee009801901615ae632a865b235959ceb3996b90f021e5c6da56b99b5a1e0c6dd56b7ad6a34d43bd8d28ad6b1df43c987951b6159ceb398d2a81cb039493056b1ad621e443c38be8ad6711f40bd859b07f95ac65f3878b17d95abe5b6877516d506ee04481baad5b1e1c3b887851b615aae04481b2ad534b8c21d56a7820e03a419b8124ad4b15a441383af10561fd2b25c5752c9554d628e9534a957145ca5556a38bd606e2b50c6bd284538be0878e2ead3f14c408494208873212494d8438ad3b0d54b4dc2e3073107fe0b281fead33011c0f08168ad2f0424097540d8b425032b4ac6d105495a4e2f581b4a753148c72a4439887610e424793a8ad230f7c1d7568f85fe191ab46c5ed036d5a2e28484bf0d9a1e144695689a5d23792b40c7af29d559fe087808f28b502a605483d0acdb331c3118cc0acd359a43c1878f1b5559a669287751a4d5996b4087750f1e340aa4fd66d0f1e59fa586c5090f1657da46ac10f11a92bfe5868afe9efb1e347be52fda5fa59a29e4c4b52cc948de25b949e822304449e447198566085417f8719246e06ea1ecc4c507b1478e26191e2a767148c9d9531781ce4c5aa2ec77128b909b625b826c9fb71dfc7ed4f7d8a1e3df2b43c73d1e855a1626696849737019c5cd56858f3a1aec41852cf85ce4b3ab41c099012e3142b2fd65f159d5a0668087831ac959fe69b87831b7d2eee0348bbaacfb16fc38b47478e3a1d1ab3dc069177d59e635e92c4a4c71dac2479262acef31a43118c50aceb1c743b456739a721dfc6985671ace234ec3c58d34ace31dfc3ba8d32acdf1dd4544566d9a721dd469b565f8efe1dd4563489f859e227aaf6cacd0efe2b12202c4050f1657b2202cdb90efe36fa1e8c40507a109d61ac965f04e959ae16c82d7145159a629180df0d8e45748e2531980724c622e1c5c32cd147de1d691f6acd316f42b0542188d250828c2d18521d6070488c526d8a1249b2b33c16f2b4120b63e8882caccb141423a566388da11ac13b55f78e3e17f4afb525f835e497a984c52f261159868a79161038e437ab2cc20106154bf639386c725fa125cb2c565f82e208c2b2ec82b110d4d8e1269362acb702ec7e156598a42043c23380df0846121ab2bc0f3058555ce126957281db035c0765655849a199ab29c6a70dd9594611d81a903f9593e36380df22ba1d62a96c5ad2c9d4be697c8478a67716b499d48a7914e54b2b1fc15902a60a3414780cf2c7d4c6691893190b0248c2af0c10f2bc1593e1239362ac9b008c2b7814a90db0b3416c8a5c8ff721b43fd556b864e55aaa41c03d17914cfe366933e94b3167ca4144db9166136c52c564b8fd2052a586c333161959261938333199d591e0c4959c813b287c04e8a2aac8b05640ab830aac870f141f1563d845608bcb1dc05702f558e63f982890769589e19d8c2cac2716ac2d88baeac0f153430a527b87e649ec95655f786361d1a926c059249949ce3669272abdf013401054478972511a8fcc6a723f14fa626193e8abbf008c0a555d198760eb462e55c1806e020cb1881b6ab5b026462955298a2e525aa8dd1b1081d505602b80aca5a30eb496893eea55b1434a0a4d418a1a4ab25e5d51b1a8216c45e5551b8b5a16ac5db54d18a1249ce25f92728497092c6ed45f98c0217e41e151958b564652a49c3452bed51ae087951aa7c316b42d58ba4a5a34f8496851f98a160eb42d591f8a8cf2e6c2d68ccaa5a312e4285847487c3214c42c929b108a0f843b351f9898647e2938d26924e254a21e1c50f063a524a01ec03d0786519a20ec0970839290e36286b70ac1231e98a81fc878704ec1e1441d8132290a1e1c135151604d41e18a7f08020264ad68a810a16107453d8457150a188c21c884b1042534220ec50b08020eb4a8b963910950f0e09a95c1026a56b454092d1089e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f32413c58d0b6e221491281eb104d551e2c781910b6e551c3ef44238072108c249525590d218ba91cc1910b1e0f7c012856d2d4a209c2ff95489117222c2d95205805248e2416c3b3005211cc41648ad809e01c2355c1850b1e011caa54269818a09a22b9c52d0f6914fe2b983df033a49543f687f1115a21ac355853f0b710ef601c83bd240a48c2905c67d2415592eb258886ae67163cb9456f989561c3ab27c5550c3520b641680d4aba70f5c039551f8c32185c291872523615016239802901a7031434780d2a70f05045525367899e115c3d7940aa6530c5cad85203841650527eed381096132be300841888770f1421d4cab8c564e1a651c4012ba532768ef8531002e007495994ff0161325635386cd26cd323602693648db31c8c36c4c858a461b1c06f84872c9e10bc3ac4c798a2a4ca2600c73d08312e46315876c960f1ea49ba4a5f89861a9ca0245e781be480a207c5e7081d25c652f8971028232124b8c0c7160e04d452f40c794be031c0a18ca292df141ca8f40c78212297c4b78971250e32ac6578bd7193e31e45c88c9508a23234a6196f90122023c1ab80c700d230048ef823b012a3f7446d8ad519393f763e580c0993b111c64e4b9192e225bc08496f9195e25c44b78c9f18f21c849438cab17ae145c1ab8c01172214ec225876f193a1004b854c9f82120d44b7c4b918a2e042408f8c8d250e32ac0678b912bca327a5c8cfdd17215cc685f839121d92b5619e862b0e421db219dcad506760cf45744ad595aa0d1c5d1572f96fa050c50f572d82b2055415d572b8ef21dec5ef56918efe1dcc5f154858ad25a42252c53f02d50fb62528499095a127ca4283ed0b995ca60b495470b695c9e3be86cd0ed55c968c590ed03d642ba97bc50d0d4e4bda0ffc23f03fd5c8e8fe85e324ba06e29acc5ad26b150e63ce8ee702320e742f89438ae431e8c1cc5717875a106200dc015003602c218ac15902ae0c52b8ad1cb25595c3e1248245049a2ebaaefd5df0f81581e28795d297972f2c1f18d7f0b5e350aaefc03d1795546ea8d8500810f021c08480aeaa57112c05753c58a86581a1eac3eb00a60f5292ac5732bbd257e0aa8157045922f617b81e7053e2fca21ec43d16a6189c5b4443d8c5618945a64127824e10f242ec5cd0b961b5c92a47d58faa523c9e290be8fab40e482e81c120510a96b8b82a52e2a2ffa152c2a518c6257c3ea885d148e0a5c176836916fa0b3c5be8a47071a0c6c0338f4f2866530c978485d948e039c1528c6312be1a7c06786c118ae143425d847910ba1abc5be880f859e019c08147dba29e418c0c090ae8fab1af463242a598ce1b3452384c72e1e257c34f8391064208d45be8067026a2bd41a8835518262ffc39080e70fb60a94632831b0ee254aa152c0e706a20e3419094ad019e0a2c90081030faa203c15282a3030a412417990268fb71b3426386f3267e22f43b887db18ca5c66081970d819e52b28b1c5ad16f9044e089812a92bf458c90b895ea2c70e441c6970d0232318c4af858322c65c64b8d51638eb23194b90914f22c61cf48b057218eb231943b88c66ae3f002c13b571d86a20d5413b570da41e257e4af8b7d148e0b3c5ff83552e195c6eb8d86eb0dca45fab8dd18d0dce4602b88c199031a405a829c77318c9257e829838d072208d4190952b2e224534b8f895f228d5c46b88914ca0a7414c1c6828f07225c6c39c8c652e3e5c741c8895f0eb15c7e2d386e30232318ab8dd0550386073c86f971b22c15c7682681c3039e4364b8d9158a0a70e3414790530386073c86e915f2e370bfca5a571987220e34b878c632e323194a11825aae330c6cb8bcc1306a25c4ab87d7152e1e2ffab8ac3552e272bd409a8a46ae231d648a4873718c95c3e1688b7cae1b04d457a426d875a09b2a25c60b28955c2e315809b274a1d92b84c6232d524ed2b83c6230e3a4de4450970590924a6c8ee848f0ec90af61c982bcadf3145cb7c49418a1e2502b81d20907295c061a6826b06160b8c8ea820107295bfe1a692aaadfb0d441cc56fb85a64b6aaeac3572ba95bae26887a905d2145477386bd2dc25baab7cc11f2bbb036caee56f786ae0e52b7ad1c929cd5bce38f831b2b6154ae8a7911b071a45baa8fc62b0802547ca9556f18a2e478245cc8b90ac15bbe02e8178916f0b9445b56ed81e246dab74c727021e5ba2b75c75b02321c4c2cb9348add348fc9d456e7a30e418cb72c1c521d95b8e3068560adc31afc2bb8118adbf1c743b98764adbb03c409648678742219ab6dc1b7069e06e2b6cc2132d6f110432252658cb24992800c3f900f111fe800848708fe10bc26593c6ace3089c322522b842e166c91446b18ae21ac25ddd6711a5234bc3b98d2c87ff0ffc0338bba87ff0ffc54746b188e648e491586b08d5b11cc91c922b0d595ad624e82af08f959ceb3996b52d6e1e443bc8d2e88fb11f40bd805b09615b5e33e9260a6f726744f7878913d5490e921814a86cf4dec1b356d58f0e5342a21c01128855b2e5af8b610ee22d8ab2ccac315821dc455f54a38f0e52763bd8acea8b35274a34877128b1527609e8143294550ce008800900e10fee1fd8078a75b1c341fa85d0929715cc013814a929315ac0a5485f8302052a26ec34d05c656841359659072d0f8e51996d517c2050409a8bb115ca) (q (ReplayFast.packedGroup 6 0x204446d88d70e4214a407382d3236a1ef4b4a82a310c21aa435185a9009605a43fa87f910ca17cc1e384030c42176c17c86ee949b0c8450f83572ede0f6c26792df17ee31ac639877906aa30145278c4729d6112c1c783910c8a314c3119559149a0b4c05e910c97ef579450f976f06aa0d5c1908bf712e231b462c8771097232541698a4897ef105438f8a4f143e0d541ab878517ee301c62f8c490972143435385fb0e82232c5fdc86326762e0a5fbca1f07b6293c1ab832107e6235c8e58bf7255a033ca554bf78f0a30fc4a0844b18950f6e5278a1f07b65dbc1ab8321186e30f4617877917ee30ec2fd850f135a1a9c6194bf7864210541ed8357187a287cbb78c370ef24adc46c886306aa2fec5fb4a4f943e0f6c20a976f06aa0d5c1908451186e2fdc61e8779256e23644318a4f18762fee96f84b326762dda527c321082a0f6c1ab8451187a287cbb78c370ef24adc46d88a5088e30c451dc6230e91287e1ed8357143e144c2288b071871287e1ab8a1f250e579462d4a1f86ae0f6c50f9287187231bc26792de943f0d5cbb7850d2a1e0d5c51d8a1f250e311250fc773082a1c841ed835506ae17ec9438c391806112c36894db18a10f6e1ab83db143e28ee9438c70943f0d5cbb783db18da28ec50f8c4917f231cc52780692e1a556a5fcc78523f1287e1ab83db149e0d541ab83db180e1b3cbb78c6d0b5628ec25b846501ce01a41f2844718a90f6e51d84b708ca5dbc1aa83570a52287c1ed89710da24a1c634877118d62924073806905a62fe46218447189e0f94371970d07b12fe6034970d24f10f6e50f83570ee61de4607835706aa287c3b9877917f21b4420a87210a5228ec25b84652ede0c8493a92df0a2a292c24e80e72e72111cb3b83db18a12fe660292751805287e51d84152ede0d541ab8321143e25c45fc8c0517f64a1c6014bfb87e61b349748c0c97f312dc1eb9275180628e495b85ab00d22364431883b23ee4c845fc844717f5287e51d84b7082a5dbc1ab933d11b21f6450f8c1518d649d46348a4901ce01a41699718982b0d5cbb78a1f082a4cf446c886314764a1c63486a7236a292250fc415267a236443186d1143e5bec60a88d72512105451d850d2bed305646b91cb082a1c8451d976f06ae303c93a8edb088e3114b869236981f4a1c6374a1f882a4cf446c886306ae303c60a93e9143d305652592751499303e20a933d11b2218c3688a3b181a0d5c9438a4a981b12dc2d5965298174f949904a3babca1054bb7835506ae31645fe8c5f181628ec5224c0b8ee61de462e927518b528ee368933d11b2218cb7d928718b51056bb7835106aa0d5c1908bf31836305436893090ede1e8c3d48c19182e4df446c8863082a302c2d587bd147510562288c0d0bf6143c4d686a7182210542258c0ea6130d441aa835717e6306cbb78c15064253ac608940b08ca1b4424a84b309a2133c51d8c171816039c034877905a616ac64a83e5267e229c60c8c0f0e36303428a8109261149e625b9279246d5dd6143870eaee73cecbb8c0bd1dd95dbe23d976b8f565d9e22a851728161274b9c525b80fe496ca635335878a0eb42009643266a10da79bcf37143e01a45bb4f3780ce01ac51f447b86a20d5c23d87db98260d5c1a8976e88f71f6c1aa835706423cdcbb297610286293c5268a4b08f61c8428484bf11a55d961aa835706422ffc6338c63148e5d946324f378f421f6c1a883570212148ca5680352ece0a94523839d25da09ec5be875900ce52d4a3a824528663cec79b82f31e495d9ebb5835506ae0c84af2976d0e421b440a18a4b148a12fc3bd94768fb75d9c3ed83572846050c52647db86a20d5c3ed976f828628ea3edd76b0eea0d541ab83212eda4f8c0a188d7143e4a2418d926d0d3e1e9c17481192c42483c3ed576d828628e2bb5c3572ed3050c527451b8a360e942bd54238f4e0ba4a1157678f4e0d5c152975aaecb131c1698771192a5d8eaf28c56aa1f4a1c6344c33abca30ca76dc3570c8a0d546018c6f18a259dc96f87a31db612cc2678835078a30e25fdcbfb2a1e30c228dc4cd0a355d86bb0877b0f0e31cabb0cc710eea31baa85c2872a16486a0b0d32d02c15d7e3b88c94aebb3c040c49016aeb70ba41ce4fffaeb63ffc07f8ef4aeb703ec07c8f4eaeb302548ef53ef91b6213c9f75757a5be127496554dd878a188ca6e937eae6b0d4cb4d572780d25c1628597348db3140421084928d6f1adc36c51578d9a0b648ab9726a4c74a6c424862324c5500638e850f0bf61004311970528014dae055936aaeab084c108969692831b3438e8940aea7143ca6d53cb85c64f2aa06c0fb192948be917940caea350ec2e6574f840a5aaaba6c3f908c15d2e36a85bb0e2d52161a995b6913f039c44f52358e4648d466d54238d7a508c1ce4f57804a5212775cf571e5207c47755749ae223c5aba3d08d1f6e07a485f5089a0f642341799088ae8b088caf357438cd24f4aba0c2ab2bcd4e6607791de8a3715ec35d851b29de4e6296ac35725a95cfe97594ad06d138a612b8e28ae7b15e4364854f0b9d5cee1b582eaae730424af19737806a047ab9ac3ad2501564e1d680791ee109b6285826ca4f349e408147b98f725592336c5dd0cda185a44ec4271139552e2c7818f008e07a4b945549841a564a9e6c4b10562) (ReplayFast.packedGroup 6 0x4ee40814c0f873e04944eb84570d81302e2bd890f0282049247bd40b0e965a7a21bc7930e9a1d2c8c191890cb61b9c1c5439f886e04941cf857b0282243a1cfc7e311f61e4c4e992690c46236446d883b109e22940a0839f11ed274e0a089168fc705044854437824a1f8c60584370f3e145c2ad82ed0aae1cb4b4f89d2886f11542bd88fb02820f1429988f9121e245c200877d24d200f446d88e3109e502c21b849d2eb1303609a8930981704940a088f697e743b488d81c1230d1f8e3f189d7828e04924eac69f074a272c35389c3127b037cb1748e1864a4ca23f1c1250d83050448141258af60e9400785510a92005c4d1893d0d821dbc3f1898f00ea173c2d8806b1ee204944708e431339238622a94eb1c291f8e360857b024a390c22b899c8d830be43608531127a15ec4d182ed074a11a42a88549024a042428b84571d324d044c785cf08aa1e7c26485b11c2a467a360cbf31241130e2658fde892337cc1458ec2824b049417ccc0d133904964d088fb0af6268c4d587790c461c849bf88d91076236c42788a5073e263c46e87e30986124417c8107067e026409242f98a2e23ec2bd89a313561de4311872126fe236441d88db109e22941cf898f12425a7c9b3892708a2259417c8992898747742288992873f130c2d583c518150be619c87790d9a1c8447083a5073e10049e1970b131e14ec3a58ec311e60be44cc457b93aa155c2ad855f0aa2152460889d70d8215ec7168c0f2846305a2bdc6c113ae0ba460883a5185a244c2bd8ee70d7a1e74a1188ff0be204644858e030b4e21d44529654985b050c60846c198221b04616814311f130b64ea8c111ce2156c17685570e5e1cb4290969f1833050c47149d79822275c60646c19822275c3608c0d828623ca360cc1111f62754606850708023f6c3608c178286242a063d2d7018d1b06174841113aa1e9c36081190b8e1162360cc1128462754606869f0d82305c0a18507122623fc47b8775096a473260bc3a5001e0e9c00b84d30b8e4a32608c9d713aa156c00f8549133a0ba460889ef1dce1af44a3892b085630544f493392e3a058260ac64b08b930464ea855b05da155c397872d13ae267417488fb181a007c608969f02124b5c290827712da27143688339180e04bc1cc80950ede1e9caab89e8980f23ec2ab801d0aa2005c1e38357013618ac32480b102fa301a608c9d51c31303e0a18912981b245c0a189f2980f3f047e4829b1f4930160bd823297f704f44ce4bf78eea26aa4eac9d717ee4a1c17689d512412fde4eb928717e704d447949db826a23e24ebc9d713a704ec4e949d98e421c7c50049d7828e0504176890313ab14c42348517021249d474c49d38282238a4e8c0e727fe4cf24dfc06d1ea526562968517021e5082493c01d002e03c4a7f80b123bd23ee4938995028223ea4a9c10f06c5249e4a989d90a46249c4a989d90e4e5a7c5f949818a5a393a4b4c6a70a121e1c9394953924e5534493810f12a6033c08f85212d81254e5fb89d713a2254c6e889d292a71cbc4938bf713ae0e942ad85490a2e525c4ed80cf27061b343b88ec313a2514c93d9303058e0c844ea89438f560e62493c953124e57944a1495391f626fc09c89d2928726044ec8bf713ae2744353855b0a921b245fd8969003e09dc47d800f0aa2005c4a1817b00e2019c7a68f21053e059409a8f6f12a60d5c49349bf930227645fb89d70a66276c3b8803d10aa11544df49819302274c3d18017281612745f98c03a36e477c1ab94c693032fdc4eb8bfb12d21b3c4c089db0e420ce43bd876711ba21dc6018e0313a1300e4a395e5124d2fee5fd82e3074a23ec75a92d713a2249c60189d9180a0e643d58854980b2fdc4eb84c70642276c3b8940d24f5300e96b8bf297fb0d5c0584bfba5ae39c44934bf7a50e398a5f9c947124d293e36b853101e255da526c5e32a6529165b480991b25287e2768e788ff3319c1928ce68fb734743138c2c8d471a8ca4f8db48d532fac3c88be48d47562469d87871a5d188610592288be7159c1ef920487b700ec90d43c786aa0d5c1e3976d06ae0f1cbb4832106ae0f6c1e395e50eea4f8c46e88770be6050c1e345f39c0629121e3c3db078e0d5c2f9850d2ec517ce19083db06ae0f1c633976f18c21dcc1aa8bff0da24df446b928906a257dc6094415878e0f6c36e872f2eca0f1cbb783db2d5a0d441aa8357064212fc284841517e6306c36895c8882b0f6c28484bf082a5dbc1e396ad06aa0d5c38f85f3180e14945fd88728be70c84b454415878e5dbc1ab840287b757941e3976f06ae0f6c201cc61028629221edc3c706ae0f6cbb48c6687b70d441aa835706420f6c201877f0be63064602841518b917ce3bf835106aa0d5c2f98bfd0c42300a2f9c77f0be64cf46088c170c43380c17486bd10ea2294a1c45f391b6237445288771c06316c2edc2e90d7a50e220ac7210da212d4a3b440387b60f1c1ab82a518ca318c3ce975a87b70f1c1a8835506ae0c843bc840307b6050c5ff8c1305a61c848b1933e87b70d5c1e3835107b61f6a201c4bf0972315a1edc357148a0c843bc92b711ba21dc1e383571c06291a1e3d76f06aa0d5c1908415143e0f6c26792df17ee31cc6358c050ef24adc46c8863149a317425c933b17010be63bc92b711b2218c25c933b08ca))) (q (ReplayFast.packedGroup 6 0x130e17a896f00ee130c47b4481a5760a2c24044c386a252e493f84c3003a005c0588533024a1d1412b845e8e8b003c00b80730dba15442a4817b0b9e239c90d88788987130c48783510a6204940078e4f0286244c47f87451ba2033ca4b95cb29b11d162988e4f1226530c0678dd0887318ac198876a873f0e7c4d842f58e8a049421c8077123e23ec00f800f002e007449588e3123224d4490891b12460bd4a4b49238a121e1c25f852510de4a6c13593012b0624da490c5090f0e12fc292887310c60e9491391b512521a7c49e491991c624ac48c87a1028a248248cc937125612fc3bd93a9252e17c449284010a0e4e3ca7347458e8a23ec21c892b125e155c0928e25097e01dc48f8551126e19043118edd1c9e24d4284929d27691d1603b891f11f610e449781250dba261c49b87b50f5a188ca0c8e4f11c6003c00f801d002e246c1698d511d3910e603b891f0872260449a44399d7e049421c892100ee247c49486a70a1a1e244ca871b126e1b3448c9447116a4a2418e874492330b6447144398a5a01dc48f81251d7e145c7278929292e24d425c80cf126e49ec366877126060c84a28892f058e250a092c12512324a1c491843900ee247c48c852d11f604942ab96f10aa2190449b8e4f126a24bc4908623063a14b47278935125e155c2a486150bfa460a491c13b124626ac48c92870249248e48c85170276246409288fb1396274c3b7879b0f4a269c4d086230132248a4e9c12526ea24624e5c125160e2462498c52d075211a428a8e48923324c470c84399262246448181410871246621c812513a649d42688a4f11f624644e581411225272e3c08623028223ac19692631142092a48cc51723c21f8a21cc12508724a1c48c49a38ee6500248cd6f109a2293c03b88fb12f625944d09275134e2654a05871b0ede26ac3b2862311b622943a44439926226744988077130604944f98351022a23ec00e8017025e02c421c8623123110e61a88115025e02544f98439123324644f444398752155c2ad84690abe15442a48e2d087222843a4957313de406c4e249878aae154432049738342066c77e493192625b024b7c143028e23ca4b4c4d307f9259e28384010e3a4f72498c125121e23ec1d48469003a005c09e8143028e238c479901b06a2244c48b94b90eea025405889191216188c491d3d511421d2248cc7a72ba91d9631186d10ec9243e03b88f7828623ba2bdc57b0f061e3c500457b97ee269a281c47320110a8e08a94ae824b01dc4c388fb021e04941518095013252bc49842a380ee261c0928503069e24644ca89ff0a5a393c2ad85491d7e1b2408793cb12e61b4448789e1097611944fe871b11f6007400b82a3015e46dc24e940b0ede1eac4fb86232dbe20d446d83c5109e26dca5384511395140e0928077130e043c487801d002e02c4151d4af181904964878141134501de03b857b123215ec03b81250546140c498801711ed140e28182a380ee15ec151891993d6050c48748f98eea27fa151c0770af6243c2bd80770546049428b82ed0aae156c396969f11f10a8e03b857b0546303247cc855126111ee35389dc80ef11ec03b882388aa5b02354c77113e511ee23d80779ce201da281c947024911ee03b8855024910564ef86a713f10e7e35389ba85eb033c06f8dd1125101de17a80770af6238c35488e3074a15442a484571d7e11544918929124a01a448c85cf0b62564a17ac077024a15ec17688fb08d2007400b853102124b5c15182f5073e095c05891df2d2e127420a8fdf1d321484411439fa5ae042429882ed08d23a644ec85030a3a14841ee882308f60e541cd82c70ede0e7c36688f912ea27bc19c88d291f323e44b689dd0672325247cc8f9067225a44b548f98d9a234a1cfc39f1401208e4ec882311f227cc3c3839e91f31b343b88ad5067a236446e886310ee23e44b6896f12cd23e61ee88f929ce240c90f89dc91f323e44ea91b4904727644ba89ef139a280419c877b12dd0e7e4bb89f3122e279436782d30d4e534217ac1250f4257544119697082a0bd422996c085eb04943d0800f003a51d43ac95d510465a5c00b855125ae05f42ab864905da52b4151801f0ab609dc2bd88fb00e60a2c4eb868d071a0e7ca8a8e6b0c560bd24ebc5510a92173a411c01d002e02c2151c125002e1eac411940a80ef04941768469002e0a8c296851700ee0424493ce9911ef4b7c411c49d180501de2bd82a31d7e23ec2ab855b0aa21524497892900ee24d436486a71046248c92085ab0c8224dc31191a8904724bc49a878508a22494a00893680ef24bc2bd81250546145c3d1853b2482145c3d1853b124616ac471800f002e246403b806d1efe1de449b42a385461bbe60c892a8d53050c4954437ae561aa2151c125074a4b5c2bd853105464acc2a485510b96005c0078071296e117a1cfc96d180e27ca17ac143122d0a8e092801d002e12748ef8bfd236d095629192ec824b04944eb8141120604941cf8c0b181e04ec47d85170a761dbc12a892f126e0ca4311926311424d6448c42558af60e7c28b853b181e1ebc2ab85510c82133c3b78451024a050460588fb0a4e0e94493969f193a23dc475891711f22994485871b01c63b0c166832324d2188c931840104aa23fc46b88d91046228433286ef102210dc17a82a29823) (q (ReplayFast.packedGroup 6 0xac6f892431cd20004020829b1ca20a5c72b81590fda204c16384f90942128c273849502560dec05e8e4d04ca398416e8e6f26660b7e38b86eb1bdd0b76108839106cd099633b8469094212542ca83f911064bcc2e687130a8a4ac207bcdf10172372a020ce570066058c72f802b0fda204c0c0837b04ca0b7c16e8e0701fe040407b80350082372a1d8c5792705010602090011cc101063f7882f0fce48941638dc108c6146437080410096011c03988331be20f5c8e58999075e58fc1d8426586f611ea0b1c7f110d6060401c8467113a109c73093db0776163c73683d70dce16e2019c4670066119c0a8400188ce00040a8c5750ade397c1e08e64800300043fa87e908ce00ce42f802b1cbe0f04001c9931cad000672d829d0302119c00187bb0fce000428c816b1cc214f442f802b0046397c0198dca800306042338001008a217c4a48dcb0aea39840198e5e8007395c72d829d09420b1c25181630586060427c84f708d611b418882771ca20bbc1328151000612924ccc02d08d211b403f95ee932b264c71581c71c25264e0e781c31cc9263e24a942a9317060c317c5912af61fec3174987a70e34424c2c5430a8a190a17ec46705f91a8e36e86a2815b005c00e80ac8d471a8c4ac877b0ee234b24c0c4b725e925fe4b08dbb0f1a36fa4b0c7770f0236e24adc3ad1b4d256635187830efa1ddc6d949579a020eb46924955860a39724a8c7b50f661bfc3af494f929e44ac32c912e929f193c3299128929b025cad648a7914e255a474c509097e4a744a048a780ee113c4ab897f129a4a1c03b89570896253c474844712a225844ac895b0ef21b344538ebf12a925fe0a088e892af255c0a188e892fb19f430c497b8cee52a24bbc7732e0d1ac601486b092eb12bcb5a42bd87220af24b7c0252d4925b62ba96bc92371dc448d496b8a1e328a28dc7990a3525963bc93aa8ae315c4a0249638cbe5ae24afc79b18f1251e1119740928715c490249418ee24e8a49bc21d2d1d24d67448076811b0234ad14931811a5a32493c44700ed249622480769247085c914854d2a6509d64af827489171de4245492189724be248dc50f297d24660e78e0492271e34125490f88d23a6247fc771135923ee3bc955891ef1dd493648f38666524a475d2e30875239e2cd94852be9238e290851d246121560289548906b469c83b819d1f09208e1b083c706d1089611295368fc744e414f91528d5b15c4356476b8ed61f8c8e181a1033e3c6a3f1c76b1e2a422c0d1909e8ed71dac3f1818903163d4a3f1c76b1e720644884476b830e063c0c68f3e8ecb14c428084a302591d1621b8be68d53404c82081f71f29130e10f955288f703ec16e43838dce2f9a1bbcb5516c21a9c5af4375965e2c9c3538b2c85eb151c9b04125824a1e1c3bd8a00824b1aa44f740e388f627ba03bc07701c604947384129807a2712092c00f003a589407189db08aa215203bc07701c6048409286dd11f6156c00e8549002e04a417a89a7133a3afc364899913561a9c3b8803d015e264c04c8fe708aa1eba03bc0e3027601dc071894717f501de4c0807685eb04ec071407781c601dc09a88ee825304f4071c12500ee04a4477837512f60b6417a84c31306145cb4f871b0212131c29888fb074a11a41d3898b1d321df41bb849d01c603c49a08963223a26141969295019e188c99f88d922ae169c3ec8c1112f90dde03b812906ea25ec092898b0efa1b3423482f50a62042426189830a2e3a6447782d92d3e1c6c47d91b702560c8404a925111b2218c1bb879f130a4b6caac897d08a225fa1bbc2f5021201dc26181291306145c23485311d320494477837512f60b644c5877d2d3e1c6c8db832124a2236443184c70d9a1bc434f933f001e007429d875912fa51d42d587e286eb0bd403b84c30252260c28b81090a6211a400b89268253130c17a8531024a04a44818e4f13de0dd496b92cb12da127436782d31fbe27741bb80cf0d52514a1bbc4c30252049417a85311c9e0dd4965849d1fbe277496b896d13de240ca6189c513e61dc4169850d0d9e4d44a2343758252130c17a85311c9e27bc0928903098e1b744ce937b05b20dd44b686cf06ee1d144ee8383288d1d162988e4f13de0e9428e84870d3e52641c1d68913e50dde481896d0d9e267416c86dd26f627bc067945301be27721bad27f05e904a617a927f05ea045449881250dba23ec3a2849d0252145ca0589951fbe1dbc38d87af295e525c04a80cf06ea244c4ba8a0113f2278c26386230eca119446d8835109e0f14a5389bb08a227321bac37507060ddc48b930311fd0e0e4bb930312d50dde26386cf05a6514c4f286232e122504a6b83c5138611441cf437597ae25c420a89df12160b4c286852a825304a447d812505ea1d1424e81151262149c22a86dd074a156c2a480172816115c7ef876f0f56263c364899911e6269c4b28e15263e1a9c98b8f768253049409486dd2e7504a6092876b05ea04544988745093a0dd4094811512620dac36e88230f5e4ccc28989ce86eb0dac36e85570a920dd422a861a86eb1ebc75086128253049408a893111c60dac36e812922c21a2c3d7412986ea04a488580bd1f8d0dd61bb83750706447a1bbd10b06ee454a471c7890efa28023b5c2d9059a23aa3a2c2f5003a005caa880b11fc9) (ReplayFast.packedGroup 6 0xf7425a84bb157d26ae3c589aa85ef3d7479582f71e8d2736aed8fd693973d9c7b487371ec526b68b789ad227d26c60aa8157045526b617b90ec93575bd4a3649a783063d82444c8891e2d264e2d6918092df47243a045b58aca175c2da96190c592586023858f03c25ca2444c889214d2566a7c913a84cf099c857494983d207c485548e79e7606448894889833a405a441ce8f00ed217e1ae93ec9067086cb554813842e5aaa370cb83068a2b42351c2950ea25192340c4510f5919d669a8d330ee234c20b3c1e302cd0fc61f893928c531df44b045b98b723b2a309ce0b1da611cc76345b99da61b9c74b443d831610f21c1c1a1070514f622086732ce1146615582212bb513d62cf822302f9059e2c88166894b59742db447b88ce127c24a83fd08d3109c8b640018002384c90c84691cda11ec0008e13007639b46e5849f094212548ff82852436397c729857d1cc21c541fe86e7034a00ca23dc0011c2611ec9078e6088f7381c0008e1323fe397c239849f092a11a42d383fd1b96397c1ef846701f22a3a234c4691ca6000470984f909ee1284273849508f60a2c73695bb2c3e150c2c1827f1cc21c5472b875f1cca394418986e70e7a2fb4677818f062e0bbc71b8d371cb60144adb835302f511ee70384691ca60004709846709421254add961f23fe161c7308e5f1cda1c5423986e717b2063ca128e3688d3000470982871cda0a1470395bb23fe160c13c8e5f1cca395c728873d0ae1118e33f8612887b163cb4c43bb8ad606142c785b686fb13e49ef415187ae01e2096c1e32c8d02762ca812c8003000404e815104c10d9e3f4894882a30544345809c85c31a8c4ac949f1a5505460a88e5685bf1254999426587be25ba0a8c1510d3e027427b84e713261d6c3418e348003054434f809d0002394c27c84f709ce12541c683931cb60c44737875b2666395c39c846b08da0b8c17482771ca20bbc67941519cda000472984f909ce4bb204ec09d1c9904b623584690aee505a020c02d00a2580a000c001008102760e48e568007167c9104001800238dc0aa846b08d20274734859f10aa372c0118199025a0dac00185dd0ac2158c2bb857f0296398473687ed0dce204c07f82e0825b395c1bd80011c6e027473488551b96167c0aa82c708d611a424f84a1092a04b42ee85610aee15fc2c08e611cda1c5472f83fd0dce0f7c67f412d82a2000471b809d1cd221546e58199025a19d412f412d9cde395c27b84e71cca1d7439d8bb2813b054404e91e9013a04b409080011c6e0e4472d812305be37c204ec12d0c3e05440008e3709ea127c73783bb0ec6396c1b38265249e239c6f884431b96066407f809c84cb12542738e6f2666395c1be812d024239842b5819b0b1a1bac32985b51112204c13243bb8776187c0008e3709ea127c927844308790eee2508e6f058e125423d412d8c3e000471b82c709ea127c2508495025a0eec221924f1cc2066c2528e6f0e2e118a252c0011c6e127c27a861f0776110c9278e61033604b40a884f92bb647a49518ae8877704b40a8843d094a372c0cc8bd5170618a43138beb07761a1c73044a5825a10f40a880011c6e56dc2cd8e6103362f545c186270d162faa21ec151000238dc16384a1092a39bc21e95b70b3611ee73087170336118e3758bee887b395c0a88dcb0332073c5ea8b831cca189c3418bea825b04b40a8836723d239ba1ddc56b08ce372c01189490fe221ac2da85b70dce0f5c1ef8e6d27e2397a1b3c1511cae000471b837d06ce0eec2cd95b71b9606645ba862b17510eee3b782c70942125473087170dd6564461443679cae0df43b7861f000238dc16384f5093e128427384950886493c7308717266615ac0cd86eb0b1a194c2da8d2b1112050c40982e0825b187c0008e37058e13d424f84a1092a04b472d83911cde0d9c221924f1cc21c5c0cd86eb07c50d9e0a880011c6e13e4251836702564a8caed4367825a396c0a88e57058e0d9c21e868313250d9e24a84e707224ccc73784a1054a1dec3bf8af915ee058e3448716825b187c0a88e5709f213dc25183210ec60c44737812d02c60cf41b38af30c462bdc340899286cf000471b84f5093e110c16fc07f2405058e57686250d162c6a0a8c0011c6e13e427b84f5093e128c106820b0412110c6f88e5b02660c440a88123162a058c58f4151800238dc104820b1cb637c409180011c6e11ac27c84f704120c442368e571cb60bbc728827702e205bc0a884a3041604cc24f84f5041a110c73482df15ba2d4c0cd899306361d8c73096d716a21e7473742df8946000471b820b09f20824099816315d2066c0cc8e611b960b761fc931e82c7000471b820d1cd2082c0a88257094613e410481330c462b8c0cd81991cc240046e541519cae000471b82091cb60db427c84a3041604cc6f8849f09ea08342218e6902462b5c5928b3103361d8c3118e611cde1a1c59540f78dce0f8a020ce4d008202fc6e540419c9a000471b8155133202f46f8403387be2efa000c46702a200cc3f787c70002060424a81631cbe00ac020829b1ca2056472b80f71332372c02282dd041e03fc03783d707be3984344899304ba10ac30c839125ba118216ec041053639440ac80f71332372c05f8e4c84cb39bc16384a1092a0b7c73040f781ee060401981631cbe)))) (q (q (ReplayFast.packedGroup 6 0x49a717c7271c5d1fe674787f88d5715ac3554fdba46a1d627e4c7992d413f0653c832714392be6b418af901362d3a18ad38106293e9631593ef087110ee315843a9eff1e0c6784f77887e12c279cc40127290ea61d383a913810b2679c82c886570cac65a4d9f9b3e59a43bb8d9c9ee308643244f6f80f23da20ffc62b03fd0c5608a835d062a217a45cd1d91171367eb348d9e9e9b06d43ea47e38fc6428279cc2cb05aa2e3a790cce70352319a78dc15502ae08a2779c6d705ca49aa76ed2230c293b6e25b93349d8f0e148a24ea18da6553a575c33115d53a76196832918ed0906127824116f93a6624e84af0e1d3a3e198832918253a2674487770f06329a744ccb50f1e32a25facacf0f1e2b0a575c36b065a2fd45754e6f9cde0b0273cc40b08b52c4e58883ad162530363119263181939be25885a12ddd335e66b9237199d39b60c08be49b470d7cb6e4d89834e0c2a42dc85b08f1361eac7960d0f1e1ddc6d84d758b5e4a121f3c5af07cd35ce2ff85fd1b012ce61d68b3886e745bc1b9914e9ae33edc95e90be83ff026c0ff4d6f884210a428042c994ba0b245174d6d833240e26b3d0a70cb242a269ed411014e0082683cd9b0efa367a21dc09b087533469ec937898b31b342fd871d0ee65d4a625d3d90cc530fe62c8c3f1b0e18946254c918c0217fc6d14c599b12369261fc62b0c46316260bd5b908b92f1e27d84fd061d2cfe27484fb0eb523aeab181b8913f2b54315809b11d51efe44f87bf0ef6348a303c6072dc52a6e2be85870e29270e1c38dc09383110c03b489f8f061efe69387951b510a8e1518d6d02862a6a151c2a30ede39e459f89c3138235d47368d070f521eac6b88d6f25ae327c54d8c9119a2370c2d68bc685470a8c7368d06854734f473c8b3f054630fc1e394910156305a151cd3d1ade1efc6b98e79167e35d43b98a9b1ace0a8ca488cd106aa4ebc64888d91022227a6b3cd3d1ade39e459f8d750c4a075c3df8d730ee65adc6b38cd124fe0d4464883432331359e73c8b3f1a7a35bc3df8d731aea1dcc31281d72d6e2a6c9d7833d11b2466440883551922227e44f8bc69a7b34f43df8d731ace341c6ba87711cdd359e69e87bf1ae61e249458d709a7b39e459f87bf1ae6270c4e084571a7a39b46838d750e3a502c96b8c9f089e12746488cd11ace46dc19c83c517f60f1a737d2871ae11efe3df8e79167d1efe7378a9b1d123a3c3df8d6f08ae34f43cf8d750d9a5d5c2278cd11ace0f14aea8c3f15aa18ac04d96a89d1f2a6c16c82d31a0e32443d1969c8f7f35d43bc86cd15361efc69e84cf25be3a260a08d068f7f16ac03492db2e1a1efa73cc135153539be93a8d7098070d6417280ed180657fc92f92ae9cdb050454d4e6986425bb2732c96b26ae0f0a603cc07144d398e1109228985330a45f64e61834a066c7844e5f811a255272ed2130901396e91785a10db5365e3158f648c4f396c6cb862718e5396e31295969caf055c0ac834f0615394e9ae8f009ca3061484d4e4f9ed2418c0ce91809c3349dc3ac4e1587c6385470c4e4d951659bc5414e49acd2347a71bcbb3176a1dd45d64e259c4a1e543c18c709c4b319c3be8c629c332ec45d6877b176938563ca877d17c9384e6638cbf0ef6330a705cc5502fe060c7024e0789da0c4a702cf3b03863c922b3c5670dc625826f8cff9037a3fd26f7d0e903ca3ea26e8c7270625372e39182769b8345546e0949b22353706a3c81bf2089095650f82550eb136fe50f875904aa0e72406c7d5101a36fc0df81cd205d36fe81f81c7204520363ea948f039e562a138c271101935360418cf38fa65a8c3ae4ca38fae2c1458c833916c5327624c96f8992b0ba4a1e4c7981065b6a4c0c50b1301191e0ab84ef0c8d31b6a5a96930eb931a6634904921aa06f48834c6998d242f40e4902698d3070c0df903698bf404480981bf202d315662a9081037a423262ac1c9038641ea40fc7b7103d13be31d807709dd1d8662a876115ea0cf45b14c5d83c2420262dc0831d9d31563b08b1898a74fac8eb4c518da61c4a627c515131e4b7a621cc4301f203ec7944c439de603fc7f94c3d83665aac045812a987312fc2924c37833e413a619c0832d4530c62dd9276857f128c25082be985f150c9414c2d80d22b62614cbe90b562f0260cc78b2cbd305e9bb845a95bf2b7c5744c11982204d456fcae315ce4c0c56f4c11946228d49818a2c91ab0a3448e811f00262352607d2cd15bd0286050840c915f153c4574c0d9142198a376c6ed17d21de45f6433b867655ba349c69315d1302e9929378928b25144724b718f162fc221bc43717ce2f843bf8bee95a7288409a8ad28dc356bc3708b70928b050c4a24c0794520eb45164c0384d605bc15d469d84e61a725fecbfd0332067c81e4bfda21206548264bfb813632aa376c7712da112f6439886310e2472c25e93c907be1bb25fbc50d0e3a1ddc16c86cd0d4e4d3ca234b93a9122e4c0a1813516512e4e0a09488962b276c8fd8b1496c3437486f86e321b12c5616a82c914c12bce29191c494cb03c41af93ec949f04249c093c1258d27fe52189e5a692491a4eec21f009a110404480b093b7276c51291fb1465276e4ed8b8705a62ec24edc2cb23f62e4a4eccd4d01322cf24ebc44108b527562a1961693a715f42e543dda6e6) (q (ReplayFast.packedGroup 6 0x130c346918b24a6049a0f2cfd703ca477a27acc6309ea5aacaed90ed215e3c8486f8c13054a2ffc19c916e89eb3ae475e8fd723be5a5c24e83c722a242bc0f48bc883cb03bc0f281e1231613d4857486194ba576c9a98a2e8f7b01e45178b5b1ed106ee6208c35075a315a093c1e3215d041e6418c252bb64d4c5d6404982023ae408480492816145c24e84cf023e46dc0958035276e116c4eb8f690156049c08381bb017e2d022d4c0ed004106ee96b83c72bb65c92083c5eb0375012622e8101020e01241d1cd2902822af2024c107021211841eb83c91bd202acb6683a300910c8e74e832319cd0e8e097832105920e8a191c32319510e8e0a08a7114ba2b0c960933c809302acb668fd703ae10cc75b8ebb1a1232fc6418a831a5e4cf4368833901ce235c46c928910c62044a368d2d0a46321468f84bb10c201241d18d2b0d7a2eb43ad825309f6446cbaa84428747039c16987bd26765a542d483a29bd3041c0848c6301e204ac5ac94a9231618946978dc382822b0a631c36122de1fe4616915718492f2690090ec96b330940a08a469683097c88d410788ba2d04230810713ce27a417485c523ad041e084843525ae041c5ac916f22ae37a25accb59078d041e97f8c2d223645bc1c68107229d2d0622e92d7168235f46698d771af2324c54e8dc30b5a2f225a0c109086a2d046d68ce318c636d49d7862511b62294ab94b41821210d496b836b195a2d04b4b916f2952462c61686251bd3304c19c8bfe985b339c654833518cd2d0621a83c716822d66312918b08823f5c09580ef09ea42bc0f481e121da53c488d4b41958632a497f82d324e529060c190ae8ec332b46d6410182021d845204b3594f601ac5124b17962e28340358a02962f019c6164b139626025cae74b13964a026c5774af580f246247b44af1962a0bac8a74a419726145c22b94eb23c24fcc8bc8a41166a47ea520d4eb27e645e409d814124c51d860808a4115ea2bc4943876122de0da4a248de895e32bc457ac2572eb52bc6943876122de0da41739449073a2d6450a4a4182022bd49bb844f15e2290412b9220948302cc7eb813514812bc69bb940b09924fcc8bc84b3089e2c5c5a08b130e422bc412b911b073a0e6c163832100f24cfc7b496c503462b62578d17924c602cc7eb80bd22362d64344807922de4604b62833d15e12bd60808af504ae0bee88d80bd017e3f5c7b4804d00fe0bea57ad26b15e948c6a4183e295eb1d845af8af522de2b8411f911b071a453c16d8a14a44f01a45de4de9aa8201e47b4813516b701ac5484a41a3a229025acc38d00f2453c07f8f6896732b845828af51bd24d4a1dcc12322de02f404b82a5223504069138101172649d4913810117260ee409d8b35826a2d221dccb5b0a2a4b74a75853b166a12cc1dc917916822c4c58b82d924612c5e5a28b3916b12c4e5898b16a4630ca439087c1267d2d6e28a94eb0a760ee49204b4994fa00f45434b358a2a53ac29d83b924d10406913810124ea040459a813526ee502c26493f322f217448c08bcb007a2adc1d68a949483290401e8a4a966b4ddca0584c927e645e459a914f24c603fc7b74b4196922d6c1d68b3c966b502c9bb93ad246104060809226820f2b0c65482cf17c90406a40946f24f204044189469020e51c2418c3530bb70b9c1cc4107a67a236c45285da820349e43b0916f06d25a14173914f073a0a94080946928de520439093af020e235c40b95b08203285458c8b5d16822d8c5aa80fb02024ebc46b91cb290e48dc34f8b3509a620c293cd27924d6285458c8b5d16c62d7c941973516094a0e6e185ad15c149e6935852316322bd4636961a84cf07640ee81df04cd49ceb04911aa4d749ac01e9460a4db338c0d48c62a4d704d454e5269a2f2498e5078a13075a283292fc141141d494609a8a7ca48347ec8bc5235964617ec5974fc1a46a4904928832915d2019c7e052519fe62c42920d189141548d691a956b2c920ccc0368fc0a46b4624545833f14cd48c63e09180a45f15143205227a3ae324430c9186992353ac9bb93f3192245e2910c079243f446c05f8f689923487c9108c91075a18046ae5221953e04d45a1521f8bfa46a42ff8135168d475e30c918723ae36bc2ff8d7aa40b17ac39651fbabf22c8a8fcccbd19861a9c66251f7a38a1d7cb51880c880f101c8fe96db178d47761029370a3af17f43008d76a39b062481051c98a8e593a8e1c34327c546d62158a1ea35346a45638601153d46a62fe85ff1545467e8cf85fd0bfe343a8cfcd330c02342a8ccc1e7217d46260348067174930868c486250c4630828c4cd170c56309a8b1d66d1975455e19e834318ed4556315809b2aa944e63d594eaa2570d5c21a80ab27a1447604d8f38a21b0e3c1c8910684cf462c1338fd6a213187c206485f822a217a3fdc1690ff618b26a9c5b11aa5437e0d48c7702ca2e7a86ec6e72225427e52a83ad14ad422e198832915d9408e2e891128ccb16ac332501b8d3e4d2a245c575029509462d682510915199631186651142212494d94dca02701a40358a369fe701a40358a228d5b00a43564b1586d62c52474c78711d1361e25c975e92eb128c4ba4bbb9b0e2eea34ec7290d39227601c889c9fcb19dcb6c4e8fac8a5772125c7970495009e013964a904f064441341278a5e) (ReplayFast.packedGroup 6 0x373484b85e9215e3f5c10e81b9031610f44b0810f0fea1b64415872906120dcc1438285231a0ecc8054373a2de42bc89f829f02a6453c15d971b12e2161c27741e3a30e46042b2911b0cb6462c34685d70be642bc0c58bf309ea25b40f18287050a4634b87848705d247d20f1c0832316446c85781e32302062c75c8ebd229e0dcc7eb823112c218bc4aa86dd2e3610cc0dc828b2b6a1244a6a4373a236086c1ce8373175d17ce01895fc8b27487cb0f804280930fe402442fb88560012037d6c51eae59743fc40498cde0bea002c049000a099c03742b18cfa15dca8f42418d5642ba083c67b2e9901bea7d8f6920c6008c08382350be214cc75c8ebd0d060ac4230845d0c3227541eb83c90b26148c876806f230215ac120861f12f617743368fd729de45e41fe84b30c86075c10690af2a8e0994331951329cd09067b4802307ae0f2475e8eb90b261864291806f230209042bf94ef231a1d6c8bc84fb2b7201fc04980352016176e4a594130be5090630c85231d723af430b92230212550a037ceb91d7a15dcba1920b2316488c205811b249e402c857972501f20114ace87c500dd041e1208037020e446a120cf692236418c0ca80230a6609048c0856b0c420f5c0a5856b032a1fc443580bb2b023f5c2ed918a8c43418c2b58f6922360654230866b23160b24b629581110a489405d8dc11fae293409690ae848315dc33d8240800b099c00243eba866024a093c6892e990316456807507d60fdc9e64043a30e446c0e59062800b01247b48127006e273490791810e8e06440d2921923fe486c857914f231a45e42a1920904f20a141d080250c4243b489f900b1fae053c03e80c50be6010c00247479ed214cc8c3874707ae483c8c080372b96024c876807f1fae273c85781e9247245e42c4803711c6024c0868897023d273e01b80930022572c8c3920f2302159475c8ebd243247fc90d918d0eb245e42a185450a8e05ec0bc8209041a4abc8c5872d0ff2124c443811d1056250c8054747a42645e490791810aca00dcae5809321da01fc2ec8fd708c2116432586770e8e10cc8c588850b1a07c492a49cd824e00dcae58bf292db148c430d3a91a99049e7b48049024e418c7b491871d723af40e290ed010621847278183033242bc8a7859b0402588cb14830d02ee0aa49804861a30e418c0e290ed01064c448c5856f1ed214cc43083d72b9600d401c900b22f225b48c080270ff125b6ae5803922f20f5c041931123161a2422e843304b6175c0eb820504023f5c857898b2af625b43fa4861a30e15bc29995cb08c200d401c900b22f2009c3a342f58072572a158d0631ed23ae475e8e4f0306066434490af229e1174230859b275a25d41e484b10dfa0ac417a94e88ff31934abf47478c961a2433b918123160f7cabf45db8cd652a22c9c619276653c4a5a80a314b50bee2ca9354859316049e342418c2e178c6e0409f8dfa11f2024c09f00920b2417d8593048253ec6e0810f0a2e5cdca864241a30e446c1208bf28b271a0c22b80791ed2461c9d485930bb642bc1048201061643b43a391ff1bf645e4248918d07fe11cc3dec27f20151d1e0e290628bb7060c0c89063241e46022c9cf690b2643b40e29063241e47fc8c096c5178218045db459383ae08041028207215e3f5c8c5957b0fea1fa43449181247245e48ff964d20c50bee04f804905f60b2227aceb91d7a2fcc041830c85f7115c03c8f69089e496c05c8fd685933ae475e82c9276618648c389cf05f60984b87911a85f7395c64f8c9085933ae475e825b2766446c30c970f230e530464842418396418c01b950c82d3113c05741079ed2024c05d807f1fad027e0b4804924fe027c0b48049020e575427a95d506ba09043de844d22de59e46e1832d1926326c653871d1cc9090657882eb19062a0c5d682cf229d041e04f81690092041c1a896970f7a113492d4107813e090461281071fae026c3de844d1a2909061208259223505a602482c9013d012e2c9804b02d10b2617d82c90773095c5c942c997265c4c16483b9069a176c93543b9ae260b241dc8fd7026a2182164c2c9069a5a6a164cae1160a2ce40b28f69215e02e44e641019a12347c1d68cfa813f012475c8ebd2766475a024c0490202042404f940b0a2e115c24e84c9089e047c8db91df27e600d49db8f690592083c09342c9823e00d49db8f69298e015c85781271ed245e432586890cee48048c0918b21da5b142b48826824f02fc88d409f8202049ca7f812702020124164911b04920b2488d95d5021234bc684899b133a32fc6418339267a02f48b788d711b63f5c944884f013e02ac0528227258e345405f8d2d1e723da4287874719f617c41fc868c8593095c164820f22de0c8c27a42c984ae075c7eb84f506462bc4164916f229e082485787f90f7b1ef403c8f69107b019c91347f98dba192c1eb85c723021aac83191ff050e0a1413c9179231a402c89f868f0d5913d65d68a8300ce3da4133d43325e10796026802d298e11349db41278202012413381270ff207940a08a9d14e22b0c39084f5089a1ef227ac09509ea2aa2093c1e5024e4b5c6978d09197e0cf43908a83107a113457a483d812a345427ad155091e32aa133c10100924ef409341e5824e4b5c5ac412798c613d488d839b078e099c87681e5107a))) (q (ReplayFast.packedGroup 6 0x3d9c77a85711e8d034e239873701a51eee907868c8f6f1dec5c14731850e1d62374d76118ce570c63246dfac225ab4aae8dbc8d2302fc77a82a11ece3d7c2398bda8c8701a45e0462f8c5a20f40348775178518b65178775146d18867598ea308e638222dad4b1157d16a6012821503bd161613c83fb01765dc21fdcfd11f9a3e3c7ea8fbf07771cdc2b842a19ec61cdc7b3416f82de16a214fd5bf1855085601b93be833f08547b0819f228d08560d181a11e9d077e05f977082cf1dd45f5409f8b361c3404f414bacb63d3a029cdef03be07747e940439ec202ec7e740258faa009402190390296059c10a908d2a0a060488991071cea39dc029416782ce052a10ad4250297010c79d80430faa40e40128183211a0674889922b0ac5014e041802d06ce148445683fb08420b741fc8053009a12c411886fd12aa23aa096c1cb22f5010e0128043025a052c80b95052002416a0a5d425008504b6012819702fe509480090a6818b014401680c48097012c78081a320b5012e0cb81951ec1010e025812d00863c02096c04b004a0654bb8404b804a010449187d480835d740ca817f1e2d0096002802500963cec0b3802d222a445c32790390ade39d473b87d50106055c2138421085225b41b3911103ae00ac10a812d1f6e16143f5804100a21884889802129fa47042c687631b7a29142da84472d5904b681c802b03ae4454327856f0bae39d473b87d5010604b410d908d29fa16443b1862d0296226a10ac02d0d1a01043e287ea82cf00b4ae587d4829b0f5c22d404b8c5e00143de84f5004a085478087bb0faa020c5a58e1f06ce075c82e842720b215b41d085d71c42387421484210822086c09694fd202e1d8c321814d0b2218b482d889b113216d43db888110fa1ba436f86e302ce012c301829f05421cc434842159696109c27a87d50106072c7558f6322e600ac2ba836707761fac02082150d1a53f43b18bea8fd70dcc921826887771f540418b4b03963aac213917308521084208812d04d2190c8bd83af07ae55821d7c57500560ebcb2e83ba8f8b114c9db47c3a7520b823dec0250faa572c0168f0103963d8a3ddc0bd1f311d1e2c68591214d1a8605e8fd08c870fe4ab043678a420c32012c005004a108421480bf222e0d9c2b14621842a164e4aa96288b0b0e9c4e04367a22a193c2eb8e751cee1f54041812d06ce42320a5c7eb02950d9e2c9830c825b204ca998621022a1f0a012c005004a04b481c9115222e444c011856f06ce16343fc926507ae0f7c2c2911886cf0d9c443412d8faa18bc321804320ba416c2b295cb007241641ef9581110a4894096892304d1190e3ea81cb22f615ac0e595cb006a00e4804917307be009cac04621842e50522c2c585222100960028025017e40e488a9117004615bc3109115222e193c2eb8e751cee227488887d50106164cae59629061a25b401a95a70a3a145c7fc94c101f22eec17085c7180d18be8c181cb20bd18869218fb68b2716440eb821b2b3a1fdca7e42fb82ae4764b51426985f6405a012c2690049158e05c8fb689eb197432b918287674d2495443739f6e072c7e842fba11a072c85442698faa48ac05f908c808702ec7cc4025817202fc7db400585f600940218005230e158c8c0856508221294876814f0bb213d483183b3243247fc8c69179074209a47b48855215e163c1b94269a3fe45e40c881a51eae42bc8a78829128e0a1413c87bb201644fc4d68268876713d483184a521da176420886211ed22154857858f0b2647fc8bc9219231a215485784a521da075c64682111fae01f43ef87f50ffe20ac0d683b30f7a26b2310c621215e12948768411084e45e413281e91fca3f5a310c20d0b2719dc12d4563804a010c8c3920f20c613d6b7284a5840e425a21ec4a51ead009617d8024885b1c9c087923e80df096c1308c8d071a08ca012d18b0086001420891870bae009403790ed029e0714831920f243256ec8c0918d23fe158c2c69179074210b4a128373215d10b68bc83a1230e462c8c0918d082250948579725085a011c6468fd680df461c2eb841100de587cadd920923fe46042a285630b0e42bc8bc858d248a46340a683a11fae011c0fb842d06e7063c8a7828504f20dcc805442d829a19342c685d72aca5ccc3fa887d10ca1a84301406fa30e3ae475e90630ade020c290830d040a08047eb90af200246040c2806f084e45e2037c02b248500968c591870bae00142088f69085a10f4876814f241e46042b2858d23fe45e4b62806f004a219c0d29219229e463413c868f227d10f67b49187008600142089209215e483c8c08565032213d2216cf692316461c002841120c615bc21690af030610f48c084f5884e01ba21ed18b0306461c0e290ed004615bc21e92431fad10f602182052c2910b68c39063038a43b4041856f2316010c00284111d723af4100843d2302393c216806f9ed201bc8bc443da30e07148768083008608040db85570a9a15140ab8eb91d7a588429a817901e60174344885c885b10b41864373a27e0ecc347943084eb10c421287d312aa0e1c01682752c8208c213ac57702ae0e1c02895f5245600b43e9811704e9010e17d804283c700c4b2040438b26010c90f8005230e46042b2911b0cb600c42088eb91d7a10a4213842122f2078c5f980830c3a) (q (ReplayFast.packedGroup 6 0x251e01283b30f86483c1ea47c3800a009401483b30f86251a4bfc6e30e6e31bc04d8d94928f44548898565081e192c73a8e77212e42fc4bf8fb7128e287c3ac85230eba1c8c398858723a6441c375954b14b242324a3cfb7217e1ba4ba381ed012e167caf395b7221e4b5c79d8947220e1bac0d28ae492ff444ca71897f073a0f8c14386e322311f0e012920f081d0ece00287bb004a1f0c31c83b328960b823e1c0250f8600124bfc2252d9e258684681911e751f0e3e187f105c11f0e3e1837291d71dc45a948658dc61cdc6d981430b691fae69f8d430f0e35123ddc15302ae1f521b9c7d50bd23d32014c37300511bb671688e286e71fc41b94585838243521b9c523275235343ea4197832e05fc0c5905a832f405c0cb90a6808738947684029804a0014014804306e614849ba824d048a059a2b4c72d0eae1a6c14843fba41e486c17486bf02310dce04883fb09ea0dcc90d84470a8648ba27ac4470c890fee12686de80870014014804325161faa134d7750e2d010e0148025000a010c1b9838904d218a41cd82270dbe204c0ef43898afa48b21b9c7d50bd2086410e8373070a09a41cd8628870b16542e8844b0c810dce36f865d086e41740bf90a884df0e6c5dd41dda6ee1722021c9850086425c91682690c521b7c1ce839b050a251c17181dd2a52076441140438faa499c2ca804304d2204c02586ed17d509a632e865f22f5010e36f82430dd100a60128005008600a41fd403f8b1200fa014c0910052052c31d86390c6a01dc134920f0b0909a6048814b07aa00a20a5d097101a486c2a1854508921922014c08f0122115429086dd01a60e2431c86350052483c2b3813f02320a1413c84f50296513436c8109172500a61c4863b0c96091433784270faa09bc1c280291b9a15a4134896106e5191e26986468d3321941d68e4887f7010cbad83fa8b0b51142b3c153256113d610e8b1d03710fee012866f000a010c1fd80370ace134c049801123fe486c2c384f50e1d159e01280430ace1612323c6472e951a462988fdc8b0b010cb7885848c8f0a1c98d4585800a0e261c4823b053d15ee9c091de81a715ec4f989ef0eee034a1fdc40f0faa087c10c866f0b0a115c1c483fb1c6d161620785678c765bc422c440fa12e1f52099d3810265034e2bd899c8087010c002802501a6115411d86e908a60e6c113807903bd0f5620187d4870b41640e5917284df04b482d40d388aa0b82021c04304de192c0128005081e18ec31c83850986077c01888132a5e22b41ea845907ee00941ce839b050e251c1a983fb050a034a1fdc0bd1f9e062c7d040d3800a313406980bd09621a641fd44c38cde00921c2c005004a09bc0218385081f0774af881df10261ba4aca81d883bb110497d92d729820e741cd8823298e0134143823f2bca0a148b6869083b307747d481d91f410e16113839a83bb077462e404384de009400282e108ae103c10a800500f2484c0218287050a16120a5ceab03820002021c19f0296010c1c286eb1761103e2ca857d0b9d09be01280050faa020c13785e92db60e6a1b9c3731f31100e10e839a86f35164a30426f85c20de4175845729d601e43ea85e904de30bc2278649043e077a137c0ed0a2e115ca7593f300f214b404181570cde113c2c58077005209bc14980db01e6008499984950932126c02f82c51cbe130a137c26b04de191a1bcc2e108ae53ac03c87d5010617a430f866f0096113c207802908061a7c6178649043a0de45d38bab174a2ec49688ba88807145c0418295051e046c06b89372666126c24e898f05860c2434d827681a73a9c71f8df70ace3aca014c5e90b3e3dc2012c02901a6144c002802508061eec9ba87f108a2445488b864f077a408a069c7bb000a23ac069497b9dc22eea069c7bb0806001401287f1222a59cc1ce920f222647cc0694029800a1eec014928b11d5252e5428777158d23ae77087ea91c726844fd878313d1225e3ba91b28fef06940c78f3b0be642323f5cbbb05d21faa014c7bb0806445400291170c9e00940149113112e0ef4398910726161bac4718be6877b47cc88c95d90fee0ef4471c6eb1a620b545624897a22a59cc3c788558e620e723c7d1f32bb244621dec287220d00a63dd802926ee1742014c4030f7600942be8005222a1e3c1428029050e0ef4888478f873a59ca2b6c78f10a9034e143911880530a147fc856d00520a1c13c911901a6440a1d9c2e107661fee72189f3133a1df44f546758b221fea201c7bb112e5c3c174840289eb12ac9464403800a009420187bb112e5c3c27a867529d60e6c01b808f050e542c90d85452db6461412291f48ceb13d401b950b048a19d244dc0af00aa48ca44bc39d0f765c3a1dfc249134100fe01f8483077d1eee3dd802491031dec5b7486b8eea51f2433d5d718d5059e5f4816717bd19d6b588bde8c5319d4314897f0f1236f2432d66519f51e3e3c78d7d0eee35ea3c7c78f0f06361242acd0f1a221dd4684483d899a147472e47f98932110a2dac5b5159516a625d972686f30de476344038ff216a401280050d1a13d401b95cb102601c4b2095e900a6100a409d37700f11ffe93b86d30e2e12642d247f98b52587c01247f797d22ebc3c48be68fe3287c3ac828b24791fae1ce8bba8f8b068c0c490a680ab015405747bd8542) (ReplayFast.packedGroup 6 0x100e29f818503223c02150d18322f641748738f63215215ac41341bb816e0014012840317164d940dd41e5929a2bea0ddc6891716079432385f70bca06ec0ee82a1071a0a94337813d15a10a86aa18e6b1b920a820ddcb8b0c8e17dc006817502f20b9ca2485430b465d2c22c93c7081a13340498035051a483415981bb076607c20ddc68f037645ec82e819d1ec506ee01981bb0d32574462346998c021dd4624468f96f60cec5bc8b81231e2dda323d2d702ea5a5c0ee83c683cb17943448b8b00fe0794925809325ae00d4aed864703de0e347ff862d1cd614fc1bc81eb030a40a2316c62d1469191e1e392aa8bcb179432385f68cdf0de429f818f03223d3a323cb8b0dd207740ba817925ae168c04b809b0c8e11345a788eb16a1191e22c8443081a18d627484fd0c675cdc04945f78b6e3f422f2cb8b00fe492c04992d7001600d4aed86e903de0e341a8891c8807096401243d58ada0f548bd8f6322e60f7c34c966508061ddc6ac43d5806618041ea45b79f3207147d4456f80d6019cb328b5a8acf2f8c5f88783176507c67958f6503e23bb214fc29f2b8e31943c18c7280f701eca6345418286289229fd05b1ec2060c85343d587aa100a29ad1711ebe064485244c382862a2a1e5c3cb0c5a05040a18bac87972f8c0a38bb283df0f2c0f790ab03ce43a21e5d0e122d607ac8514379a14e405c0cd909a83df07d40f790808543459c85181911eb902de00280250d12192c04195cb006a00b401c83cb04ae14d44989629054202dc8c1917b20ba40247b1917321521d1c0c880278ad60f7c01385b68543043c5c582a12496103c24c84ab06f21c5c1c6945a881f110c4b4845886f31264255871704fa1c3a150c2e92df902de01280050796095cb14808323b624c434495cb016e001401295cb006a0a841c682ff05190a8601c802d06f21164a5b82a086f3110c25682a182620de205bc10f04ae00e401680351716496c92580b7089a4b5c1a896fd274e0bf413e840f0e6e1804150917722fe0f7c3f5440f881e36dc6ce8db328ba4012207c143293a16d21e5c6892b9600e401680350c9609640eb8205040608041e5917b20ba3d8c8b98fd104de42a21e5c56d05c2192c2fb8601079613a40468e31089a15b422c843308060f547af8fcd20b245d44c590a487ab1a641d68d9e87970f5422c94b707950f5622184ad079704c45c943bd8da616941e58389879e1162111c4e9023d07760ee90ab210207c47d041dd83ba25240f58fd283bb43a40fb8fa8806741640e290e28053405c0e29080804b00140128029007e0774019822286e71c8ca1d85e484471d64111809112da1f542c3921a84470e2488985150eb2287ca9c91150cb214543ae87270faa40e41b9821f0432088c0eb8fb7211a0f5c35543898a2a39dc73a8a1f23a61d642ca8641089649d48de403383ba00fc014800500660092137c3df0d5500ce22a87bb0a2a1d74337844f00ee444c22b864b0e4e1d6411185872692167c35e92132222444c3988079220e3cec3b586eb0065088e137837283bb00fc28b822300520094002937503b90e164a587730f022a220eed115070a07748898659077907762ca857d03b90e1688a87d507120e1488943898cb247cc314911929d60e6c617821d24cd0e162f48384844700fc28b91e1007e130c22a84570052444c3259115004a0014111826f24264444a75838922320a1c88386eb0fee2f645e683ad177d0e2637187370742256c6c0426f83ae1f5481c8219043e53ac9f9908d1f6e444435583df27363cea111c51708aa113c22b91150446484c88880791e760f7c1c4826f07431b8c39b8d608713132472e426fa23256d46178648844744543ea90390bd253ac9f98649222230bc88c86e30e6e25fc29f8d811ac2369c0a7cedb1b29034e8838397031e088c846403f87125d6c20780d3000a0094014838904de44543dd86390c7618d41ea80770ace001488c8737023200dc889856500ee192c36e8e751cee00fc1eb84d308a61c3cae584ab0da642fc2c4814f0bb244441fe83a1018a42342c785b3110a221c2a0882b0d1e250c881827b1ff100fe01f9111050a09e47fc85712205034e1c4975b01a6103e002897b0711034e1c4975b000a009401480d30711052e84688bd2205034e770826f006e44540a5803701a6191c22696310c91034e2b680d3007e116441e91110c6e18cc34c85671b3e44641d68737080759946ab43d5805200941c48005241e09be36e91150f761f5481c85e90ade103c0eb8219043a087c8468fb7008e0f5420191130b2a09bc3ac86b90d66386438383970dd9100e32c840287ab1f542078219211a087c7db804703ae445481c856f0dba1eec325840307aa444a201d5052e650f5631d80770c72087404185e90b8215840dc810f23b209cc18743b3812e2c5a1c4c029000a00941d983d52ce621541ea9673222a0e243c7911287ab59cc3ea840307a91f0e0c18f3a87ab1f5488a83732752499c36f85950cb2444a1d9c0050f7600943e186390c6a18ec03b802907660f544e09115128e444c32589a110ca42fa4e0ca430eb121962b289c11f6e273414388652231273688383970dd6088caa5908c938300dc1128227211a0e5cb2082871e7644640c886e32d9126860eb82192be242348ff841108a6444403c82651e75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec0f7803e87770dcc01280a9035a077401f85350742083c174839903b907be0d681dd05d23ac2054c3f9015106b601f8055004a00140f781ad094a10dc36f8d67087a07e68bd864f22f902a604880750152117a0d6c005004a07bc0fc83bb035907be01f8055004a00140f784a5086e1b7c979815c83df00fc0028025035a07bc10983bb8ace10da0f7d2f302ba10da0d6c005004a1b7c02ac03f004a015412d407d83da07cc01483d50a6a0114b9940559dc200144b68029004a01f402a81ed0cb241740c2843680ab00941b985210eba13c427b896d011e024453794f50ba24cbc9798597088a0fa429a938100aa0e8203ec1dd007e075c002837312da00a43978411004a1d141dd81ed03f20f5415b81f30b1e06142fb838d00de07bc82e9029008e5d542f288910bb201f409192250ffa06b45b4833902d90eee002802506e61d144b68a1f0eb214841dd8c8d25da07c21ddc5f725e60ef21b9c5f5007e0dcc1dd820d041600dc0128093010a305a1ddc373006e00fc9078025000a48643ac8b8b04c20fec21b86df26ca359c1dd8649031e06347b04649a29219648a346358ca619648c143738bea00fc012845d08c20f241b9820d0416305c05186348c6700b4ae2437386e617d6012825b007d0dce5c59365007e00941b984a5040a572c60b80352c390dce01f853506e63f941d04373800a14d4012845d06e605741d080ab2a850ebe86a9149038a41221b9c3af03ba2e2c1b98025000a4d940b385a385d207c21d7cb8b2d8200341b980250a461d643ae87250d7649dc9ed936508c216fcb5f4373804a001401f837304b6118422e83c9086e0ebc7f284a50acf00a42fb83bd25e607b421ec659030a41721dec0b90a690ebe05192f102b90dce1b980250dbe00121d0c0b90bed0dce01f85230eba287c012825b000a2e2c1b98567086d0dceb60800d08ba11841e4852306e6028c31941f9991a0f5421b41dd804a00145dd8ee103b907c60f89749213507c60f881832e2241220f8cf0103023d3a0eec0252ce600120aec15d0c9e417485481831ec50576855905f03063d92019c6dd087a5cca012c02508a600ca05bc2e9056d00ce01f80b704ae00940478091000a0774ae28033241e103c90483fb243247fc90d92d70892150c2a292030c921d6437481f107663f347e78fd507423f42019c025007e02dc0ee8257077a00ccb1481bb069a59fc15483988067023c00280912b8a095c2d1867703da07cc12b84110c96112421382a1006617dc7ab83df105220bc434889506f21a640ce838d20ba417c0fc905703de17d40ae437996ee026c5dc41efa0ba40a42ec860283bb00fc33b803f016e095c01280910a420014347837907f6486c37484490a8a151c1a08421284e07740f780b306a2042439685011c7e00040f58eae86f300fc01280b704ae023c3258689084e01e420885a306f21cc41b38e411c463a941d78ea88e6338fc70f8ea31d4e0ebe1ef83ae8d1f095c047864b12da1d6490c8689084e01e41bcc41107aa0de42d140b7807e19dc05b443d80f20f5205bc02508a602da1bcc1ed005200cc0f9858f07be10f215bc379056e451c0c0905a816f009401f8259089201dc0478091016e0554104820b1726042409940b7804a01e401f825903ae0ef421380050c9602dc34783d524320eec08c82e08d1f0f2c00240b792da1d6490c80b70065168e6ec8dd706ce14d22d0d05f038a43a21dec689007d0cee5db806914510a8602b94c6816f07b401480b705420f7c7b140b7a4720ef47804033806645ca012c0250cee02da0f3c1e7067515ae172811887430f7c1d043bba3fe0a1413c83ba83e715942b5905c83db1a3c8bd41e783da3e840f38fa883db07cc0f690808a6b3c047b183bd838a3caa19dcfcb214607a487042b78a6a0de205bc0b70eb2486405b85230eba13ec9d48025077a095cb498b8b0d1218bc323833b02ea05e42d1844308b25a6c27884f7071a0adc2d083f70cdf1a64aa1433b84ae148c3ae93a92d2618bc3928a1f067518be5c5807f2496024c01a94ac86771cc45c582570bee191c31785e50ace0cea317c0291716095c325838d0c5e047c01a866f00ea0f5c29f95ab031e1a3a337c66f2b551cc60ee807f0c651a6634c905b1e02069482446998d3206640cd8f608d572dd45c1878316f91a668a3819d1e9d0ef60128005016e1a241de462fa09224648a443bd877a148c12c820904161d7427d8759172604c4a1284ad08861164a5b8c8527b517968709057038a45a22b7ca1f25d90ef60068b8b2d82148c3ae87250eb2159c70a86b9077a38622b3d36507a914d60c781852091103e0bb81750a86001c90d42699b3e392205bc0b7004a001401b95cb1716024c03f826904ae486c1fd854302f207743744269816e001417080370126021403f920f23fe50cc2078499095609a21ddc5350f7a159c0c8917b22fe401c1dd913a8acf42a48568fef077642520fcd05f1f3207e482b44038ade18bc2b343d5880622220ddc17502ee0044a9e40b7800a009405b83d5037500a601490a887ab1a245c582570c9617949b283d48d1f416c0e290e48a7f45ec82e86ab21510f562b6853f05c2120c9f983d48bcb192c34482570bca0824b4b8b928bcb15b4170820b00fe32340498035007238ec1ea853f87ae0a8401486010ace) (q (ReplayFast.packedGroup 6 0x41e01280270bba02dc2ca806f0c821c44222810703bd167605b806f004a0dcc2ce802529f6009401385dd00de16543208711088a0dcc05b8107008102de0378025030e168c2ec80270bba180c05b825b2eaa550a301c583192a18522ecc06f04c1168e0378025004e17742bb85950e221904222866c830f0094013806f030d1676a7d8196830f10dc9a694fb07aa00b421583ea81a7061c06991128777557c0ef4275974a2f0c3c18bbc83df04ac5c941a18212254a0c5c1bd21c501be012866b004f07bc01385a30049009e13a81ef034201bc01280270bc6055cb398bbb11c616745dd8373032e062c018950a83df009c012806f0bc617640f78033077618522fac521292d07be012802700de178c3e9842b03dd176603782608b3b5b842ce41ef8c2e15fc962416782ce261c3be87831af101be01294fb004a10ac037827503de065c2b3975b07950eee17496e080df00941dd806e8713148c725406f804e537c13a81ef032e009c0ab8e150a360094b6085e302ae182c36987d3078201bc96292770e121694b6183888b3b1ffc08c441f8aee178c0ab85bb0da6486c2b092b100121a7452d4275804a53ec0128027083e396413a441f883e09d401380250bc6482c2bb86150fa619c428f92c3021e4bb41cc4599869a0d4c0da441f804a09d41ddc5d9004d0e5e93b89e484eb16641dd8397004a15dc01385f50aa20dcc20f95bd0aee178c30b970f1cea09d220fc59904c10eee1cb80252ce60b8430794df004d0e5e3018599077601042ce8025004e02a42bb85e30fa619c43938617072e147c20f46038b320eec02083728bef156c37645f59776178c0ab8617056e1bb48dd45998cf600921ddc59d004a15dc01385e302ae19f4a98920b0c2a0ea415b85610b7e16641dd459d8b3a17d402084368beb009401385e30856482a2ecc7d31c520e1a2cec0250cfa16742d1ce59004d167601296730cfa010470a41a18342167221ec07f2761062e21e818b2119167688b86532225068632b865f22f9062e21e87c51e2d061e0c390a70342426a0c3c1870316451a22fd4a5157d009e01383eda9f600921f4c86707d21dfc82943e998ce1e2c6394055982e015427484fb24ad0ade3598fda80ab185c2f08c16804f01541f480270bb25cba013c02700aa0fa411581d7056d0fa602a81ef04b6009c21b82e9004e01540eb8399056f0f1caa1406f823215fc3078605001a1ffa02ac06f008200b40cb95bd07da015415b83e908be38fc0bf8e1e856f065c979804080ab009c037839c805300a40a180548053225c0144127abda1e443bd8ac880df00941f6806f004e10142d18c8d024d01be1ea806f056d1016215957087db07bc0cb80410b3a07bc0208025080a0fb42fa86e8880b00b4b20822c87db183c302860b0d0656f40208197001a5b045c5802d0a46473c03a94750b7a170c0429349251d009e013837307da009cb398041005a5c3c1f4c197008256f473a908d2072117c202402787da009c1f486ab0bb308ec2ec43e987da009c1f4829f0beb08fc2ecd08d217e07ac88b43e9804a0fb40cb8041004e183c2fa81d9005a2e2c03a85c70085009e2ec83cb07da08b42ec807f0c96009430786050c1651d4b60800d007200d401685231c2a0fa4a8885f70492423481c911722223cec7fc8591004d17de5d6811f027a042456b43e98b7630c49cb4197832e4234a82911280830fa4020908c8bb30fb411685d900fe55840168453012517d6307807f25e217661f48e0b202d0dce1b985d90f2e1e045f245d997be1e0c5f543ed83de0982093c57707da049a20fc7070eb5049e09383f90777107c1dd41ef8d06009202ec05d2c41014e0298d70833f067c8899107034a3cea025c04b20723cec0ce911280bb166c76a805d03dd158e7e881c11f51077ebb981df0ac516ce02788c083b30764ba3459d8b8e01e22c7cb7f0f6e2df22b3d5792aea1e1c3b88be48a7f1d8c0fa867488bf1bf438688ad26b601e221ec8e7031606247b04405830205fc88343e980821f0c81c43bdab76587c2c381188777110c22f43a1834a064484d41679a2234243bd8d0c815302a40b34373975e2eb43bf8bb4806700cc36f41f9a3a6167432041f396fa2e043ba8b8283df016c42e41dd88be0f4423041ad84060e62054d69116e22f9203ec59b13a500fe2be81188053050c5644025807e00941b9802904c202441fd800500fa0094054803282bb04f450b40a98fe200a203ec03f000a00941b9802904c2024490c83fb0eb21b7a014c029004a00fc03e820104b501f601494250a6a009401f825b005200fc10583a080ab30645608773158500ce01984051b6a1dcc6d940338ef21e443c28db6805300fc012825b00aa07740128005007e06b40548029094a00cc31a81f8806702dc0b34029815206b436e803f03ae015400283730822009401481ed03e6163c0ae82130bee00cc32c842720ba439c8b9818500561f7c13287f50a6a20ac7a48078806700141b98029007e009402a81ad0dba02a40ae82130bee011c10881ed0b1e07cc0eb841100fa00ccb99936507ae061402785b30a7e40a48db88870bb2520443e886b0c0505760f6863503ae01f403782b702cd02a601f805506e6023c0488025000a07bc0ab84a5040a0ea405483bb02ba15ecaa143bb8af6520444b947c83df) (ReplayFast.packedGroup 6 0x2b60568934939f16c4a3349cd85c60a424e0c9c128f62db24e0c77b0efe2d924d0c031005e0a524c5c6bd12e92206b5787871101254e886914e87cf01ac1f341ff83fe4c544a9497fa7c2584c67e497b8e1621e24bac1592659256e4ad878712b61dd465946b386ae1aca0fec64d0cb607f24b6c1590a96054c2ae86c9051d25766a68dc092b732d43bd8cb08b6b14cca5185b492a71b441a18b9092971dd46454949950e1dec545488986b622224a3c4ed2591222608a92af261e09aca1a486dae36453a42ec497111120f642d885c8ff71fec41e459f8ef2167a388c64b0e2110263b98a3a81a721b406944078812101a1fdc03707f51e4625b932a85ab0b543c840258ee200921f4c77107d119963bc86648543082c15049438f3a3252164c42f05912356a4b88d49233023ca8f41ff868607fa479cc5518bd23ae055807727d523861748032902f0e541cd82e90f59000e001911a84731dbc001410583521c8419282390c4a4ebc46b88db102e4c4c47081fd020a503a473c6cd1f49238e124838a8c7718ec895474586521d1245ec339067a28e244fc14114e1225e0a181471511211e7fe912508e644c240ad09d2032066478c480182822b02270c1a90c02074c4008807102a211cb7984e12c0d2256722896a91231e2c2848ec1161908de0d4823729da42f40c0907a91131254186969323e1221e0a08a94910b0504506487f82822a8a43ed3fd15a921ae25b9704849f093c99848699ac61dcc6ad482b950e20ac562485b8f26216a41ec83d1589219e262806926d9219668187731a01217669c87731a6d216e3c287791a75215609a8b64907b1fec565877315991ff63fe8b6a90632d945b3877116d120ae3c9878115991e363c68ace905304ec50648279a061de467f46ab95fe1aaa3ffc38515151ff65b6877316c91fee3fd8acf0ef22b1a3fdc7710f0a2b223fbc6cd113d100e28684028f2f1e5c56547eb82762dba3efc5fd0c022d0a3eec13715411f6e049849300fe128c8ef47d58666422a3e2c7c5002e4c7a3e2d31f2886001c00a804d0af51f0e63f82cf174d1ef69ea88a08f7714a44e847b7943a00f45524797943600f4551479190fe0b3c643478f94ce4cf45294747a70246da3a2c33f067a2bba157c2af1a711cc62a294d28e2330843ed470d95ae04d451246eda4a22c8a355c6ab2b36322a36fcb2f068a3222355c8f30d551aee533833f14151ade36794468d6752cc62946aba85e2c02347c59d1ded19d609d8a0e8b9b173456246498276285a323c6232da622846ed460b82822822301c62b155517de09d8141142d176619683331615173650b803d153d167e19492708b3b109c75a458f8276282228dc74326ae25aa28cc141159510f60a08a1a8807143c15143ed8282284a1f4c4b90d4e143442d4397826a2cb2173c87f13b50abe598803d1a2109d65a48a0a842f050450e41f38282540a0c5c1410276280a0b8c14102762862054ceef1dca0614771409d80ce01ac54a406facf628ca013d0131785009628686a7097242da002c005000701bc0128683004e000c037820b04b501be0378c8d000501be013800300ae01bc04e8ed501520fb402583ca8153009c001809d00ae3b540378155004a53ec1c3804b1c2a0dcc28d83c10316531c2268274813b01bc0138003004a085ca7d809d05c20f2c5dd804b0b8e100c301409d804e02a40b8802500de05540f996730ff602720f9c027015205c4012815503e6183c302860b2d820e5a0f9c0a90dae009c0b8802529f601bc0aa837300962f442bb85cd09a607cc15787072aee27920f9c027004a53ec037800306e6085cb8786031ada31a2054c02529f6009c001821700de015c0aa963b2bf6012c70a83730796146c1e0818b015209d204ec6b7268501be0138003073a14641cd4055806e10f2001c027284a009400186830139014e2a185d880070b9c0018055004a0fa41c3867b00a601bc0f943e985ce000c02a80250b3a0fa2173c02703be015401285dd24b1000e01280030d060094001860f05ce0154013838729f62e2c76a81790096167c029858e8007015412d800300aa00941c382e700a62572001c05500050b9e02a802702aa009404e860f0a360e1ca7d8b8b07823b540bc81750b3e17dc12c864705ce19ba2fbc18b00a6012c5bb94490d55027602a825b03bd015601285f70d0617dc1308027284a17dc12b80251c6a009421585f700aa0094a7d8257013a10dc34c802705c6275431acb8b02f5061e0b881868bef009ca1281de8317180ca8883df0315027602a8c9480df53ec0254055804a19ec02a8261004a38d40138055041a166c01281550752498415b91bb171620c4afd4055804a009c31a806f177610ac02a406f8b3649842bb85cd09a605542ee809d2ad219042fb86d317764d7c4ba806e8c6b009c012859b24c24b3cafd842b1715180e2d18f3a88c310ac23045d98a9a186a037c1550b361734269806e8007009c00180248b473cac0de8f00831741640c591108b3b0e1c029418786c608ba083c4990956549a069ca8305a6320a05bd0e31fea11cc87540a989a65b0a037d27718a1009e054806f004e561401240a9830e01bc2ce8107015200942d181070b3a02dc0c3806f004e0ba464a80d30fba07641f445a3820e167405b818700de065c054cc950151))) (q (ReplayFast.packedGroup 6 0xe7494386ef06360a940b181431469058e3d3839d078e156c190816503521e9c1ce823502c630f48ef80952bb607ec808907f101606643e680c082c71e9c24e84af02c51e1e5a08ce48ecb4a1c5b8831b2c521e9c1ce872f250e156c19082a50a122bc43ba871d177217c433e81190d3e1d04462929b27c62942152c55b0dde0a941b446ef87220012152c2a50ab60e3419086ef0eca0e441c692a1095e2e2c8ef844d298d1d9622986ef8dde1c0e4208ac08ddf1bbc18d8c77173e223466446ef994e2f8c4468d568ab70d341aa855b250e172230ac1991e65172611c855fa8de0c6c51c455b87220d4c1a6962917721a0c12d45498fbe15222abcd790bfe36b22a8c9710bfe17f464c454996ce17fc5a344bda8161fe44e04463a3fa20ccb518764882b1b5c1b043bf828224521d4c7030f610e962ac854b266610ac231439f847226b2094c5fd21a504961c88bb881c71c9caf040ad84725cc203bc7272d25007ea839180803b08e48b74017a5320584b8f921a801f007c071855f003a02b400785570aa2152400b8fdf1d7e01dc0928903099604a44d9892500e618542e48e3d00d23dea071c0770a661bba03bd5e5003b5b04493801f003a049405689eb01c6156c2a486c900ee155c2a896c1124a185422289bc824b27bc2fe860113d224944e2401d803e243c1df8125015a003c00e87ad0126155c2a4801f0c2a156c05686c900ee0e942a88017088a17241d491af2342469c20a839f13c226dc23983df201e4e7c7c2439f803e16ac1cf4415803e02b420a89f68753007c05685fd13f627dc4ef89b50d9a23a420a8e03097a187c438887b07524a243e7809511ee073406045058dce44c21dfc90f003e049450089e3015a27f403b800f0aae15442a487ad0c2a27e41268e0310ea2294b6084450b9226ec2d5943f225a229c5c8921b17710496056801f077e141409289fc8a0b02b43c388f8877f007c056812513d50e9e2828be6803f007cb6089270ddd0be61718276803f003c00e8093124e15242a88077089202b448f85c9002e007c441801d001e3b3c2af83a705f2260c4f489f31c7a093444887b5133a0efc8968329286e08448c9489193e6260c05689eb021201dc96b8435114e2d3c45542f980ee112444181090abe0be421a814311de24d404a88a711220cf448b492997720a2c3ac43bf877e229c12e962a923f111403b4129815a27ac094892a8abf157c487c9252d81157e056891f0abe27dc4e38927121e27a22afc5510abe156c2a485571c5a01dc007801d1d09247e007801d2c49243e3bd89fa8d833d041ef912485f3051c17c40ad815a5b0449382f92d82249c0a386c09217073c82240ada50e1bbc0568e6700ee14bc007801d0212243c29080929123242c0a189e8815b02b4b608925021e01dc12d8435250e1bbe73886ee815b003c00e80931cce4a1c03b852f074a155c2ad8521089202b4396890f2d3e046c7188e71112102b603b84491cce4a1c0568351102d02b603b84491cce4a1c056834f102d2246007801f003a005c494892b125e24cc48f84b511210efe12683be95db2ef45f990cd038e44ca198c381047102b603b844901590cbe1978aed18360ccc604432f86620cbcae64331963e0cc45874327864e0c9457e4be9821210d403b92d497cf12fc7454bdfa5ee0dec6c3496f896a14144b74bd991062f625edd4b311d65a5a4bdc97b02fd2f661a88e8f29592f460c090a6979b4abc13582e504320aea5e4c7990c1e3b8218ac1af06292f062138df2977f07340e090e521d61b9c86a4bbd97e606fc0e690fe97735b9c5dc9077038e40d25dcc1c3039e43fa5dbcfc31f9e1b9c7ea465da16a060c7bd46578cae19748d148c7838e3e4a19ec23d0c4a06a49d7833d118d2ec6102825a9747310c13181c71ffd2e86b14880c890347fc2404b91840e08141d449d793ae2b12260c4c12a4529c65388a6b270a29a25c1c71d27c61da44b8862517fd2e065d08cdd19d233346ba8cd496ff59049cc4b7d94e61de453c46038c0629224e0c5150a76116a418c45f026a27044184b7ba5a64a625bcc5af1ac12c0658087fc96db5cb45b64b77821e0c425bad3af0c4a090c6054b718f4e00125b6c16f2cad2d8e564927b1569295e01e8a5696bf17ec1a182430c4a1b446684b5b826a1f025accdbb1b0636a46b18d7517dd203e073880e8f9322943e4488d859e01b40b280791ea23c5444697452bb63baa4b7c5fb12de539a5a9cedf1d9211cc70648ff8d4e23fa36ac6d509a659f25a7cc2d06720cf45ff4b49abd201d2554cc2d15520ce460945078a0e14141514a638286298a599c5b116652c666718b19007a334a5a0c14314ed29460a18a509673050c5654b1d9b0e2e8a586c135163528e651c814328ad28e651c8ac096172d3c4bb8b6c960b04d45624b01826a1fea557c447155d2bfe11c918095eb1b343794af1828629e2572c73b1f0527464e88ca495530d0c616445f824e117a0bfc17f1552424c8e64ae1a0062b9a568c6cd0ee2514a3dbc7b7159905fe5548f0d02fe3c8a554cf452126411252ccabf142a00f454e48c1915a23040384a45a4622b8251dd4d9061609eca4b4a39827a286a4f2c13d1439275e6568a9e93a71b3438e87710d4e5664a2349d199521dc4653483196be371c5b147fd90621ff43c2877916dd) (q (ReplayFast.packedGroup 6 0x1d8652c872509fe13ec1908b191b5a1d841d18a63148a33846428d99097235dc2858db10e421b3491e80cf006a4efca40835708ba56e430f89850eda185c46b92e10eb129663b0852314c61d6c52c803505162af427287db28fd2c664f383a314c61d84578cee712860ba42e289d52ea11d865318d7707460dac3b7879d0ec129d62918d4d27524b144ea8cdb0bc615fc2b04a71847243b2532d6e10d7a26749234a6394c60e8c4f38a4519c252040488db1011e125c4de86b313c60f1c61e86451b1606a411d862b2191298e52c80db04b60e8c4f386b329012966a569480949f031ca404a4587462f64a404a23823a46c23ebc13d0fad02b60d480ad21c123be8aa848f17f5044e08980209123000444881bf037a387a448ce750386385a43dd1f701062032355d4ab0d55140e8518f5d22ca459c91c9168816f3fec05b81c10a0645ca420c4530f691fe653a831b1595155e6d9831b19c50be6087810b05f1149601a811b247e124a283c79d1ce51416135828e89ab28bc5c782d317c10e9e511806b14d101be04e806e87432df453a4383a2921b9c8bd4369838e430215cc2b909aa44a215cc1bf039a43d2119c233047b0a1452142338572290c06f80db04fe0a2c90d85831dce2bcc3ac876f0f421e8c119839124361514458857d0b0608f403083692a8651840cf82ef037e2efc0d190f486d35bdc1e3840f0ed60f8c11d82ef8a0a0bbc0e3918521ba441a177d0cb217a1b9c862423da4361514458857d0b06150c0a982ef2dee0f1c207823d191a50cc2bd423d8ed60f8c11e8bbf07423cea11ec5051ef63e0c7aa823d07050bbe19088b106d2550ca30946f05de067c1d083a7171a561a1d0cbbf038e3c92177c5f3191a4d9403c83a1045908ce521828b01b6486c2c18af30a8a22c43ac87a30f423b9c2be854304fe0ae40a989b70a0e5184a3790d305de155c2f98c8d26ca01e411983a19716111432042efa1a6550c1d0963b0a4a071c17790d1034a433a177c2ef29f2069486b452581722eda1d0c525074225622abc2f7038e3cb41778f268a4b434c0e3852505de43440c8907c8a4b0fdc0c890828a0f0e641ca87a104b50fde8c890ef038e459a15cca010a46290c06d828b2436160c3af8c3314860a2c06d921b0b061d643d187a10ede3b9c2be8a0104fe037c06782e325ae141c190839105720fdc1d3d54328c251bc2828247074d0fdeaa1946128de2efc1d385ad10f50e9ea3e83a729010ae65008a43019e037c06d827f2436160c773828b0eb21dbc3d087a30a461d7c283836b0a4a0ae415185ff11210ae690d8353130a0e4427884f70afa0b8c96b8153011e550ca3080f3177e0fdc73782b9108113560e390c487ef13541fb8445033e30fc0e390c88a4b290c14580db2436160c3ac8a01019e037c13f8ee70ede1e843d18507072215f417192d72a86518412285048a0f0f7490d857d0b060b8c96b91ff02a60dac1ca8ced05764c3411a942507fa29442ab82a30ff2141c2928875114a22442ff90d30cce23bc5ce4891995a36822abcb97149e2c645228a591122155ca7c82db226d2946047816f04b5293e527814306d6275c53885ff29f22a94507833f2281293e5e587c1270a17fc63d4a438a46047ca7d92170b0e4d1a500c34d05c64abcb8191d48f0f58143c349ff81060d9c5c549fd8472461a4fdc11d1bf916d62da965893f317a42b043158dae03cc161400f801e0c524fbc00f16d927ce00794e48d67003c359441f801e107a0b7c00f02dd0bee00782fa8d23003c348457b801e15ea099c00f026527be0078ea09173003c45c49eb801e34f2303c00f0c0d27a60078c0293c7003c52749e1801e27fa369c00f0da5277e0078a6493a3003c9f6485f801e217a4e7c00f2685271e0078c9e938b003c52149bd801e4e024ddc00f2dd522de00788b68b87003c2e149b7801e5772070c00f01c126d600792c681e7003c0794117801e045a4d9c00f299526b600793e6933b003c9a44983801e4da22e2c00f0b89256e00792b0926b003c8e74561801e1582010c00f004124ce4109716925f10044c083ad0c024e2a301c603159124ae7b486531ec1247e48f8c28924f523454a85af1465249648f8db90b62357248fc5ad16f123fe28688fe8e874cf493e8742922f09fc1854819837e2062282d1290a0a442a48acefb202206348134903921e00d4481490f839e243c7aa81811e39243e0cc81832141240e0078903121e063482781c72b1a409a487c00f203a071cac690109207003c78481c72b1a3bea47ccf7b1ec2071ca138f308ddf070c37748f791ee41b40e190f491ef073c0e3902c91df273c66685af19d123a6474819b1ca123a680b818f2091229e8a38bd120b5224644885af0b5a3552448cd531b59223617f828e825b223482d812d2225223644681c9039e44a2446d06d039a40f2441c1bf1df52106420887ba18a071c88948419082071c846818f2219210685e818f20f5202e0e390c28ff32d5401e8d9a8fbf256c4e847cda0c241d40e690428f0f57ec34647658a8615140dc801102f51d1e17f8394824b049440647138e8a589c59846ef83323cc22add63d0dc1125e0478091054b003c3a341fb892e129c38941638f4e0e747e487a7073a156c1b4928702c61d943c341638f4e0e74943855b0dde0a9418d8a630f4e) (ReplayFast.packedGroup 6 0x42448394ab136e0bb4063806506c203c4095807f006a145c2988a8524ea1b5c2688ac726660c6429e80c9004227ac02c86031d5e12c2064c46d2d7610fc3484065a9fe25c405694ab006a145c0318a9f018e2a141948109277e04ac24e93330ede4cf446b88df10424a2441285f929422b1c16692751589018e17680c7150a241c4848905024e02b4a558451136e00d40478a930f8a0c5c124857b1066485485f8f3b035606a4031806b00ca29244758221044e030c06490890f72445a093c33f018f00940638ac702ba0e8411b812707c908de53989070f3a0adc77386bd12860ba4304861114ca4c742cb82331462005c2cd82c306a61664524825b046d0e8648383a10f3a2bc21d0c0250a660dac09389d682bb031c1d08ac6818f009448380c7086a0574232c351092d10d606380250eea0f9653983e512e24cf419c88db2626057448394c30122125c04780d70af623ac01083c7012a029c301965087cb0f9401240c7804a10d4063815c886b2a7c0128775086a1d0c5394435804a05740128a9f0eea142438e86d1021e241c1a8843514920d0c46984b5136e26cc55a4435920e2fa421a8ab51556225470143a197b2285c09e8024868b0e841a280ad004a2ad4b408345015a00945428907156a1b5c2fb94ab01e2477c06c80dd00fe479402c802087cb4b5c0ae43a1956a0d149e780ac868b0d140ae4347990a120c3da4345a5ae0cfe0a38a848243342c6568d3081eb53bc3618ec281d70eb4285846510d6471c41f884325ce215c07a9236804b0e840569287004a1fec07581350ff903ae3b7940b093a4a1c3fd94eb26ee145c96b80c729561f148db91df25965ce40678357078e5adc22380eb1b7a36e46ae8d910fee33aa075c0e701d636ec6af8d931b4a0b4c5eb85270d4e0f62075c77119d221a46c7831b00d2365a012c3a1015a048401280eb142e241c5648ac725ae031ca5589c714e6033c19f833908a21a3c5b1433fa95600d400686b315922b1c54f8a73149222f4081c31b09c103ae9438ac4804b4a1c01280eb13ea36e45b28dbb1afe271c063874319d103ae01286190a2e03ac5b3854916d22d0c38e810305a625c419f8b1b06362dcc07d80df1c022d5a19fd4970dea0e8a081c50f13a62d5c081954d1635040e28d8b4d08961a3a075c517018e52acb9c82d3001a2e2c01a849d01d6271c4db8c5b28160f1c1c8838f047642f44a981c7221500969438451004a356c59b8d5d018e52ac16980cf292a1a3c6a7402588a201a4223833f02062d9c5b4802505b62b8a012c6cd0a2e16745ab9453004a033c18d94971635040e2628069250e4b5c06394ab17ae039c16980cf084e040c35788bf27d21bc434f8ec323e90cfe262928713ea36e45b28dbb1b1e271c06387c5078a33a418d8dd50f7504861d08135158e048405683e5026a123423c8ac90a2e0cfca4b8bc1156a29cc28686a70636582c93e94c8867f0f5c067868f16c60d1c1a2833f149225c4b808a72891b02b423c8451152511e605692870b990f969438b04874302b428b92870a5a1e8c96f8495093a105c1d086f307ca215456243e5815a145c3d192df093a14b424a841707421bcc1f28b0d14e50f9605692870a2e1e8c78f92df093a14b424a841707421bcc25984df07ca17345648ab5142e111cb058aab11ae236c1e291cb109e123426c84788de752b4b9c8d4d085624a21f2c0ad0742137c09a806925be12743d193771e3e145c1f2973927e62d0c5ab83ad27363de226fd2df093a1e8c9bb8517152604d459b83e52e710e8605687a326ee1bcc1d0813515250e8605686f31e3e56cc05686f3250e0e845824417add24eca1d0c6f3026a1bcc40b883725364b7c25987a30a2e2b2423c86cd10b247b4422887d25be126424a87a30a2e4a1c2968411075a27049d98761082e0e8408f84df067e00d43b68093277e442241bc84909b2142c09a8a9f088e502455548178de620dc40b850b026a21f654f844715564c8c518481790a64b7c25987a30a2e04d423cc4790d3e1d644a3811f0856033c91b8a9e88f3260423c8a9f019e46d408f46f3a5be12743d193771e3e145c94386f32e724fcc5a18a17125a2d945ab8b37075a01a43b0923d14ea4e6c0678f2f1ebe4a140e386e3280d1d8650f901b128d1bce96f849d092a1e8c9bb92870a5a111cb7483e515922b141d08a93142e2aac3b091b687cb14b496f84950f465ba422384b3093a4ddc78f928707ca2d946dd8da11ab6363c67480c7236e14a423283c501ce1b4443e83c687cb14b496f84950f465ba422384b3093a126c24c93770a2e0f9496b80c7236e04248ef8bd705a610ac2108357078e263c04a96b70eb2531c00d823b0e4a1a7c362805713c216942d386f3116622ec94d87cb018201a46a38d5f15aa332a1f2c52d25be12543d196e9088e12cc9bb8f1f250e2da45ab8b37169a2c6c366846500d21fdc57b973512e2039c3e083e48ec31fdc1e344e1847613821d1c34d255d02b61d180ad149d0cd611c914e815b02b41d189e7066a0d3ca40936b092e117219ac3a3015a0cd41ab9480866b3384a4087611b5e0e8c18d8239015a279c0848435092e362c28d8d76815b1d846d783a318c208ec52c8b5d102e3384b14831b066a02b240bc35104b6205a52cc13515791d864f38761157a51fc522c9b72959)))) (q (q (ReplayFast.packedGroup 6 0x70c24980371e190efe56e8bd3007a2f12196d76702e10b6609d80592ece115c3bb831d03a72c5c7b740598ede016416c81a7065a1c741e1831d0c022334402824903a50cb616c844f0f4a1e7c1df801b00b21dbc22a8457021e145c08f80352a1a04ec5b58afb16a2239c59d42d98a661dbc02c83e9007a1e7c00d843d00360b641f483ed00b214cc3b7803d07c20efc00d832d07e6037ca9443f38d5e2c0a1f6c3e9077e043c28b92e506d90f861df801b07c2006c16c43e98f4a006c0b843e186424abc57543bf803601643d2876f0a6605c401e82d90652182a16cc79f0a661dbc02c87a502e200f421e8457077e1a3c16c837b25ee284a1dfc0590f3e1e943b7853302e2115c01e868f087a361c1f6413789d6381a02cc01b08aa0164151879f0f4a04dc5a28b47141e0c745fb413788aa0164151879f0f4a1dbc1df83330a660f8409b879687c359ac6c343bf88aa1e943ee405988ae1a3a00dc01b0a2e478422b80592ed6221c1f0405980b2006caf297670ede5dac1f084570ffa52ac06786a7255a12e48e58857116a232ca4c8d4106da333c93f8c8e86db49ec1f4836d15a1016600d95e52ece1e7c3b7976b07c252ac01a851723c2115c22a8d61137235146b289b70d9a0c8406b83bf11d627cc61d91551a95006e00d95e52ece1e7cbb583e10a2e478428c94ab0f3e1dbc22a805902822ae21dfc79f295600d428b91e10d0a19fc345881701060924406828b050a0bba02cc0590282244202cc0cf136e0c8443f850b246e0eb40a084e3159d006eaf297670f3e1dbcbb583e1295600d4067851723c2115c22a8059096e006c35392ad239622d43e286cb01ae0efc1f9857a877f25b4163941b077d0fce01a80cf136e27cc190927b270e297c237401b80b25794bb3976b07c2115ca5587c5089e0fcc1909697136e19cc34589b100350fce36594ab01ae1e7c01a80cf0a2e478422a876f102e02541f98d691392261c1e288eb0e3a32ac6224817a3be15ec07882eb12d91b2e03f831d0d16077a02cd7672ed60f8422b805900fe0c7434587c503bd016640b8837295600d428b91e108aa2a8455b890d159a132406c89b70af6016438e844f11d60c843658aad271a292a41bd76b02820f8240bd7670ede5dac1f081412956042422a9535006a0a8c47e8abb136e26f42bd86cd064202549be88db01ae213c4f58f39154d1ff60a08a8e8fef050454c446f82822ac21f9d23710a6212479c814115590f8628b91e108ae0f8467f846f07e634da237c4551a1a1e7c22794eb150e34642d48d2287e7145c8f083e102120fcca9a8d2287e7145c8f0845507c2343422b8cff2956033c91b83ad10b2211465743e1a956033c28b91e107c21cbc1f9846f0fee49ec5688321058e25b44db47f788aa344422b83e107e61a9c68187bd8c02501a1f9c10907e654d469343f3a9561154af282a3132e26dc19083f311ae20844b5844f1a251eee03f80a70a110f8608483e10f7654d469247bba95600d422a87ba87c3115c1f08d0308aa113c5458d1d0b5234421f0d4ab006a115c22a83e11a021eee3dd934087c31b34bb394ab019e11543b7879f1a1e26942859237075a26dc19083e08f771274af147b99a06340467f927b19f10b9e7028efc85ab0b9c58a82d513b5146e28d8ee88eeb00043ba81bf038e39f23bace7503823aaa3b6c1851e310b5616a8a8683cb07944a695a4883b474420e8a048e87017c01044b189622e9237bcf55038e3ca2379d18916690ebe1d786f3204e073c86d46f38386071c82746c386124812357c359255d1a463488e171c56073470f46918d2207240e78e7c8d233aac0e58e74838b26540008eab038a387a324c9cb0c922b947c446498e721cf47c24603875a30044c045f98dd61b9416882db213e46722e6c95b0d3916766388afd007a4e1a293c1410f6d146e0e48ee28a13036c06b802089c303b417544d9aa3223a426c890f0322069480a44df84d60baa26cc90f2a323bfc0c78ef8891b136426f848d1df9137e0e581cd1e0113667a08f0903923d8a258cad9026e289a246c1cf1e7511e6859906703063db221fc277052510e63df8d1e886b16544fc44158d361cb20c9c1931e7d0f9643c83ca874332244a58c8286d32ff41b4819d206d0aa615482a704550da60d18bfc868b23ac2bd433f8dee2c9c09e8d1e858708141019696856f17f451c40e18f7a102206ec0cd0041016606e846701c215ec02c8690846f0d745ed4221895e10548db41ab8e4e2dda0d4c5e9037105760ae81a9223e06fc87841a9839a0da20aed16921c2070488741278bd206da064c8a526b1031e2d2856080cb08e475c40639592031c5428649018e2a14483806314e6049c056927f295625c44db86d106ba29240328ac724ea2b143be80c908a22a4c2238aab08764b8c21c40c980c629cc09380ad00ca2b1c39394ab006a145c29887da80cb049c0638a8500c629cc48380ad295626dc1ae8a4924fe25c419686d1019e1ddc8e188d72396553455a8065153e455491b8aab08962a4a032c127015a52ac0638a8500c629cc93f8971120e26dc1ae87771492470c46d884f088e1144555843b1525018e0938063153e031c542832905da042448380ad295626dc01a806514920d841a280f1025601fc0648ac50d9a49bc3be9155158e278c55540c9815a) (q (ReplayFast.packedGroup 6 0x3241ce80c902f2502c9d680c92816127424c839b26ee145c0bc853308b65ce41098dc12a220efe01287790b5a1a4a109c59518f2087410d840a819305e436e87a30c322034ae580830a2e00e401a85cd1be6525c0dc85450aaa56d406481e785f20a4a064c619101a572c01a908e815f05e416380af0a2e4c2c1ca8619101a17342ca810f0216046c1a9891c815f079c1c88149015e145c2c981790a6600943d186190ede08d416386dd001a2e2c2fc811f292e24d401c802d1be60d2c0648549042616c21a5c34b116103260a486190dba14cc5d187970f6e250438e88db01920efa2fcc1e707220524057851702f214cc01287a30c321dbc11a86dd0a5a00d4ae593bf012607148d8871b077e0b6c9ac88a125364dfc3db43bf8c3215243498f9d0ade4dfc09188db15ce1f2456d4149ad2e52ac01a93be815f079c1c8800d0a22079c0bc87a30c3214cc0128b8b058e1b740a48bb100fe4efc64680af006a112c5d185d1124e07b20a4c51703ce1e8c16386dd02921734ae58083021e046c01c81b91be60d2e2a2908e829305e40f387a30c321dbc36e85330292112c2e895df03d905260bc853303ce00943d181490bfe17f46c286231ad505262c981e7072205e43d1861903ae14cc012876f0dba0dac7ce856f02460efc16d82d102921f9440e834b0c4628421dfc3bf0c462ba22d8d0fb2306070c83945959db258a22a4c549026a46a22c9c17904b515be3c591688a3702e47994511936e52aa160d6290581126e30c85e10935079e163840303cd126e59f857f0c2d100e0bc86190a2a502c1cc89c1092a12641bc84030886083c3174403a7a608444c243b3841e492a1bcc52d09f613f4292811e83cf0b1c0bc86dd03ce4ddc1cc85d104060b060f686eb1771079e16382c103cd0cde49885928583145ca05824f0731079e0bc86dd177200345c586eb0dca145ca05937729d6126424e845b2e72492c0f681e705820c0e8a181c7039e40ca160d39d237a287c4da85950819079e9cd853501fe018c3bc81e701723e720f3c0630bfe2a920bcc4550f56079c1cc839d04ae145ca0586890d0605e412783af024a1bac0f6c8f703d9093e2e6830310b905e63d581e7073a115412b86890d062e2cbb5844f0166204c22b9219242e57c4424854302f2093c5b086f7038e3cdc7e381e92141093e3d5940b093a079c1ce845504ae145c3448b8b242e150c0bc849b001a00dc49a811f04fe0b0490c913908ae4fccbb586dd0a662e3419b82db0bf20b441278a06866f44e43d581e7073a502c24e845504ae145c5c592170a8605e424d800d006e24d408f827f0582486411984571026113cbb58ad307660b4c51a423d8f561a0c3ac41e783ce44e422b87ab08aa5dac227851710260cdc11e82570d121a0c1d980b30eb22b840f2806b0b623bba11ec379047a091403585b11e7e19ec907848c847b2b8411e8d510eb2251c4ae85f10cf6173414486e32a210de620183790c9201ac03483ff067628ac353892e86f317c433d837900d60ffc19d86a7280d0de6397805307360c84163856f06360b8c1bc8e290a2209142d88f3e8a232c7460743798be205dc1c394fb10f254446e086e305110cde3d591391026113cbb581e7058e115c22a83370e5e0ecc1cd85110c9219ec029856f06361b84714834d016605dca7d851b10f20de22b7cf611ed21b8c7b3451187360c8458b83ff1b0e04d454c43b384ae1a0c05986491e6e0ecc1ff86a71faa3f8439d8fe6866f1eacbb581e708ae0cdc341856e866f115cbb587ab03ce144419b85f10add144696285108dc32c4409a8a68866f1eacbb581e708ae0cdc33d856f8eb2144219bd76b08ae0cdc288ca97026a2cea19bc7ab2272204c28b976b03ce115c22a823d128e257408f85cd006a54449df86e3066d079e89c84570f561154296869f050e5dac22785172816204c24a81e70a2215bc2f886830e9e19eca8891b1171602bc19bc337048a140c0ce8e048a073e5405c8efc866f0a24513813515b10a266079407145204d456d41e78f5644e44098517089e5dac22b845527f60a1c36e8c2f2b6a5cf42f792ed05c60a24a94810d03722e2c40680af02f6095c1c683370f16079c28143378dc2522c19b806b0b6223e219bcccf191e0cdc59e45efa3924fda288d341089e14543d5845510a60234430839b0bde1d3c045898e89031324288848090a7145412b87ab18da1a0c72a484990da5c6c8a386e3229920fe93a883f0ba1211622886189087080426c483f899e4b7c130483784763e9c0fb866b2191205e00c800b012520160cd901d0ffb071c80847dda332443a3c5c78b038e070c833478ba056073c87846f5a96a2e8203bc52300ee1d7216cc54d05b11b2e277868c8d8724d408f42d98aaa0b62323d23727125c5a2e6c6f5023d15762ae85cc868f4f3c1a340eb898a03aa18ad72d0629182e3c5896e801f055c00745198ee62dd2271c2ed169d12e614b8aa8896f2494614435986b22f32237c50d13a510f634d86c2886b055c21a41058f0204121f9c7730c8d0ac604782b084a30b5c128416f82aa05ba1f6c0bf10d50fa642c8845065b0eb428591c683a7074c3be80592de20cb216cc9cf133a1d72127ca5714c1074e09d814100b2115c03c82d92ece286c5018a0d03a6093c34193a9062e28221f0cf350a5a) (ReplayFast.packedGroup 6 0x95c0eb839107265a5c1068a390bfa011c03c813107f24c9a098c131209e0614850404786d607c4487831b209e011c80e416d815e08140a483912d2e05b4aa14349ad46140215fc4a3093e11b43a1429d8932127402f416d857e05240578205040e016c12b81d707220e4c0b6829d11d24bcc453429d87260e440eb825700b602bc103820502920afc0b6829d0692073c85092f3030a4c9a1a4d051209e4bcc1f9864d04190a761c9839103ae095c02d80af040e08140a482bf02da0a740e7819b25e64c9a14ec3930722075c12b805b015e081c1028149057e05b4048829d1162104c1069697026241947cd906f28c201e409182db088a2854508862313c90a76b4b946100e20b6c16896672a3905b60f884d9121e104c458820d02da3bfc05c8f9682db0bb4b4b836b008e20547078ef91c2240747c88123084203fc2fe83891435011e0c68f031e163b8c091829d0b22011c0b6881f06910afe057805b04ae0e441c9807d2b96537c01a84d90ba2104c1db88b128d647aa03ec149015e0e44102807c829302bc15f87a902920f8a15fc05b0726095c05787a90a6e110c26c8533004a1e8c1028157072208d415f9327114e00b40e785fd010605242bd90651f36048c5b544438ba2104c22885cd021e22c21f9d327114e073c82642bf82ae169c2d785ad09b2020ca6f802d08a2111c2bd87c1096e358c1f98d488263063c0cd901d0c9a407a057c13104ae14cc01287a907260ebc02d839108660f8c05784510ba607b42d5893f069504c602d8391072604c415f807d08670ebc0ee807907f207b4474818f10090c7e3c585e4857b3e742db81cf05790afe64682bf03bb07741d742bfaa86251424b413187260ebc02d825708ba04c464680ab2a8607760f8890f07ee24540c681c7203904c65c58393075e016c1c896972a864d9421981f1038e073c48a405b83ba016c18f820b07220e4c09896970466095c2a482331472550c2f98b8b242e483c2a182bf02f60c6c500946e8867110c21981c30c29110e29a819920b90836b4b8dd283bb016c12b8393026208cc3d680370be647fc105820d02aa095c90d85430afa161c8df8a5103ba05ea098c31f041608040988443057a02e4a1283f68887080410581c3039e3ebca12851a88670af405c83f79df6071c78442bd918e3e72098c39304020c7c1d7805b04160e4415e81ed0b3604c4a1295430a6a066405c8f98857b0e4c02d820b0722169ca12869900fb5a5caa1405b863e08040aa8257072214cc3d4802500fa11442e8805b069607b202dc2570f5201f422885d1088e0e4c1c8831f0f4650942998025041608040aa9697242e0af42a1854702f6016c219834b07ee110c2fe81c721b23cc47d680ff0246286a221cf7b01723f62219c5d10a5a14e472d8eab1d4e17f448f42bfa2f63d8c0d2914880fb1ea418f839307221e8ca1282570a66009429682010a2e01f42e882bf075e028c0f683e31ae6398215fcb8b02aa00dc90b89350a86047c0bd827f14020afc205d249092501f628b820b2d2e2e2c12b8533004a14b410082350896133c20591ff006e485c03e847b2d66124c50092488817028c2058d730ade048c7ce440b968a2c2c5b5431f863e082c12b8391072653ec215861913aa1e8c2838131284a19ba201c11d0ea21d340d5828f2cc614921edc58307b50c7e12b831f0f4638d2098d521026203bc0bd43bf94561994513434b924e125c5ad431f84ae38d412b831f1ba6550c10083930ea61e7411987510e9a141ca308341052a16b410994250a4a1bbc713431f84160e44b4b42bd82aa095c01b8a50842743648a381c329f641320a4c0a30856028c0a482bd02f2096c1008bb108a2055c1c9808f012201e418f80f32ace1284255821300be24d218fc0a308a201e40ab808f0122144c46a811b0a12540410942bd82f2096c10083910146055c24b839308a214cc01287a30ede144c38d84ff087a047c15e80cf0d1e1b742e88079171a1364af5828f0d3e0d2c490850d15c105261c880a302ae125c1c9808f08a205e429980250f461dbc28986dd0a5a052410282010ba20c7c2648bc100f2046c210842709b20bf4a70871b087a1a7c15e834b1d9a45642fe8ae686971b743e085ab291a2e249d08bc282931294a13830d0e62052218fc3910146055c24b84a5072611440bc8533004a1e8c3b785130dba096c2e88bb10402052418f811f0426033c21e82bd051e1b742e8869f00f24c1426c95eb15be1bc476688b5232a5c5425b431f821e046c1a542138122144c29686d882933a5c74d864d1d25028e0bc86dd015e032405183930f4618641d795cb0a2e00e401a8df3292e0d2a051c0c9015e05e405183990a2e502c9bb84030932116c10983ae814753ac064838d046a05e436e8533004a096c28b93770292204c2e8845b0146187c103863d041a102c2fc86170be218643bc857f28d6251c08f80cf04f60efc34995090cc2164c45191cb0b2a335c66f40a382f24ddc22d84330dba1744a0584990192096c0eb8813071a052428b80a3012600d408f84fd08862ec4105840b0c32336c397894705f215fc30b85d5063e17e636e85d10a66577c00f431f82f214cc012836b0ef20efc34995091cd6164431888991036164c18f8595a9f23c4c8124593934e416a205c1790a662ee41df81ec8193))) (q (ReplayFast.packedGroup 6 0x84ca7d889105d20b8c15d82c70ea21d3ca5686c71aa20de41ee8dc107365184aa1946f0722285452e86cf01d20c8412282e701725a9c3f0886310222b0cb168af487231dec4f243798a4603249bb8379189e2a545508761156d01f65c5821305c653ec15d82930722148ca56807d1aa2372c3ad439185260ba417182c700a647240bd827722ba54a430c82f110f219e42da8dc085e328d45108a2d146628bc36786a72da90aeea7d81bd837a0bc415d80f90603220c77e41bd860206f407c8df0837b38140de8f2a86033fb407c8f0085e307240e194ce85773fac0df8fe884270bc415d83010c3225d44ea858319b615849e9803704264c2c2f0841485e3084c18a86710602186429182bb190222441ce874d05e21494a564213862a0c0430c852305760e444a3811f006a4efc4ba89d50eb626742c1849b0732084c22143998a460e44962835316f50c561ca820d07310c0673f820d1b1a39fc3d0820d05760e54a7d8c8111220c5215dc2bb0ea20e742bf83010576148c202811f09fa52b43a883990afe19b43028b8b0766110e25e8c16880b0aec2bf866d0e9e00d408d84050bc218146278415a77e305a202c57f06031a0c30b42bb8afe472430c861b0bc617842ef8301006a046c08e9383160e263c3d382bb09260e74253897d0e2d0c062bf861b0bbe178c18095b508ce579428e8405053200dc08f84f3092510162bf861b060256d42ef85e129f6579427282fd021e53ac1f9c55f00090c0630c87a71cfd0aee24a84a100ca000438b81bf038619f4a7d8e1685330fcc1808299041a0bc43a886790f560aea201c1a512e50aeeaa682ba87e70a6418086790f4e1eac178857f0ea208344488c810d9217bc34a869708621494a32838f06160aea1b5c61b0a3a488a15dc2bb2a850c0614c82f10ea238d2178c20d00fa0a6417882b7112232041ca82950a4a13fc3a6836b24920c04147436b856e488c76e86170e9a48fa07bd4611ba616b4aa1407d85e2083414c82e900fa51846e995430b5a1014a88407d85d20bc414c820d029203dc03e81812a210bc63d0820d1122320414c82f1072a0c5614a828f023a046c292922306021052178c20d053219e43d087ab071e0bc451d82bbaa22157c025950505764d92178c7ab2a850aee02888f2856f1d4c2188618853308344064263823a423a11ac07f011e56e2094cdd3147204a4a374213930a4f4a106c68b008d0756b4b8497277d074637b8f4e83573dec7b081c71e61069e5c585170d85063627184b918ed011e023825a82db02b4098c14300c5016e1d7805b040e073c8a5405b875e081c828404780b6095c1c88393008e05b4a7d81310a9615fc0c6879d0f46184452294612a86374c2d6951928662684049418d808e095c71a41818f8204d44934131808e095c71a8131031a011ca7d816d00b6095c1c883930f3a1e8c3a881ab12ea2f6ca3095431ba651bc2d682132a12229c0c0906505e240b2098c04704ae04c20c6c04729f6095c1c98035012218643a8829482db011c2bb9217008e095c71a816d04ae011c1c883930f3a1d4493095710b2e023c048834113ee100c14a416d808e095c2bb81318856518a07bc7a3108902be74680f71d6501f63d187a9278a4982023c04700fa0d048ff815300b6095c1c883930ede04c401b921b0afa161c05787a90a2e05240b684f909fe046c249841108a201e4131834b201a466c41691a482db145c01b921b0afa151c2a28543068208cc0a9953f031902be0a9803717b6095c11a80af02d906361c9805b07220aec12b87a9029214e436d81a71d96456485a818d11823dea0d3c1a70db21cb418595cb08a20d2a0d3ce97031e391a0b6c2331ba628e40d386671146200c0b641a79ba647fc2d385ad28c25afc01883ea82db056c0e881d5034e0c6ca3794d9041902be119815304ae08d424b808f241e374c51c8037242e151c0b680af22f64564333831b059e22a4a37887714021304a3840af8a42054c24b815b0b5a0daca30831b062a51bc15b9497034e09fc0e8880710ee1304057947082db47fc90b85470a8a486401b823302a6125c51c82571ba6483c0478521082208d40b685ad28c20c5415b82051162525c13f829922a63f1c3f183f28533063c85990991f460a641f9c123140d0dae8a4818f21510ade2908153092e0834a3790d304fe09dc00989ac841b245ca4b416d82b645ec8cd8667234a0c6c451882d28de200c80681d104fe3622098c391008e08cc0a9825702da125c09882b71ba504c61c98391008e08cc03e816d02a6125c0989219241e083412b82350f5211440a485fd06d62a5c5658acf0cca2aba1b5c2db28a908368a3915b038e1cf486c8a39040a11447668079167626fc50d416d8466095c1c991a90a92054c35982c3007600c45d141318466054c12b8391092e04c42fe8dd3029314cc012413194721ea422884b6815f0b3c3f14017837215142aa801680fb011c1c9839104ae08cc05791ff09221ea41f181312a52145c08f92172432042c2a3829100fa09da098c153019e00ec5ed8c110d2502be0a99543006e1aca03ec05b07260e44903823302a6095c11a834104fe280401b921b17b615142be9543118614cc28b83e3116215a40128693023e13e4249844708a20efc03c8ba2808f01f40b6879d029202bc102820700b6) (q (ReplayFast.packedGroup 6 0x138c29b415b8d0608041018207039e056c12b8ee10a82171c38386f300f23e043248f85247611e225bc15b096d10e62b480eb087115a60758569028e15be0a08a2e8ad31a2c344868301d608240ad8341025e12dc120854189c612f225bc4e3096d027e0e781c302b60ebc4ca8f33013e060c84345378a6e42140c18f308a6f06740c28f0e8a37146c85881831ed5146e0ce876c897b073c21b82010cba06740c28f1c886f073c0e1815b03da067479942418472192c032843700f20f5c2e38aff03ae3234a1282411fad10de0ad8e4f1ed2027c52040eb841203ac25e831d086e056c341868908ae01e41ea82010a6a06740f6443783a6050451b40eb84ae03ac104868302b6146c22a825704ce1a2422b86f30a6a3d8410084368a37095c0e181cf08ae1bcc03c8f3304021a2478e81851ef512f625e81d300361faa104d6f1041112f63d286831dc103ae5c38bb50da211545d38483089e28945d58457175203ac5d24209841212f421c8317063a146c0a38be28a371af43cc92c5028e2e7a25ed2170979141e2ef811d0a49140e4db8b928413485c25e84e3041106460c887fc89fb080c10084c08413095c34186770d121a2c77084fd177207b41fb81910a060c7c10487fd0829140e1b880671c9913f612b82030402105473584c10886139e39d8371247513062609064896f1a243418843096d138e03c845304cd130680c81911e0512f611c868b20c512de34183ae893716842d8412f858e485c25b868308f6095c24d803502360474ae593bf05aa099c8f08b93025e08240ee83cb0d162ee224dc4b7102e2474a4b84bd0586126a25ec4b7102e2474a9483b8896f1a0c90b8257097a023c04894c30586035c1a2801502aa4d940ee8939096e24ea25ec455077112e6344868b023112de16588e48957148c9d48cf2894f45148a981cf209511ee23d86830a461a2c3ac93a9243235341d7449b86ba536223dc2571f920b5221cc2570871110e838902103223c3221cc541175910de729819d030a3c5a20ad01d20da064478444058a120a749994265a2f609948b943f3a6ee01ba1f0cc7907350f7632484b703550f6e4248399038e2d8487b86e521f10ece39d86591b710e9e215801e87330e64b30915f0dc645621ccc399235e1b9c8d343998dd61b948d243939eaa3d3c39d8f5a85ef0bdc1d343919e823cec39d8f4486fb444479d911304ca4232187c5e90bba203217bcff317350ac609b93328523023c2bd423d809a0082109c9bb05d2262a0d6c77902f200920a5c7bf1a0e10e2091c4f708ce139c3ae81231a4a349c3b88d228247074c6d587891b5102be1be83db015e09fc1be40af815e13e427b8313061e080cae040af829600040d6828b0426071c01d81231d1a483c753823d094212541458715015d08f60d2818f1bae18cc71f421389421254091920f0e2a13dc273875f029600042338e870b723aac76982f319de0c7439c91f9041a3b5a0d6c12303134864148414b806e054c904808311625d3c2a295bb057d048e27384f92a7500ee8ff803a808f15f40b0403b86fa00ec023849f092a483c1f583fc808f0df4907849508a60a14273842b02a609fc27b828b0ebe048c0238451093e128425183fd0e2a26648ef8de71725011e13095c1008e06b2091c45108a6054c27c84f7093e128c24a87750626483c1fe899904c2011c8ef855f00c902760a590be80fb08e48c6401f84ce084c03e839329f6027400f849509ce13e4a0585cd023e0014000803503864efc6e280b91bd502761a0807c803f01f40c4807d072200d404982b1277e572c08e852504260e3400689b7019e2e2c133839329f61c9c3a7827b003e4a1c051937729d608f417189d507c605ec04e80a917022d6417b81231e06070c796412382460ce4584401f872201f401a809305621a0c4a1821300fa0e3400689b71062084c03e8393006a572ca7d801f042601f41c6800d136e03da1c8c07d04260e4c1c894bd0afe19b4291811f09fa1d3c97587d304ce53ec1cc89d504b60f741d98533250e028c9bb84bd004a082c1f1809d1cd624ac1f086531e0e070c79843b3842601f41c994bd13aa0f74291811f19b60be45c5800d126a00e427e92eb295a0eca1eec7072dad0ece109807d04ce0e4c002825b0afe19b43e9838d29f611849eb8709182e51bcaa180f7041616521ccc68300f90e4603e81898d06186203ec26700fa047408d81890b9a084c1c7807d29f60a64180c00d136d0626180807d023a046ca7d839b000a19c415d8c811122370491181890c32275430b85772a220e4443c81a3033a398c05c8f948723250c21b418980fa047408d821304f60b8ca7d839b0ce2320444892230602001415d803517164efc0c49543078e0d5c0ba88f3017e20dc0e1850283130aec1c88577257257ec30d88f3045a382c71781890d52208a1c8c2bb2a22068c0ce85028603084ca7d928701920c041cd93770ce20b8c1c8867b07c6012c04e82ba87230c041cd867101922754ab88b8b2a2205ec78883e286031eac3d1861885770b9c0e4830080fb01f43e992eb05750de671981c91d010aee03e86190ce219fc1cd407d84ce01f20f3cbe306362e7a074c1e7023d01f640b821329f6224427282e900fa15fc07491c90c324fdc30d95e50a3a488c14c810f22720fca074c07d0d3e) (ReplayFast.packedGroup 6 0x142214cc057249501ce0d18279034609fc0d1820d072a0ad41a6814905ea05640398037049a58a40d384470c8a30fc89790c9038e445a039c1a306860a0429682f502b2083401b9629034e1dd4228844701660a6429c841d00e62e8a1a1d16d08a2484217ad4fb03450a6614c8343037e0bd21a1cfbd1f7211cc7c642999f563ec42398f8a834708340d18299068610c413e83948863083404181a30d2e0bfc38c8833126e1bd476284a6819713b4065830705f20c34b008276868708340d1829906861a445a580830d2e148404883670506047c17c960111a90d0e34b820d0ea2007c2bf8431068619c408f929327050a660d1820d101a0a6400f82832985068e0ac820d0346007c21c8c8105322244084923f092e1a6c1c784788873068c2f1801f0a4208343e98273093610e223cc35106aa4a6221cc39505fe166494c434389fe13cc27c84ed060e5c8a178c4791f89068e21c827b05d20b8c106838f058e20340418159268a126c28b85210a3a1eb40d194df091a024ca30806f007246dc34294b683474d143d6820d29fa20340d181d5236e5a5ca6f8039124612343428879296e0bc422c83ff004e03e431d8ad12e5e0d0c5ca41a38f5a083440695cb005a28e4aa18685091a04b402581a3033a40fc39e9042894f205c13b449b84f6525c08f88b10aaa0be223dc52310f511e63e681cf0396446221cc20d101a1d1c106880d0dea22c42aa9601253110de2978f76882f050c0a38a24818f127c23580c680e716cc039441589d2148460b440b9ea650a477f43f792922a0a1dcc9f30af509c6153957c801f04541ae8271001e0c421cbc40306d10e4e02d86ca858b01340288229035208c2079c0f30589096612c805b04c10dc6379806f0efa009a07ac64b01ea20ac325967301ea1dbc1b88141107a3434228882700d20e5c22885170a5a52aca0587c5011e10ac24a841719e60e4c3ac43718282192cb3980f50ede4ddc413876f29d6348c1d6851726661274208937727e6192c09a806908b62cb4a5587c523be033c22092850ca63dd207ac64b0ede1b7442d87790f2659cc28a80f50b5614ec68140f581ea192c36e967310b61e4c3bc876f06e21144413842b011e2a2c2558069026a2cc4a5587c507270a2c10043718d3e1de44c385ff0c961b74b3987930ef21dbca7593771a4e501c41340f58c961b74b39885b0f261de43b792b50eb21c941b88617130e03d469387790f26192c36e96730ede2a2c42d9377297a209c067806925090dc642d876f06c710ac3ac4325865e1c4c19287450b390b560a981571019081628d84c08153047c9fc893480b7016ca7d80a880b70814054805b08aa57c212bc79f0eb1016e102825700b647745c9420581521a2c3f880af04ae0d0416a82051726115428b8334804f009c809806715310cd690b803708150bd67ea8fcd08e63e3a16ac6af00b50a2608489de841f16c424d81c7039e40c20b7c091011e05ba103c7272d4502a612b80a917260816a7f805a81531a2c22a8b8b26ca006c12b84570d06113caaf80a9057a080437981d320262762100c53501d70fdc0e781c31e6502a6344868308aa115ca7593f317164d9412b81d7040202a4075812f0de6074c01384bd07a904be7b481cf1f0902a622a85170d0608143ae82011716006c227955f0d12115ca7593f326ca095c10386f30e1a0f5405484bd025e1054782873b12ad081e22786890d06115422b94eb17164d940e98207179e2f0c5ee8bd5004e21aa103c20107aa12f41b884fc840b115428b84ff0b9907464f0861a825f341404c8b2280b7016c00d81d080b71a2c02d820f03a1016e16a81d1040e016c2a585450a86095c24e84af0d0604bc17085c112b61c3a097c4a30a62016c2a1849d095e11f4077854b04ae075c3258bb926ca020c10289bd007200d409785c10af20a2216ac25700b6081c0e882d50afa161c107849d095e1a2c387420fa36e083c8ef42d58b060b843d882eb05aa0b0cb30428985d60a52137c6df1a7507460e883b88413019471981cf1dad074612b826f05d6113c34586890cee1a0c22a81d100b60a2417a854302be2e2cae5820885eb115c22a858b29d64fca144c05b0a9615142a1895a84df115c34586890d061154103805b0a9615142a1825705ea1a7c2c3826f0402256ca6f94eb09b20b542588ae105120e4c300833a85eb113c34486770d0611540e8805b0a860bd40ad95f10b150bd65c58209aabe30120e8c20700b6095c10182090d060ee422a868b08ae09bc25c82d5075e598401b8b8b00ea074403786f305631e240f9426f8a9615142a18587075e256c16a424192b60462104c68304ae0bac1dc87a529d6115402d86bf0b82115c9fa820304ae0bac1dc87a509a209e41588362840f016c23d825728961e641754191886e10540c883f6825f03ac09781cf1f0a3f8c85c91a704de46820adc42705e904be8c38aff22f242bc91c8f6881d741c483590211e1a48e483b401da0d200740e7919680fb402c8bc847300f9027e18b831d1311016e04f825705aa0bac23d868301d6080c12b9217094e1a2c09782e1066a016c8b0412f8d161154ae5803529d6423a02dc05b039e139c82a40eba42e0eba04fc12f06820824075856908721a2c25b824102b6081c33e85c700f2027a103c1c3040e509434184bc840f))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c17482e5172609dca61881686ab483c0fd8293101a16ec2e0808305aa005c37e85c705fe0ba434e85610362060444e94df091a0bee379837f07fd09ce3218a3483f7483c40685bb0b82020c17d869116960b5400b86fd03f5005e2dd85c112ea483c14a80170df21a1c5a5880d0d22020c17d81fb823604744fd81a30bda15742b0401783f6483c14a8689101a1a4404180170236047428281a2802f483c344880d0b76170404182fb0d2207ec14a8975002e0a3c13985610bda27ea1a4c36908150d0e2fe91a6847b00b403f823c867352ccaa2432b929e197c32b42b5856a46ac8d3865122590be67268bf50eee1e0c56042ef91025b2a162ce8907410ad64b191330c9a196c89a42a59ffa3fe40e78fea853706e43ab91fd24b907de1958b6e83df028c1f98813040103a622a8093006a145c07441e9806e069a0f0c69d0ac104de4bc831b13490326a6f813700e6530c06441a3a3fa0d2209bc073027e04dc08d94df0346076622880788347537c0ab80730346128c4cc81ee83471484041842112aa0d220c4c42b29bd06065a5869106cd04de016808329be055c1528136829319cc3d9413780e6032603c8451172501ce10683a705aa01cc0648083005a537c290813703462d2c348840706ce1acc0a4839500e201e41628451021e0e24174963925da06241784149841a0e9c0648073026e1a44a6f8b4b0346101c1c78c790bd60782064c073074e083409b808303460b5406481490d6600d4149820d019201cc09b81a3074e020c0a482d50d6600d49b7820d019201cc09b81a3074e020c0a4835725260b54a5d88b106ae2fa452295b482931bd48ed94ba819301cc09b81a303d20e3c0fb80c909d613fc9768073074e083409b8083034607a41c781f70192081c27f81d905e20a4c01a95cb2a6a06243d5814908a217440c041f7978e47f2064c3a7026e08340f481d9091a01cc0649543074e01cc09b820d091a07640f480c905360ad40fb8dd2856b0a6c1d38073026e083424681d903d203241c786911696068c16a87a1243a27ec2af8293009656d4ab182fd0fe60edc5c58934853701cc09b81e9071e020c0d1829a81930e3c106808303461eac0a480c903ee0a6e90e81b883ef091c1878413025a067481f864d208103263d581490f460e3c10681a307c6487406488b10d02104c0c0c181025907a610683a7026e01cc1ca8c790bd617b410686911696068c0f0c9fb051907661d3820d026e1ea43ce87a705d2123451c81d90332550a0ecc5fd1ba506660cc8195186d06668858199207d04de09b8285068601ca09bc20d072a01ccb198c788253377c0e68dd680e708341d3880d02520e54039810906ae0d5409b81d902561274257840f041a2034907880d0ed6485c0b08a9b07c5076610683a703b2085440641d9841a04a41ca807302120e9c106880d06a214c43ba8d6f242e08cc9244137841a0e9c40685f3074e0834406961f02520e540398351078e0d541ab803705aa04dc088857b03b2023c0f081cd038e0be47d3907b03ee4324339820d101a22bc13b90bb053615444b8879d295a17fc14582ef192d07861068129072a01cc1e381d9074e07a40df8faf03c2421a0f4c073041a0e9c16a8129072a0f1c40690c7212207a47dd8137842a013415a94c280e708340948073074e04dc19c42f9841a0be40e390bc869707340e38ff0826f01cc1a58dd3074e0834406879d08620a2c1408471026e525a238ca390bfa157c4d74431841a0e9c40691ff041a0e9c40680730696374c3ce8a3906ee120c2fe8129072a0c843b7824d22164454892855f0e6a1cfc1a792d90872126c238827f220a10c423c814319b251cc4f24479a21651c450a829b021617cc84844319ba604f409a947128d22e0c523829b11b6025c312880886ef129c23c434b841a0e9c09487a700e60ce60b0946085f345242c2910c831328e4a3086a70862284c0a1837682c3203490b920f0b0e0bba094c073041a0e9c406803705aa0e3c90b920f02ba161c2c4828502c213b49a38109021e24d40c4848705d20b8ca30946f1716550c094855f147246144ac84530fae1a9c5994161841a0e9c406838f050a00dc16a811f03aa08341d3880d0a3a0b8c1c794d90a460a1490b85890b0e05740398ca30fae51bc2af8ded0672461405b8b02813b07540944073874e08344068073050a0e9c106880d00e609fc145809d0a8e0582114c1bf1e65027610683a7101a01cc13f828b013a0582085cf4101fe442a04ec3a7041a20341ca803700e6046c28b87a30a5a1dd404e834f24921b6204ec7a9074e08344068073051615f417783e30a86046c28b87a30a5a00dc3ba85390db2492496c86db081e23043b540738a2e08341d3880d006e0b54a4b811f2956069c08584b1013a06241ca807304ee151c90b40738f560d4c0394189a42e151c17c409d8a2e047c1d3820d101a00dc16a81a70a72111c22880812956525c3d581490f5214b43ba8189071e485c907828702ba150c2a28547139a190436d855b08fa226c1238229013a0d2c15c4189831220321c1cff7037e3ff2177c2ef094e2efc40c83828963109c2484479a30a11e489844a7a30a07340df90fc8937211c7fd873d08f3071c86544398862583c5aa4431827a500a1a1c38f242e151445882f5a92e09e498042b5811e) (q (ReplayFast.packedGroup 6 0x113c92d4205a0ba07947b1802303d2075c10590a92b3a1fd43f4820504af109c01c93be848f44548bd924f215108ae12c8223841a028c4fe4205891645ca0fdc0c5229107a60f486a1222907a60f48f6303cb079412c41e980c23f4405c8f6283cb083440989fc839f03d4314419180e60e72063c57f018e064421581c38152185a0d4cc81112214920c8c0c70516064430c93911902224421285df13f5031e145857f018e068421581a90322186c6408506835306a40638605138906a6215800c834311ac44881570bc61582063c0530eaa1d3c01a828b0afe1394335867b0a4a154c2a684a108da2244063808328be0e1a029c42b00a506462f1857f0856186a0c3c05b0c72061c11640a98c0a182400f826103221824084801f039e178c291819109f213cc2ef8609092600b401b811b037a02a401c810f0212177430281a108c211741e481c28343007c2998063049a03d481d8dc1064a1aac3a89307045502a62ac86091716064408d85230352126405484f909e6177c2498037003e17742f1860504c2043c0848523172649d4999836503421d4435182a9052506a6291819109f213cc2ef8609092600e401b802d0236042400f85e30c0a06a40de81c3039f49d45c941c3803e178c20995111726018c49384cf07f906a6304801f0c0a09820c8c523023e177c304801f0bc618146fc852500aa098444841799c66070c75c4055893e177402a803b1cf1048e2b18fb681d30f6c1cc86eb038e2d82051c12302f20644006928707e6028c90780e9050a07a20c8c179024614cc22a8451004a009c94383f30ba206b44c94123824605e60bc8451004e14cc22a802528164a1c24e83f3088e06b40c891df259646dc04a82f7067a0f1a0c8c24d162e04d41df41798a66145ca05928726ee12741f9802706765ce40d6803d162d048e091800d003e145ca059287093a0fccb9c80a302f2485c90782332be207a42c382850a920e62091c3a7281614cc22a8025048e1144013851300c213441f985d1035a16b489691a7039e071ca79907121f2023c04892091762101414e89ac81d301840cf82592432083408c800510920fca065cd2b02862a1a01fd21b050a00fa03ac07312a10166065808d00b201d40fd847b0f61023609180e9019620340418691169601d410d808d021e0c1417f8d6f0526059601a8092811b020cb5191fd011a27ec14a827102220a9a091c0cb101a020c3488b4b05e21d6402c807503f6064421e8165116247f40d4855513f61a3444e893d02465bb4a5982768323032c16a805900ea140c149416581960b5402c80750a06043c11180cb101a0c2408780830d222d2c178875900b201d40fd89fb0a020bf414a8521012600e409196ed05d5048e26b833f0d4e0dfcacf40e9819620340418691169601d40fd96291262476c4fd829309be0a52065c07504b1023614984e513f5016622a851700b2115ca7593f31716006c12b852d00ea07ec046805b0246492c07482a302ca113c06541658106572c18680350c422d4c39d8612811b115422b939b091a113c0464123803611545c5805b2496145c296844f03ca0af4041830d1bee37fc0e78dea81d3115428b805908ae53ac9f9807527362e2c00d852d03f61804324844f2abe023402d80cb0106572c18680350c26048c76b40cb857a2ee4589878915f1023628b845708aa205c00d807504ae14b440686910106572c046803505260a5415394fd087a14040878fc080b3006c03a84550a6607ec3b7805904ea04d406583d700d24e6c345848c8197115c59040598ede115400d853300b2149a03ac0e9010601cc03a8b4b0d220594ae5852106ce032c08d8e290345032e07481652b9601d429086911696020c14981911162068c2aa80ca832303a40b285f52b950596074808300e601d40058035052a0a4c153839a80eb1a2403a40e980ea1a24406407583f603a440681ed00b608343ac8bb9031e08e40b283030022002403f86e30e720af46378bed0136365422680751ac201ac100418f901a083422a81ee82cb03a4406820d17721d640f681fb0472081418186e30e722fb40c8942502ca073c0c281c3210d05964068bed00b631bc1068bb90472063c0e381652039063e4068bed00b631bc8088165901a08345dc818f02ca0ebc3ef838d2dda51820c8c201101a08345dc8239032202e415e8449054106460c881ec840b03a4406820d17721d640fd8093005a08042b380670b6903a60fd808300e61d641aa805b094a58a4a1391db0a9a15541b4838d01d209ec149830704d605dc08f842929be001410285672e5e0e5400e81f52042073c85c42058eb239ac10283a10b6a1d8c03381430c9236da1d0c835039e110a13dc27b24390da6446831486ab020c34690971c5206a217dc897100234b200bc017023107ee0fd838f097107ee0fd880d02b6162c041869116960b5417d8035023604740498d6f23c20c340d1872907260c143d3850285f720341b48817052607ec0ad829501060a9c1aa94df1cf60a54174848d2de22e4c8dc94b705f50d5614a829301060b941aa4369852a0a4c23d880d0d222d2c2908421087a1404183836883f707ec44e8e7a83f7005c1c781fa872b41e40e791ac871f0ba412c42a7854e0bfc1aac2770aaa06e20fdd20f03f6203400b835506d35bc404181b90aaa) (ReplayFast.packedGroup 6 0x10cca128200804f01bc04e820d177208e40e28341008e0ba41c6855f063e5a5c8db8fe5191a1274257820f04021d8c0138033089a016c03d409d80de083402392012c5222c402d85450a9a0c5416182e90b96157c07b8afe80ef01dc0248ff503823fe2037c07300dd023604682291e8102360e381cd1e4901de1a5838280df0e741748073008e0074037808d101a0a1c03b408d80de0ba403996292c6e02341cd83571ba501de576880d06ee08e4b588285241e47fc39c82b9048a24f437183b3108e369a037c2e900e6011c00e806f050e58dc576837704721ce40ba8b3880df0ba403981631019011e0398dbf041a287c023806f247a08343ac80db05162e2c9df9365057a02e410040478a4608346a6401d808e0074291807310c1007600e8077015a02741748191008e01dc056801d013a0ba49008314808f05e4106819503ce01dc0238bb904720c542af835704b5011e03b80ad003a079c04e8179032a08341de80050e062e8c145827f008e04620f3c179032a0074037820d1dce287c3ac923d157e0a2c1d780ff04ce08020cac20d003a01dc05682e904aa02720bcc01d101a0644039823305d205e204ecdb30aae01f62fe8048803b01dc00e807d013a01cc0568aed047208cc90781e70b5a0ae204ec07d003a054c03b80ad041a08cc01b920f2432065413c838d0139065642483db0b5a079a03ed637003b01cc03e86dd00ee02b4046801d030b148c6a6408d91620c3c209805d86560ad200ec07d00ba080c08d82e305861724651801c80fb017436e8077101a08345dc8033101a08340008759143e148c3628b8b08ba00343ae84fb133a18fc11a89b480bb01dc056807d09ca2e84106962917721de404680010eb2287c29186c51afa17fc02e92ed075d0176790902f038a0b0402e8e6d210d023603b807d1742083436e962900662ee2045c1c7220101f603b825b1bea0584039817480ef01cc002818500fa016c03b808b1bea01cc3f88153011a079c1688037241e48640c6838d03aa157a0c6c0e92cc1061603b807d00b601cc3f8818507f6155a0c2cdf514e20fec936417995da155c11c407d80ee01cc119817903220a1c14282e923fe24f42ab8d9b047201f20bcc07700e60e740bac287242e483c2a283e115da0ddc11c86e30571031606281c7037e442a03bc073011601dc1748163101a016c1c6818d063d058e0ab96291162020c2a2854d0aaa12ac1c985cf07ea0fbc0ca805880ef01dc0b1839d00b658a20b1c80d00b6058c18a408d994e0c6c63b407789ca022c03b880d075e2ee402d808d00022e2c13384d502ea0772046c23903ce1c0c16787de80ef02341ce805b00ee47f40c2408b82f201cc1a981e9011a1394102808b02f207a410281fb05c601cc96b83af177207b43759460840b0d4c171816283f70d4c272807305c6023496b80ed03f6022e8fe8077011616620fdcbb90472157c0008a1f247a2e2c13395431daa240a0f4c2e300e64b5c3f892170afa161c0cec11928c2157c424417985c60c52092c1cd1215046e1018314818b42f40e690da80e33eec0e38fa680df08cc000c1e902f201cc1ce806f0c1e096c037860f02f201cc0f4839d033a0c54062809109ca147c1a9835711aa2dec08d874f0d7a48fc418800080df05e403981e9073a06740628ee717720ebc038820101fe117c02d84530d120b0403740718122023c0389641284a00542bd84332a8503160f481790a66115498580252e420e9c2238125018a083c329883f03d907a60bc807303d2147c976836283d305e403991b4833b08349628727021e06720f2c7230e9e10fa0f1c11506ba0c420bcc42b04b22032000c1790001076e047809106890726215880c833b2ddc6e8834f069a0a0cb9f417f85560acc14640c584221912015cdc10fa6031401589c3010610ac00f8b8b29be572c0bf8035033a15fc14a829305fe19ac1188169039246e474c84de83933784124800306de448a0b4c01b02d106766e087d30856178c7da861a818b37043e985e3085615dc30d92c5018e4baa015cdc1149a10aca6f815b03b610ac6e0861d29be293432585f10392449cab69045226a03147a28575005650a42c681e2818b370430e8e9f0c9617c4893956d1d02411489a8575005603142c68f45033a078e1ef94c483b73f5c7b480bb223507260e48f0d01763e7a032c37900c906d6458872d15da3a540578d6f0212157a0d9c7dd2119066e16a868d0b8611620cac6c9270638e20c2c1b501175a4c0d995b501160bf20c1c0730f5d01260c291150d42060c8c181850092373440640498306460c6e68183230606544fe8673295206142138225215201fc88a853d22d2439c0ed844108220b5402482651ec60ce411e40498306460c0c291150092082a0cac185222a1a840c2911505aa060c8c18441032a52ac4db80bf044e5b3c7b141958306460c2208185222a01fcaa2820a8307060c7b18185017e44520c1c185222a060c350418583ca08ac7b1418383c641740f4820503063d8c0268eab1d5a0b748bd8185033607ec8544183833a06540c18246840b07a4102880d222a0b54111821b0416013411e94df005a52ccaaf8261888a4eda111c1e900fe203488a8eab1d5a5aac8ed89ff249604546b794df041702fc7b14205840a07940f48f63044609748f489fd08aa))) (q (ReplayFast.packedGroup 6 0x31c0a08a9682e704bc07e411b818e074c08d416f85ca56840b789e882c7074c031414f8e4e043c2968523023e00d424940d9818e0364414412f828e031a06cc0c701b2046c092c0c724ea221a06cc0c701b2050447a40d9818e046c3258a450642049423380d8824b031c08d94ab019e1b3434f930502822a3c092941b09b614aa092c0c705ae289a06cd4ab006a042429894eb01b21d2c6b78a230772116a063c017018e03f40a18a7a818f005c0638b21026a29ea063c017131a1444190801b19fa04bc93a8d011a0621940928447049a17f460680c6824b005c00d8cfd025e49d44328d031a0226342888cf5024a17ec60e835d196e38d4098c31b009104be00b801b19fa263428883212956033c01a8cff0d1e035c0978d030f721b340988cf5029e477c2bd845b095a103412685ff0c3e312a0a7c09513e623ec0634131802e340c3668cfd131a076c047825d049a30742bd89e30c4a510404a80c70c8a236c60688ab222e4c4c0e381fc825f005c00d80f519f9049600b851916be32dc93f8c7c8237051c07ec01719f6050454840f7951e2834a5580cf06da2a62075c6010091031e00b8a8d028233da062d6871e7502de00b82ea816b19fc71a40afa39215fc1b593f6803f05fc15982ab003d028e458880c812f0f4c0b985a48117005c3864033802e59cc00b8bbb0ede00cc77096790c22147c048921b1a9a0002019c3310066022c3bf81308117005c2614033802e025cb3984d3133600cc291876f1dc232142e283c104ce022c9eb4097802e025cb3980330ede3b8435e8ddd13aa491c4ce92bf06e6160cb70856b071e01e405188790eca5442051c6351e21025e00b80330ede59cc96293a90d72070a045d43b0e0e16fc4ce875a80f7005c5c94073802e567a019c0171775009606280fd0119007e063828e803b00ac074401780e6009400e8185003a4bbc00b401d803a007c01988e1002d0076019801d004a005c0458e29070e0164041810f036e54d417495b4803f00cc00e810f004a005c045801f1c520e1c02c80e901060e3413e945a803f00cc045801f0412022c00f8025006603a42528017071a020c70d801d021e055c04b94970b9a0c344db807b1add025e0128bb10829007e019801d004a055c00b801f0bc614842328c79292e0e1c13d807b85d202da019c02529d6502c9bb8813092a01ec01983a70116028c075407b8a2e4a1c296808b08aa007c2e68059021e56d414d40338a2e4a1c296808b00f638d4041848d061a0b0c5804025874e022c00b880d071a28ec00e88130146080200bc08b074e009400e8017015e2ee49d48033074e022c0578025003a50745dc80172dfa0bbc3748567012e0af405a829903b902be18a808b004a064410180f7002e509c2a280af0a3a098a057c025003a0c1408780f7015e173207bc3a7004a4ea400e4025874e009428a8e551a9a00941d38213011600040f74025874e022c07b8bb928161344267818f004a1fec58080690f8a080207bc0f72816145c18a81910406093a07bc51301ee0c5429682df066d03de08d819081d704bc78640e981d200a6075802920c503ae0928ca081d3000c06ec125226502de00e8521058e00cc3959497019e03742179391127a02da06ec03301ba374c07b834314710376290801d292e033c16380330e5217441d883b5016f0074a308a39087213742449452815f0074290810f002e022c0398315069e02bca4b80dd09ca02da06ec01d002e022c23380dd18f256d41b440dd8856071205bc521021e47bc91f831305060162057c03304b6019474f91ef1b81011e08b80dc802f005c00e8191008e096a00bc7a7073a1a0c3d380050f4e007400b86b50d7e022c27296fd283a02bc0e283a301d202dcaa140e9821e01e413393650daa148400a88b8816f0ebc0ee80eb2c42069447b40af8f4e007404584e52dfa50740ab8931284e020cb7f85eb03760c5417f828d01b627ecae584a10892507c0598079057d02760cf80c505720694046408ba42e151404595f1116231e42908315050a525a037c84901d201ba045c09d242e161c907807307f653ec1198163062a02bc00e835128c25164424806f87320634037808a815f01cc04e8163062a0d0405792170b0e483c01b83fb29f647fc11981530146124405b81a704ce04749bb81ab0c920cd41ee8f591b020d3c1a8844f1b4e2be40a78d6082c7485c2c3920f006e0feca7d823302a60e3414282790616007405181a7016f114422a807907b9027690b858700e60feca7d91ff04660e745768377050a01dc04e8239009202dc29984810e6e36ac0d68da6813b53ec90b858706ee2bb490783fb04660ae439c86e31596050c07c8db31026023203dc02500d21fea037c6e707b50096299802500de1e140d68d6480df21a46b04047869e0c5200bc1190cfa005a014c1cb0091009e9b28c8d002a15ea00ec3a7013a01bc1068047004e054c01b801d071a09e40ea855f073e51ba00ec06f004e0274023801d041a4864907803702a600a4a198c8d0af60672014d2170a8e151410683fb2432483c01b800500f6598401480ff0ff202e41cc81b5038e4efc7d9407b841a001407481430ff100a60028f35038e3e12013c09d00de0834023801d177200a404e802700de0074023868903da08345dc807b028618b203dc3af034a) (q (ReplayFast.packedGroup 6 0x71611c80bf00ae3da20cbc453018d0486b5f8120831708e40018f69003a02ec10a8fd682ef0e1488b865b22f9046e79d81972225044e0898f7f19c5044e3be879519cd01f6008807f0225015e08d807d00ae03f45c5826703be01fc9df8215006a123440680bf12460a9402080f902d20d8c517411b80fa115403d8091011e03f4213802702360914124836305c5046e79d911108a61a140bb80c680fb0e3403e811b01fa0d0479d84272222081422880c70ba205de1ef9112823701f408d818282ab09542fd8246823701f402b81550ba2046c0a0813b00c605dc225818b02e2022c92f8a1d14221004128418b882652ac01a95cb01fa483c0e2814f014505de03e82048237015c024838f00fa055420985d10b4e148c1c6811b05de015c024876f026a050c0c580671bae05dc05681bb032a112c288810905b6131c0c283212a361c6c99f417780ae01241c6818b00ce094c07e8f3a82ab015c024815502ee062e16685ff04c905de02b8049071a05dc0a1813500fa046c0c58067015a06ec0ca8dd71ec252ac28882db067a00d47a7844b099e0d3c05b82ad111e4ef414494c682ef018c0c5822a82ab0e3402b80490282018c0c585ff1451046e0aa815314de0f54472814105bd01f602b807d01fa0b52052c2b30bf60ba203ec38d00ae0124052879b00fa05dc0a081f10682046a0f8c303009105de02b8049014a1e6c03e838d00c6094c8d4811b88a203f408d8f3a80fb05dc0a08063146a17ec03e8a2882ef099412c85fb00fa0b32052c0a506c615bc17140a580f60e3402b804902ee050c052806282ef01ec1c68057009202b4052c18b0e1607c42cd82b72bf605dc003801101490ade03d836f24520ada1c7c0630bfe09521c6c02d286601e4013807b08a2099a0f8d20f03e10ade0ef937104bd062e12980fd03be444c326818b044a445a0c5c65b12c1015e02b80fd0316077a0cbc3df2221062e07e94fb26ca01e4028818b07f2065a0c5d433005a009c0454057831603f403f867f29f63234025804100ae57ec2cd8ed506de4afca7f952a8317062c1e095e50115062e21582b68117062c04542b781fa19fc9df82b70c320d0401a8751023e11fc7fd8109181d0e1e086810f2c690e16328864d22250e0e888880b22490dfe123831b0421044e088811286f304d40d6437585ca44821b9c35d0a210dc601b94fb2436151436291c511620dda1b7d4ff00f504162fe810486db133c06342ad855a1bec05b436b88ae031a1b4c24f026a072a065c0d7023d005e00b80ca830f005c0c34365802e1bb20e7c017039d0b1600b82c48293005c0a4426f802e09ba1b1c017082d0d8600b83f686af005c1b84355802e1ffa07ac01701e90d4e00b83a88297005c0a54351802e0f921a7c01709c10d3600b913c8697005c3794347802e0d1a1a1c0171081048600b81208443005c1104341802e5c3a19fc0170e250cbe00b832e867b005c4bf433b802e1f0a19cc0170d750cd600b878e8657005c38842af802e0aba13ac01704e90c9600b83ca81a7005c0694167802e059a18fc01724690a7e00b829e8087005c0214315802e0e12080c01702010c4600b83748617005c9284307802e15b2181c017233d0bfe00b916285f7005c61042f9802e384a134c01704d10bde00b82f885e3005c70a42e1802e0b82177c0170ae50bae00b84a885d3005c4d242e7802e267a171c01717590b7e00b893a85bb005c4cd425f802e097a16bc01711e10b4600b8c8a859f005c68842cd802e2e9a161c0171a090b0600b8b22857f005c63f42bb802e342a15ac0171a110ace00b89908557005c68b42a9802e29fa153c01719750a8e00b8b248543005c68a429d802e349a14dc01719790a6600b8a80852b005c68f428f802e348a141c0171a3509fe00b8d3284f7005c6964277802e34da138c0171a1d099600b8bae84c7005c56b425d802e2eaa12cc0171765095600b8a7c849f005c5434247802e2a2211ac017150508ce00b8a528463005c545422b802e2892114c0171985089e00b8b988447005c63a4213802e32e2108c01714cd083e00b8cbe841b005c4bc420b802e1ec2104c0170f65081600b87b48407005c4d441fd802e34ea0fdc01706c907be00b836083db005c60f41e9802e308a0f3c0171849077600b8c2683ab005c51e41cb802e2cb20e1c017165106ee00b8b2a836b005c59341ad802e2c3a0d5c01715dd069e00b8b2e834b005c598419f802e282a0cec0171a71065600b8d308323005c695418f802e34820c2c0171a6905fe00b8d2e82f3005c6634175802e33120b9c017198104fe00b8c82826f0b9c15d85a2813f005c04f8136825f005c09f4125802e0bea08dc06b018d041618e804881fb005c12c40eb822a0d6c95340d98c320c7407540c781b21fdc06340f78bf6012206cc0f701b2031c08d8179018e03f40c2859f059a2954a7f80f1020a28fa07ec0c7025e03f40c28162814b02942bd411b828229a207bc0f7025e049407e40d9818e03dc08d818500c61e0497580350e4e05fc93f800f14aa479c51f80d90c4a232457988db0be2229433140f7818e05040ba80c702e6058c28b80f709a24ccc0c6c5fd063a02d402440f7802e05d40b9811b0f5e53ac0c280c7152a04ec07b41858282031a0bfc829018d05e6063813b110901f6215807c82eb) (ReplayFast.packedGroup 6 0xa840bf82e100260b1436b80330ede4a84063843b10a21f3c192800b053e026c11f806b018100fe11f8324802700c4009833102fd004e192823900620e0413d87330e76004c01f826900160a7c0ff82a100661134063940708920c1a009c031002608e201fc48305c100c60a182f6802b27b416e877713e1004e39c833104f5002e01982e10016055c00a85e3002602d44584013801600542f181570ede0b8401f895b1d3200c400380110026296c42f807a806300cc02d8031007e1dbc00580150bc6055c170895b0ad605ec1a888b10066002c0ab82e1002a178c045860d29bd00fe02980148063002c00a85e302ae00cc1709637083e160c04586d30c72025c0184015801600cc170805b001e011cb1b821d06b20052005c03300b6002c406803705c208e43b791ff242e161c1bb803f090a01dc13484730175002ea7d80330ede0b8402d800b09060f0402f806d0392186c083826712d101b6019805b018e0c9417b806d00f204da02fc03300b60b8400585770b8e19a430d80c7064a02440358b49026d011e019876f05c2016c007868d2c6e06c4023401580660b843b781b1008e005401880072436160c2c3868d1d32327499b821f00bd011e0a9857d015100c60d781b10ede00c42a192168063054c120895b01160a1413c8e9902be011a00ac1af0362054c3b782e1006256ecb0f85430b0e00541208e99007e045c0108279019902d62bb80a98b76022a00ac2e10ede00544ad80072c3e00fc17a82408117256c36981e08017032440680a90bbe178418785590a9a15140d08c8113f6002ca558517023e022c00281bd0235022e01695e91269002e2a6808b061e156400580b5047a57cc11640b5819220342ef85450a9a06842f08c8113f602a400281bd016a3704198837e801720342ef85e10a8a15340d08c8113f615640098019001626b404940c9901a043c06485170bbe078c03d40c9901a177c2f0854d0a8a06846408500811720340548e35061e53fc045801f901a08b400f822e811720342158b8b00fe05a403d40598692100c5fe81931e0d003e348880d010604bc014800f0a46022c097880d0d22003c291810f071210842e6400f8192123400280290d222034041812f001e5a8c8fe8125017e27ec18d831d054a03e4108400f805201ec08480c9091a0014348880d01060b54097800f1716142406e893123b606dc44482fd0a9a03440be8125017e016418e82a52b6a03e4115825505ee25ec300819881bb0b544068691005201ec00781b101ba09ac40695cb00722e2c064848d000a00a416a80d100b209f408e820b0e02256c37f812d2d860e5c139831d0695047601480d100b2032416a80e90f0e0b841a887050d7e27ba06ec80d01060b54348802900f6003c5c5850901921234146829306a603a417b80670649003e0848083025e0d9c048800e819300a4348880d01060b54097802d29be0d9c064810f00f6003e4de835d001e27444db83090199032640694df0a4200a43488083025e022e0d1810900f500a6348880d01060b540978517061a0474003801317160d1422a8121011603249458b010052037488d408b823a2e2c22880c705aa04bc40680830d22145c1868013000e0d140454121823a2e2c22880c705aa04bc40680830d22145c1868013000e0d1425580c901171234035808a81bb073c0c180dc823b203404182d50a1252ac28b8533023e525c49a8091005a001424680bf054a03e408d91f709561af43b78275062e163a08dc37f063a540a06ac20501d10346019820901d1030e1ef80bb870606fc0e690f280af043c189405580aa0cfc19740558faa0c9c19740418d8244a2011d6bf0409001607e8005008216042178045000a0104164842f0045012e1fe80c680830014215804100aa048408d9111018e008c0028055222640e479d804b0856186405486170afe446402b8093006a176c7fc405780fe077a02ac42b0aee19ec022c61701521862020c005085600dc2c18093025e010433d861700aa2462020c005025e10ac01b80930b06048408d8e75018e2464011c67f08ae062a002c1df00ae008c09780450082483c05d811b018e444402491130aca3cec10a82250822114488b81771eae00141a1858d105e1b7444540bb84ae077a02bc023241e048412b842702b6048c05d8250808b39d405f81288083008c024804503e2077c05f920f211a42fc01182150822095c08d8041018e06cc0f58451222e14f400140458046020c0ad95f108220d9c0eb920f008304841be4023891a02fc40680231246077a011c80d02b608ec063811b091a4234022804101062d2c3488049004604740ef830d1b9a086c0e280572235008e06380691ff2011481c8023101a0124b2687e70fda48943e880d52d8e03447fd9103018615e434b8435222e1644ace816b03ae07d414b889329f908ee246908d008a010402490390046203404183d70476024c01a8ff92c9a1fbc3e390468477114402b800283e33cec0e08f2a838b445c88785d70c9e14fa090c24d047609240e282e703ba02fc6eb8dd9024210a42158421009212340e08f2b03e20e2412c8373037604d40314259841200120f8c083070e068a090cdd704a207c411c812084a3012424681c12be23caa0f8c6190152053c30b87d30b0604da0e2c1c508aa113c00d8b8b0775)))) (q (q (ReplayFast.packedGroup 6 0x5332036c053001a0b9c2908109011e0244036857a801b014c93f897105ce014c03b81850a521b440b68511281652ac94594eb0642018c1b680cf032a00340c780e707b249ec34f92c504fd01de17380530ede018c0a180ad0a220dcc19081dd030a01dc93a827f27c6235c46d91cb109e01e415d8447003a10ec15540798da2014ca5580cf05ce14441909155055600ec91b8483031d01de000818280eb143c9dd4071a53e0602036c08908c50196000818c80bf07dc0fe4059801201f202bc00106fd015620880d880a30234002404f80020c0a026c6d706e9011e000809e808b000430c4043888a031a019c44d018d009e26580c6804b0f34063401d88a2031a00ac5330f6e04d458f4001802a099c0478015003a00043cd807b005a009a000c0fd0002003c02b802526ca0052012c01d008613fc012800101fa20340198015009e01440268673045a04ac02a81fb02b9010e00080fd101a148c03c4025800203f4406872f004a0a1c13c91ff06820a141bb838300ee15c40214025803a08140128047002a00b43e2845107d5010e88290bb038e440a012c00101fa0582011c2b90092444c0e090e4803b03f4000852300e100364b8806305960b4c0ca4001802a062400694fb00010036a7d800d002a00b45c589350a46047c04980fd03521d346e0800b26ee510a00ac0fd0a46007401280230a5a017c3cd80650be21d3403680450aee010c00a8137112206a4a8881bd029e02fc023805300b2249a00ac065002a01b62158065804a01b202fc02501fa148c02f875d101a020c103405f8046009407e852300be35344ae813724ea4ddc1ab405f803a148c393875b0afe10ac0224023804a007407e85230016008c6e08d4d01d2019474f87270eb615fc21680448047007402f842b008a16042bb802280bf009407e8b4b0d22017c29187270016007403a8389021e108c21096bf01a9017e01280fd00be1c943a680a280bf009400e80fd001e1f4c02f80010aee011202fc025003a03f429187d31902000444884930072008a012c01d000a03f401295f1042a021404680bf00bd02162c18044804b53ec012828b1485009602b80fd000a023405f80fd00ae0ddc01b8025003a1cbc04280c7285a0ed4234838308a2081436e91bf0d620a1403b4085803a0f5c04283472421021602b80fd000a02341c183df241e0ae202bc083040e148ca7d875f05160e1c08f4025804a020caf8842b09550096a7d8ee1003a001407e875915da0a2c14380f500ee0094031401d81fa148c00e805700e31d743ac87250e4e1a7c1b880a280af01c407e801d05aa00dc02b8b8b126a148c04980852be21dd409785010e96483c3cc8087050a4d12043c161013a0f8a02bc071010e58dc03880fd003a001402b808c80f301e43af408780e203f400e8523238a01e634f837080e30074036c0fd001d017e05c807080af03f490782b923fe114c06180c68067148c39391c50502015a00ec0fd29f600cc33f800b00390166299937708961dbc02c803d02760c2a02cc05902821edc5088a090652303202cc1a5054606b43908965264a53da029c0630bee04d40dd404782e20da200ac083002a1f4a021c1092e6e1f6a01fc317000900ee22580c68067006c01981d3042e04ec019c03b0066115c9a084c9018e006c227803f008604d41544043aa2e212c4108135065a0a6201fc0c7033e06d42d482a28077006c22a836503a64e1a019c4570d1e115c06396f10036113c22a8033007e00ec50d8a111432297c509403b827600ea01fc67506c900ee0638255069a0a641548a5f049d00ce22b8455018e5bc400d844f006304d40a081cb0582069c1518a5f036900ae299827503a61eda00fc29902860a5200cc019017e02e47de40199de202f47a140138d7a1e64005875929f603f4015400b8026002c019876f28963b845e486bd003200345c58817242e01ec45b92471306079424e80db00fa142200cc00b0ede59e4009c00b00661dbc00992970e4e059c29192c501c64ea4087869f0afe17c430292fd03a2052ca0380c70b7a04bc3029319089a546c24a803b2d86537c3418890802b05949754013803e006400480470062004c01f82a100161dbc01982f90a46512c16e82d913c2153c0c8817f0d9a22c40478167002a010c02d84ef030e0a240cd867b05e2486c13380b700b1007e0238031002600fc150800b0ede00cc17c852328960b7416c89e10a9e06440bf86cd0372014c0b38b8b102e024c00a8509006e010c02d84ef003e02dc48e405380161dbc019944b00a5011e0188013007e002c3b780330a46512c16e82d900fe06e40238053a42e0002023c00b1716021c4da403f80f6002c3b780330062148ca25801305ba0b644f083cf0c6e11240508109171626d2009c013006308e418b8112802b10043158ad501364e92009c14306c1002e1988013058a00c400a800b053e0b8411c80330ede09ec39c805f007e169c2e385bb018e0c9411f806b1de609a4136830701fa3d0c1c886b50c0d00fe02f8047047200c413d873b05c2004c16286d700160a7c019876f05ee1134063805300d2046438b84cd00da04049fd8f730d0600fc79e406d808e1124019405f80260b1417082e505c2004c16286d700661dbc950807880a70b8400982e50589011e00982c505c20b94005829f0062) (q (ReplayFast.packedGroup 6 0xc8456180012a6a2b045ef8ab28033003400c8001158100660068abf01a60044084801906422b0c6c39535156500660068abf14ba1b3c06982350012006c28e8ab3288e0064459401b8096004200cd29b1bca2b0a008c00d013e051c09e819e801b004400680c9003628740a0800d803a006c1b2801b010a0264006801d01160064a8b801b223a06ac02d819f00d200240488483036a0fb41d68f4507e2449a006c08b0032545c00d819f098a003426480690112069c28783ab25010066426883b01160f1400d8011033e131403488672c860eac0da4011803a006c0048135019600aa006c01d058206d428583ad07d211d400083108013007400585170ede4ccc24a928b0116006c042852d02a20014006808f00f6016c0088009006e0c340314011803a002c0a8800500021dbc94594eb0a2e024c0408083023e018c142828b00de00c41c0824e801b00743b7800b0a2e022c94593330002036400684950e720c6c035811f01b6024c008807f2ba6006402e828b00510036006800a81b30004005876f2516006c1588170807b00f40e140d78e3a05fa06ac033055100f600e800b056a00f40c8408d826a070a025c109008e047a012c0250095008e325802280ef192c03b400d811a0032068c64b029900560b78014805700ac006401380260032036c06d0029015e1768056819b03ac00a40cbade20032064c1d30019006e00d800c818f0bb411040458c960112062d36b0029030e1768338817f0bb419a40bd8c96097a05dc2ed0645013e325804e8173192c17d40b78c965ada05ac64b01c902ce3258618815f553400a40ad8c961912048c7a50019023e344800c80f71a0c00640718cfe0032035c10f0029017e325818280ab192c104404385da07ba01fc35b0029008e0068355062a1e3200ec01d01fa10ac16a802300f6076c06b94c2803b007407e842b05aa008c0ec803f2956035c0ed40418002027200ec01d03b2043c07e8001001601040358197001a09341048e831d0235ba020c00b003a024407e842b004601040578aed032e19ccaf495d2808313c427b800b003a0104b0f810f0122023c07e842b05aa10a40118001087a0c14035819700860034104824d00aa448c89989dd043207e42fe80ad01e6017a035c1510039010607e842b001d007621580fd001e024407e842b05aa008c11b920f00f610ac21380fd08aa0074006824d000201042fe809c807f00140008015007e0c6c0d3813500ad01962fe8130804703f401181c9010601c2011d5c108560194002800100a2109c059838300d6008c18e800d016a071c05784470c8a189c86440b580ca0144213800501660e0c011800d000202bc22386450c4e44ba059c427049a06fc0e6800d004643ca035c42700ca01441c1806b004711540cb800b07be2bb4342802280d7019402880af003a01a4035822a815f0004005820915d90196048842b05aa02bc05980b5011e15ec038961f08560154000809d00f61154006824d0bfa0194195912e816b010c1e895d28167024413096ce815f02bc22a84f4815f023c093842b0002002c0a48aec80e301c40e440ad86ba045478d8132815316ccae9405f84de176402f40a3863203da04fca15027608d204ec1f30699026e0628f4080b7016c00640998552025e09a82a2811b006c1a6408b86d60032023c301236e03bc24b80912c8a011c00295d3003a022c0a1814105b9022e16b8147120102269a0800c810f257c00a4085889e0032017c02f2ba501f620d874080f349fc00a40639772018c02d836b089e02cc15e841d00d208040168b852ba5018e00081ce80bb000409780ae80ab0174346800c802b01540a08055011a00542688055044e019c03c82230dae018c227803b001a05441298379089e4ef4a7f80f1086e097c6e74063802a05e40318213044e0a9c03e836b001a094c4bb927502e901f6031805500fa0532031c08b00c611540068085088e0a9a042c00102ea05e43b985fd041a093460680e10642026428881ac80f3021c03c801b012d01e603c81ad00aa021404396f1002901e604380152de201e2043c0870112003414b801500aa08340d6808b00c64a2c288927529561dbc19081ef02f205d406793e311ae236c8e588a50906035c14d81db0976143423b8213075a1d2401d82fe8117050c02a4015802a021c000817480fb006c1bc401580aa026c03e809b0116003400d845503a633c43c480148137022c006822902f21dc404b8533003611540d6803d0425025e02a808d8286018a045c089010e083411481ad02f204242fe808b0426125c19088ff2a6a0a6a045c05518b20a9c0a1953500c60a6c5fc803a811304d402a408782820152019c03300190156108807900aa08440b18a7880ab0844325808714d6000402a8a76810f084403c844714da021c00e8a790c4608443c0800114ee022c03180892cea236c45289128117000453b8a790c4608443c0952510ea2294125408991da084419083330a222822043c0790421021609c806280fb05140314079828e018e44f820e801b018c0a0800c80ef134493a8517074a097c16a406d86e60d74b2240218a620084926857a80a70db4a05400d80a600340b98001008a013c098827e80a701b403b80910a42014c173829100a6042417380cb11d501de0068173000209fc18d81dd04b6) (ReplayFast.packedGroup 6 0x1407c871d00e2006c02a801311421b4494d8233011601e40cf4021800e0044123823501ae0aa2009c007013e4c9406440118022004c010806d004600ec05c8085008a013c03d8025817a44ba011c0010022004c010806d004652ac02385170a6201a401291df094612bc0168045017a0cdc0284025a816006403694ab00ee1eec00e402380260044010806d0212127429c802302550086009801100020084012803b015601a48ef849d0156477c25784ad0946044401d94ab006a145c298802d004e0d140508083008a5d54028402782b2055c1d280a51e9601241798f32804b004400994ab008e0c84000801f008a013c03d806501ba0a0a010c011002652ac01a80470002010c07893bd016e01fc01180190a72031c02682e501da0ee4010823d01723a6c07f8de28047001c009801100fe00e405b94ab003e502ca75836d003a01a4053802f1f0e3de403883ad03d1004e0038011004a004c03c94ff01e6050c0f34013800e009438e850f00d6000400f8027002600440118029028604fc99e88d711b2120c94487d9052a1d0425d89330d4a0b8c03a880e8047009400f8143000e04fc0f3801b238601c40114029818a0402012c0010049009e0038001003e1b740018025828609ea008c007003e000400886dd003200940018072804b001c28b813529d64ccc0d381b501a60db200fc76f01a2002a008c0110082025c00bc0cb000d004609a81cb000e0004008803b098a038424181b5075a24cc41c80ef04c5004e003800304ed00460a1808c800f001c0088001006500460038141000200aa003c009000d00360228064800f001c0188067007e004402f801300f253fc9de800d012a01fc00d80910072236c3e588a50182026403080690b4e0db401d80250161004e003801100be52ac06780570a220c84033803f0062017407393e311b2236c3ec88a50026005c01d80e500c5005e262944e802703ac0184011826a00c2003c05b028600c2001c00700061cbc105806b002200f40c8804522c2579414a823501f602240bf4011800601ac397820b015a45841bd8048800f143c0038c3910ea229443880030e5e082c0358045016656a43739160800f051c00b400380121cbc0018007007a02bca30850f1872004443a88a501aa0972008c50f187221c40358e9080070044397807b0026000a008c72f002203f400f80270d4e064425a8028804f1cbc07e8011002e009c14a84bf00530c6c06c40278a1e0b1c2f3851d01be009c0148c39011e21ca00fc71f0a1e01ac3a088c5119e4a6c43b801f29ce380c61c84b30bce0a3a009c1d7017900461638012800f002403581092a6a0b1c0038191052a11bc0bf400780f601ac08495350a1e0b1c040887110e621d49448863114a0044003828f053a12fc03e82eb2835001e163800701ee1c6c38e80cd05a21adc0ce40078d4e06740a180068007082c18d8002810330e400b401f83ce020400f813e81030b94a7f803c80271c7c18c80a30136051c46288d12536209400980bb11c5004e00982c705ca02d48c0808117ca01f46da408186521da4040838a80eb208403580750d5a1062016c02d015103f607e8287008a003a01cc0390125034694580f480474c9404f400580460012032c0650009028e051800480ef01dc002401d800a00740684093803a024a080c005003a3052052c01d014a001207cc01d02aa001207ac0f50009011600e8045000903de305800481e7146400240ef87ce0012075c01d067503a600e82ae81cb102400240e3803a09d205ec0bd0009038600e831f0009013e002801d009d02e605c800481bb303400240db8c4e001206cc9ab0009035e4b3800481ab54b400240d397f20012065c9a3000902de05b800481935b7c00240b5800a007405a40b3a6c60012056c01d0166001204fd3790009026e7be8004813350fc0024091a75e0012047d1e30009022e952800481134c0c0024085815a0012040c655000901f62d6800480f7093400240718c4a0012037c5ff000901ae2fd800480cf00741674063803a0b0a02fc01d0581017600e82be80b7007415a4057803a0aca02ac6630009012e2d58004807f1dcc0024033803a09c2018c01d04a900ae00e8aa28037090c002401980be0012009c055000900463338004801b00740f64009803a00140228104800b00140a1801d0022003415a801b0d3e002400c801304f6143c3008483052a501c01982a10802035c03e40198022003400c82950053579401e401980020064008800d007a05fc13d8029032239a46c34029803a00340088191056a034c300846e80370e3400d8011001a0b8c12280fd000a019c000827b0012026c0388f44803f4cf40bf401b8286001200cc011000a003417182db032100460a0800580220424a9a8001005621c49448004800f007412a82470532246c1274005803a00140148019001a051c00b801f04aa246c1234005800a4d940028011000e2dfa002c01d001a004c00c8031003609540028057015e0a6401588711042472c4b5860301a900c60a38246805700640068009028e380c00f40298462006e0a38019801a2b0c00e8009001a00640098ac10e3a08d454e801b14ba379446b92890785006e00881092dba0074006801900262b040088a9d06be291c01f83210205006600c800d157e08d400881092dda))) (q (ReplayFast.packedGroup 4 0x240a3880080170274004c0090005001600794aa8007000c0029275002500160058005001a07f2005c011000a05fc118800b00da04d40d2400f800e033c323803a8017001c008800502fe002c0fe807b008a08c40358203017a04d400781a5006e52ac049828500b222b4085400b8022000c002808702fd000e00a80070016000c002800103f900560038017000a14cc00a819d046252ac067803b009601a4942829d29d6000400c40178002004c00c801d00a5005607a80e880270044002817e8023050c1188005800a004400f80150532004c11a813d1c06067c43781092536024405f8da303a9004e0038011002a0a6400f8005002652ac067801b03aa53fc05f88d7239648dc00080168037001c00994ab008e0c840678011002a0a6400f80050e42024447788d70552472c91b803a8027001c2998011002a0a6400f80050e42030c071801309a2091c07c80170f7a24cc34f883911ae02fc3b382e51186123c2d38790802b037c28e8011023e0434084819f027a08d401c8df2802714cc93a80e2800b001c0028011003e000412380f900361c74009819f002a08cc94888d711ba120c43b82991266005c7018234802f0044123803b002e0aa200dc005018a01b4010401585ae0052009c007000614cc03680e2800b0004008824703aa) (q (ReplayFast.packedGroup 1 0x1c0024003801601140038049000601ec007800d00da0214012800901b5000e18b8002800f01bc003401380122ae2008c1410005003e01d800d8006) (ReplayFast.packedGroup 0 0x4001801d0016004400695e50026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39761 : (runProg 6 (evenMask 217) (s39761,get4 s39761 0) p39761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h76 h78 h84 h90 h94 h104 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z7253,(R u1 Z3 1)⟩,⟨Z1175,(R Z4732 u127 127),Z1175,Z1175⟩,⟨(R u45 Z1892 45),Z5528,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u22 Z2754 22),Z6156,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3769,(R Z7492 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1342 90),(R Z5015 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2203,Z5665,Z2203,Z2203⟩,⟨Z2881,Z6490,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z584 16),(R Z4102 u76 76),Z7632,(R u16 Z584 16)⟩,⟨Z1505,Z5248,Z1505,Z1505⟩,⟨(R u109 Z2328 109),Z5759,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3090,(R Z6784 u94 94),Z3090,Z3090⟩⟩,⟨⟨Z991,Z4528,(R Z7790 u94 94),Z991⟩,⟨(R u16 Z1641 16),(R Z5338 u84 84),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2554 113),Z5835,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3273,Z6878,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7410,(R u65 Z34 65)⟩,⟨Z1191,(R (R Z4940 u76 76) u84 84),Z1191,Z1191⟩,⟨(R u104 (R u70 Z1973 70) 104),Z5544,(R u104 (R u70 Z1973 70) 104),(R u104 (R u70 Z1973 70) 104)⟩,⟨Z2790,(R Z6315 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z341,Z3826,Z7527,Z341⟩,⟨Z1377,(R Z5033 u76 76),Z1377,Z1377⟩,⟨(R u107 Z2233 107),(R Z5697 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,(R Z6572 u94 94),Z2947,Z2947⟩⟩,⟨⟨Z724,Z4216,Z7665,Z724⟩,⟨Z1572,Z5268,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5775,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3121 45),Z6804,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1007,Z4576,Z7829,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5370 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),Z5857,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3305,(R Z7086 u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7431,Z88⟩,⟨(R u8 Z1209 8),(R Z4971 u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 Z2032 104),Z5561,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2834 u127 127),(R Z6368 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),Z3866,Z7570,(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,⟨Z1410,(R Z5049 u76 76),Z1410,Z1410⟩,⟨(R u43 Z2249 43),Z5713,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2988 90),Z6616,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4280 u84 84),Z7707,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1589,Z5287,Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z5792,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3179,Z6825,Z3179,Z3179⟩⟩,⟨⟨(R u22 Z1099 22),Z4626,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1782,(R Z5388 u84 84),Z1782,Z1782⟩,⟨Z2665,Z5903,Z2665,Z2665⟩,⟨Z3337,Z7125,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7459 u94 94),Z141⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z4999 u76 76),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u104 (R Z2101 u72 72) 104),Z5577,(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,⟨(R Z2863 u40 40),Z6430,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u90 Z505 90),Z3934,(R Z7597 u94 94),(R u90 Z505 90)⟩,⟨(R Z1439 u26 26),(R Z5203 u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2310 45),Z5743,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3061,Z6712,Z3061,Z3061⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4420 u127 127),Z7765,(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1620 u127 127),Z5305,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2521 113),Z5814,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u94 94),(R Z6851 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1154,Z4684,Z1154,Z1154⟩,⟨(R Z1858 u40 40),(R Z5409 u84 84),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2713 113),Z6016,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3463,Z7168,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7261 u94 94),(R u65 Z20 65)⟩,⟨Z1179,(R Z4926 u76 76),Z1179,Z1179⟩,⟨(R u109 Z1925 109),Z5532,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R Z6198 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3797,Z7501,(R u65 Z232 65)⟩,⟨(R u90 Z1349 90),(R Z5019 u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2211 43),Z5670,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u104 Z2885 104),Z6524,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4107 u76 76),Z7647,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1510,Z5255,Z1510,Z1510⟩,⟨(R u45 Z2332 45),Z5763,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3094,Z6789,Z3094,Z3094⟩⟩,⟨⟨Z995,Z4546,(R Z7794 u94 94),Z995⟩,⟨(R u16 Z1645 16),(R Z5354 u84 84),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2558 113),(R Z5842 u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3277,Z6883,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7414 u94 94),(R u1 Z44 1)⟩,⟨Z1195,(R (R Z4944 u76 76) u84 84),Z1195,Z1195⟩,⟨(R u104 (R u70 Z1984 70) 104),Z5548,(R u104 (R u70 Z1984 70) 104),(R u104 (R u70 Z1984 70) 104)⟩,⟨Z2806,Z6332,Z2806,Z2806⟩⟩,⟨⟨Z345,Z3831,(R Z7535 u94 94),Z345⟩,⟨Z1388,(R Z5037 u76 76),Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R Z5701 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2960,(R Z6584 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z767,Z4232,Z7678,Z767⟩,⟨Z1576,Z5272,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5779,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),Z6808,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4586 u127 127),Z7846,(R u22 Z1044 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2633,(R Z5861 u127 127),Z2633,Z2633⟩,⟨Z3309,(R Z7098 u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R Z7444 u94 94),(R u1 Z101 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z4975 u76 76),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u104 Z2078 104),(R Z5565 u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R Z2839 u127 127),Z6388,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7575,(R u65 Z440 65)⟩,⟨Z1418,(R (R Z5053 u76 76) u127 127),Z1418,Z1418⟩,⟨(R u107 Z2269 107),Z5720,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2993,Z6650,Z2993,Z2993⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R Z4302 u84 84),(R Z7737 u94 94),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1593,(R Z5291 u127 127),Z1593,Z1593⟩,⟨(R u113 Z2509 113),Z5799,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3184,Z6834,Z3184,Z3184⟩⟩,⟨⟨(R u22 Z1106 22),Z4638,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u107 Z1815 107),(R Z5392 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2675,Z5976,Z2675,Z2675⟩,⟨Z3392,Z7134,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3735,Z7467,(R u8 Z159 8)⟩,⟨(R Z1279 u26 26),(R Z5003 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5581,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z6438,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z531 43),(R Z4068 u76 76),(R Z7602 u94 94),(R u43 Z531 43)⟩,⟨(R u90 Z1452 90),(R (R Z5207 u84 84) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2315 109),Z5747,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3069,Z6736,Z3069,Z3069⟩⟩,⟨⟨Z959,Z4488,(R Z7772 u94 94),Z959⟩,⟨(R Z1624 u127 127),(R Z5309 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2525 49),Z5820,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3235,(R Z6855 u94 94),Z3235,Z3235⟩⟩,⟨⟨Z1160,Z4696,Z1160,Z1160⟩,⟨(R u104 Z1869 104),(R Z5413 u84 84),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2720 113),Z6028,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3489,Z7189,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7398,(R u65 Z24 65)⟩,⟨Z1183,(R Z4930 u76 76),Z1183,Z1183⟩,⟨Z1943,Z5536,Z1943,Z1943⟩,⟨Z2777,Z6296,Z2777,Z2777⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3810,Z7508,(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5024 u76 76),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2223 43),Z5681,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,Z6540,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),(R Z4114 u76 76),(R Z7653 u94 94),(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),Z5259,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),(R Z5767 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3100,Z6794,Z3100,Z3100⟩⟩,⟨⟨Z999,Z4558,Z7808,Z999⟩,⟨Z1660,(R Z5359 u84 84),Z1660,Z1660⟩,⟨(R u49 Z2588 49),Z5848,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3281,Z7068,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7420,(R u65 Z64 65)⟩,⟨Z1199,(R (R Z4948 u76 76) u84 84),Z1199,Z1199⟩,⟨(R u70 Z1989 70),Z5552,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2813,Z6344,Z2813,Z2813⟩⟩,⟨⟨(R Z349 u72 72),Z3854,Z7541,(R Z349 u72 72)⟩,⟨Z1395,(R (R Z5041 u76 76) u127 127),Z1395,Z1395⟩,⟨(R u107 Z2241 107),Z5705,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2972 u26 26),(R Z6592 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z775 u80 80),Z4244,Z7683,(R Z775 u80 80)⟩,⟨Z1581,(R Z5276 u127 127),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5783,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3160,Z6813,Z3160,Z3160⟩⟩,⟨⟨Z1083,Z4600,Z1083,Z1083⟩,⟨Z1755,(R Z5379 u84 84),Z1755,Z1755⟩,⟨Z2648,(R Z5865 u127 127),Z2648,Z2648⟩,⟨(R Z3313 u127 127),Z7105,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7450,(R u65 Z117 65)⟩,⟨Z1219,(R Z4991 u76 76),Z1219,Z1219⟩,⟨(R u104 Z2086 104),Z5569,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2844,Z6406,Z2844,Z2844⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3879,Z7583,(R (R Z480 u14 14) u26 26)⟩,⟨Z1422,(R Z5194 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2274 107),Z5726,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3018 43),Z6692,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4392,Z7743,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z5296,Z1601,Z1601⟩,⟨(R u113 Z2513 113),(R Z5806 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3195,Z6840,Z3195,Z3195⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),Z4652,(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨(R u107 Z1828 107),(R Z5398 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2679 u84 84),Z5984,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3417,(R Z7141 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3759,Z7482,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1286 90),(R Z5007 u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2169,(R Z5585 u127 127),Z2169,Z2169⟩,⟨Z2873,Z6448,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z557 107),(R Z4082 u76 76),Z7608,(R u107 Z557 107)⟩,⟨Z1468,Z5226,Z1468,Z1468⟩,⟨(R u109 Z2320 109),(R Z5751 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3075,Z6746,Z3075,Z3075⟩⟩,⟨⟨Z980,Z4500,(R Z7777 u94 94),Z980⟩,⟨Z1629,(R Z5328 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2530 49),Z5825,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3265,Z6864,Z3265,Z3265⟩⟩,⟨⟨Z1164,(R Z4706 u127 127),Z1164,Z1164⟩,⟨(R u104 Z1876 104),(R (R Z5417 u84 84) u127 127),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2734,Z6118,Z2734,Z2734⟩,⟨Z3496,Z7215,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,Z7403,(R u65 Z28 65)⟩,⟨Z1187,(R Z4934 u76 76),Z1187,Z1187⟩,⟨(R (R Z1966 u6 6) u40 40),Z5540,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨(R Z2784 u86 86),Z6304,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u8 Z309 8),Z3820,Z7518,(R u8 Z309 8)⟩,⟨Z1361,(R (R Z5028 u76 76) u127 127),Z1361,Z1361⟩,⟨(R u107 Z2228 107),Z5685,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z6556,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4192 u84 84),(R Z7658 u94 94),(R u109 Z664 109)⟩,⟨Z1523,Z5263,Z1523,Z1523⟩,⟨(R u109 Z2360 109),Z5771,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3104,Z6798,Z3104,Z3104⟩⟩,⟨⟨Z1003,Z4568,Z7816,Z1003⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5363 u84 84),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2604 113),Z5853,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3301,(R Z7073 u94 94),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R Z7425 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1203 22),(R Z4967 u76 76),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2020 u40 40),Z5556,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2820,Z6352,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3861,Z7563,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1404,(R Z5045 u76 76),Z1404,Z1404⟩,⟨(R u43 Z2245 43),Z5709,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,(R Z6598 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u16 Z784 16),(R Z4266 u84 84),Z7693,(R u16 Z784 16)⟩,⟨Z1585,Z5282,Z1585,Z1585⟩,⟨(R u104 Z2478 104),(R Z5787 u127 127),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3171,Z6819,Z3171,Z3171⟩⟩,⟨⟨(R Z1093 u86 86),Z4614,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1778,(R Z5383 u84 84),Z1778,Z1778⟩,⟨Z2652,Z5869,Z2652,Z2652⟩,⟨Z3325,Z7111,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R Z7454 u94 94),(R u65 Z127 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R Z4995 u76 76),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨(R u104 (R Z2097 u72 72) 104),Z5573,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨Z2851,(R Z6416 u94 94),Z2851,Z2851⟩⟩,⟨⟨(R u78 Z492 78),Z3883,Z7592,(R u78 Z492 78)⟩,⟨Z1432,(R Z5199 u84 84),Z1432,Z1432⟩,⟨(R u45 Z2299 45),Z5733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),Z6700,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4408,Z7759,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1609,Z5300,Z1609,Z1609⟩,⟨(R u113 Z2517 113),(R Z5810 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u94 94),Z6846,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1149,Z4668,Z1149,Z1149⟩,⟨Z1840,(R Z5405 u84 84),Z1840,Z1840⟩,⟨(R u49 Z2688 49),(R Z5996 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3434,Z7163,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3763,Z7487,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1335 90),(R (R Z5011 u76 76) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2178,Z5659,Z2178,Z2178⟩,⟨Z2877,Z6464,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z576 16),(R Z4092 u76 76),Z7626,(R u16 Z576 16)⟩,⟨Z1483,Z5232,Z1483,Z1483⟩,⟨(R u109 Z2324 109),Z5755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3083,Z6779,Z3083,Z3083⟩⟩,⟨⟨(R Z985 u84 84),Z4514,(R Z7781 u94 94),(R Z985 u84 84)⟩,⟨Z1634,(R Z5332 u84 84),Z1634,Z1634⟩,⟨(R u113 Z2550 113),Z5829,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3269,Z6868,Z3269,Z3269⟩⟩,⟨⟨Z1168,Z4716,Z1168,Z1168⟩,⟨(R u104 Z1882 104),Z5524,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2746,(R Z6136 u94 94),Z2746,Z2746⟩,⟨Z3505,(R Z7229 u94 94),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3528,Z7256,(R u1 Z9 1)⟩,⟨Z1176,(R (R Z4921 u76 76) u84 84),Z1176,Z1176⟩,⟨(R u45 Z1904 45),Z5529,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2755,Z6160,Z2755,Z2755⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3773,Z7493,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1343 90),(R Z5016 u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2204,Z5667,Z2204,Z2204⟩,⟨(R u104 Z2882 104),Z6492,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z589,(R Z4104 u76 76),(R Z7634 u94 94),Z589⟩,⟨Z1506,Z5252,Z1506,Z1506⟩,⟨Z2329,(R Z5760 u127 127),Z2329,Z2329⟩,⟨Z3091,Z6785,Z3091,Z3091⟩⟩,⟨⟨Z992,Z4536,(R Z7791 u94 94),Z992⟩,⟨(R u16 Z1642 16),(R (R Z5339 u84 84) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2555 113),(R Z5836 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3274,Z6879,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7411,(R u1 Z38 1)⟩,⟨Z1192,(R (R Z4941 u76 76) u84 84),Z1192,Z1192⟩,⟨(R u70 Z1976 70),Z5545,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2795,(R Z6316 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z342,Z3827,(R Z7531 u94 94),Z342⟩,⟨Z1383,(R Z5034 u76 76),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z5698,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2949,(R Z6574 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z732 16),Z4220,Z7666,(R u16 Z732 16)⟩,⟨Z1573,Z5269,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5776,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3137 109),Z6805,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1008,Z4580,Z7843,Z1008⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5372 u84 84) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),Z5858,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3306,Z7091,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,Z7432,(R u1 Z89 1)⟩,⟨(R u8 Z1211 8),(R Z4972 u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2048,Z5562,Z2048,Z2048⟩,⟨(R Z2835 u127 127),Z6372,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z406,Z3868,Z7571,Z406⟩,⟨Z1411,(R (R Z5050 u76 76) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2250 43),Z5714,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2989,Z6620,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4288 u84 84),Z7708,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1590,Z5288,Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z5793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3180,Z6827,Z3180,Z3180⟩⟩,⟨⟨(R u22 Z1100 22),Z4628,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1784,(R (R Z5389 u84 84) u127 127),Z1784,Z1784⟩,⟨Z2666,Z5960,Z2666,Z2666⟩,⟨Z3339,(R Z7128 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3719,(R Z7460 u94 94),(R u8 Z148 8)⟩,⟨Z1254,(R Z5000 u76 76),Z1254,Z1254⟩,⟨Z2102,Z5578,Z2102,Z2102⟩,⟨(R Z2864 u40 40),Z6432,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z512,(R Z4056 u76 76),(R Z7598 u94 94),Z512⟩,⟨(R u90 Z1440 90),(R Z5204 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),Z5744,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3063,Z6733,Z3063,Z3063⟩⟩,⟨⟨Z936,Z4472,Z7768,Z936⟩,⟨(R Z1621 u127 127),(R Z5306 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2522,(R Z5815 u127 127),Z2522,Z2522⟩,⟨Z3220,(R Z6852 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1155,Z4688,Z1155,Z1155⟩,⟨(R Z1859 u40 40),(R Z5410 u84 84),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2714 113),Z6018,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3465,Z7169,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R Z7264 u94 94),(R u65 Z21 65)⟩,⟨Z1180,(R Z4927 u76 76),Z1180,Z1180⟩,⟨(R u109 Z1930 109),Z5533,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2771,Z6218,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7502,(R u65 Z237 65)⟩,⟨(R u90 Z1353 90),(R (R Z5020 u76 76) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2212 43),(R Z5671 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2886 104),Z6532,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4108 u76 76),Z7648,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1513 u94 94),Z5256,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),Z5764,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3096,Z6790,Z3096,Z3096⟩⟩,⟨⟨Z996,(R Z4552 u127 127),(R Z7795 u94 94),Z996⟩,⟨Z1647,(R Z5356 u84 84),Z1647,Z1647⟩,⟨Z2574,Z5843,Z2574,Z2574⟩,⟨Z3278,Z7040,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7415,(R u1 Z45 1)⟩,⟨Z1196,(R (R Z4945 u76 76) u84 84),Z1196,Z1196⟩,⟨(R u104 (R u70 Z1985 70) 104),Z5549,(R u104 (R u70 Z1985 70) 104),(R u104 (R u70 Z1985 70) 104)⟩,⟨Z2807,Z6334,Z2807,Z2807⟩⟩,⟨⟨Z346,Z3835,(R Z7536 u94 94),Z346⟩,⟨Z1391,(R Z5038 u76 76),Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z5702,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2968 u26 26),(R Z6586 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z772 u80 80),Z4236,Z7679,(R Z772 u80 80)⟩,⟨Z1578,Z5273,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5780,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),(R Z6809 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u22 Z1050 22),(R Z4588 u127 127),Z7847,(R u22 Z1050 22)⟩,⟨Z1731,(R Z5376 u84 84),Z1731,Z1731⟩,⟨Z2645,(R Z5862 u127 127),Z2645,Z2645⟩,⟨Z3310,Z7100,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z7445,(R u1 Z104 1)⟩,⟨(R u22 Z1216 22),(R Z4976 u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u104 Z2080 104),Z5566,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2840,Z6392,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),Z3876,Z7576,(R u65 Z449 65)⟩,⟨Z1419,(R Z5054 u76 76),Z1419,Z1419⟩,⟨(R u107 Z2270 107),Z5721,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4304 u84 84),(R Z7738 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1597,Z5293,Z1597,Z1597⟩,⟨(R u113 Z2510 113),Z5800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3185,Z6835,Z3185,Z3185⟩⟩,⟨⟨(R u22 Z1108 22),Z4640,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u107 Z1818 107),(R Z5393 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2676 u84 84),Z5978,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3395,(R Z7137 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3739,Z7473,(R u8 Z160 8)⟩,⟨(R u90 Z1281 90),(R Z5004 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5582,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u104 Z2869 104),Z6440,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4076 u76 76),(R Z7603 u94 94),(R u107 Z551 107)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5223,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z5748,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3070,Z6738,Z3070,Z3070⟩⟩,⟨⟨Z960,Z4492,(R Z7773 u94 94),Z960⟩,⟨Z1625,Z5310,Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z5821,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3236,Z6858,Z3236,Z3236⟩⟩,⟨⟨Z1161,Z4700,Z1161,Z1161⟩,⟨(R u104 Z1870 104),(R (R Z5414 u84 84) u127 127),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2725 113),Z6110,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3491,Z7190,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7399,(R u65 Z25 65)⟩,⟨Z1184,(R Z4931 u76 76),Z1184,Z1184⟩,⟨Z1949,Z5537,Z1949,Z1949⟩,⟨Z2781,Z6298,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3811,Z7511,(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5025 u76 76),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2225 43),Z5682,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z6550,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4116 u76 76),(R Z7655 u94 94),(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),Z5260,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2357 109),Z5768,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3101,Z6795,Z3101,Z3101⟩⟩,⟨⟨Z1000,Z4560,Z7811,Z1000⟩,⟨Z1669,(R Z5360 u84 84),Z1669,Z1669⟩,⟨(R u49 Z2591 49),(R Z5849 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3282,Z7069,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,Z7421,(R u65 Z65 65)⟩,⟨Z1200,(R (R Z4949 u76 76) u84 84),Z1200,Z1200⟩,⟨Z1996,Z5553,Z1996,Z1996⟩,⟨Z2816,Z6346,Z2816,Z2816⟩⟩,⟨⟨(R Z350 u72 72),Z3858,Z7542,(R Z350 u72 72)⟩,⟨Z1397,(R Z5042 u76 76),Z1397,Z1397⟩,⟨Z2242,(R Z5706 u127 127),Z2242,Z2242⟩,⟨Z2973,(R Z6594 u94 94),Z2973,Z2973⟩⟩,⟨⟨Z776,Z4246,Z7684,Z776⟩,⟨Z1582,Z5279,Z1582,Z1582⟩,⟨Z2435,Z5784,Z2435,Z2435⟩,⟨Z3162,Z6814,Z3162,Z3162⟩⟩,⟨⟨(R Z1089 u86 86),Z4604,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1756,(R Z5380 u84 84),Z1756,Z1756⟩,⟨Z2649,Z5866,Z2649,Z2649⟩,⟨(R Z3314 u127 127),Z7106,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,Z7451,(R u65 Z118 65)⟩,⟨(R u8 Z1220 8),(R Z4992 u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u104 Z2087 104),Z5570,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2845,Z6410,Z2845,Z2845⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3880,Z7584,(R (R Z484 u14 14) u26 26)⟩,⟨Z1423,(R Z5196 u84 84),Z1423,Z1423⟩,⟨(R u107 Z2276 107),Z5727,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),Z6694,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4396,Z7744,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1603,(R Z5297 u127 127),Z1603,Z1603⟩,⟨(R u113 Z2514 113),Z5807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3198,Z6843,Z3198,Z3198⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),Z4656,(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R u107 Z1830 107),(R Z5400 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2680 u84 84),Z5992,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3418,(R Z7142 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3760,Z7483,(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1287 90),(R Z5008 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(R Z5586 u127 127),Z2175,Z2175⟩,⟨(R u104 Z2874 104),Z6456,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4084 u76 76),Z7614,(R u107 Z558 107)⟩,⟨Z1471,Z5228,Z1471,Z1471⟩,⟨(R u109 Z2321 109),(R Z5752 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3076,Z6751,Z3076,Z3076⟩⟩,⟨⟨Z981,Z4504,(R Z7778 u94 94),Z981⟩,⟨Z1630,(R Z5329 u84 84),Z1630,Z1630⟩,⟨(R u49 Z2531 49),Z5826,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3266,Z6865,Z3266,Z3266⟩⟩,⟨⟨Z1165,(R Z4708 u127 127),Z1165,Z1165⟩,⟨Z1879,Z5521,Z1879,Z1879⟩,⟨Z2737,Z6120,Z2737,Z2737⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3599,Z7406,(R u65 Z29 65)⟩,⟨Z1188,(R Z4935 u76 76),Z1188,Z1188⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5541 u127 127),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R Z2785 u86 86),Z6312,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u8 Z310 8),Z3821,(R Z7522 u94 94),(R u8 Z310 8)⟩,⟨Z1362,(R Z5030 u76 76),Z1362,Z1362⟩,⟨(R u107 Z2229 107),Z5688,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z6558,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4206,(R Z7659 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u22 Z1528 22),Z5264,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2361 109),Z5772,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,Z6801,Z3105,Z3105⟩⟩,⟨⟨Z1004,Z4570,Z7823,Z1004⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5364 u84 84),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2605 113),Z5854,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3302,Z7077,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7426,(R u65 Z69 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z4968 u76 76),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R Z2021 u40 40),Z5557,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2823,Z6356,Z2823,Z2823⟩⟩,⟨⟨(R u8 Z359 8),Z3862,Z7567,(R u8 Z359 8)⟩,⟨Z1407,(R (R Z5046 u76 76) u127 127),Z1407,Z1407⟩,⟨(R u43 Z2246 43),Z5710,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2984,(R Z6599 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4274 u84 84),(R Z7700 u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1586,Z5283,Z1586,Z1586⟩,⟨(R Z2484 u80 80),(R Z5788 u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3173,(R Z6820 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z1094,Z4616,Z1094,Z1094⟩,⟨Z1779,(R Z5384 u84 84),Z1779,Z1779⟩,⟨Z2659,(R Z5870 u127 127),Z2659,Z2659⟩,⟨Z3326,Z7114,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R Z7456 u94 94),(R u65 Z128 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(R Z4996 u76 76),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u104 (R Z2098 u72 72) 104),Z5574,(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨Z2853,Z6418,Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3884,Z7593,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1433,(R Z5200 u84 84),Z1433,Z1433⟩,⟨(R u45 Z2300 45),Z5739,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3047 u127 127),Z6705,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z883,Z4412,Z7761,Z883⟩,⟨Z1610,(R Z5302 u127 127),Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z5811,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u94 94),Z6847,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z1150,(R Z4672 u127 127),Z1150,Z1150⟩,⟨Z1841,(R Z5406 u84 84),Z1841,Z1841⟩,⟨Z2705,Z6000,Z2705,Z2705⟩,⟨Z3437,Z7164,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3764,Z7489,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1336 90),(R Z5012 u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2179,(R Z5662 u127 127),Z2179,Z2179⟩,⟨(R u104 Z2878 104),Z6476,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4096 u76 76),Z7627,(R u16 Z577 16)⟩,⟨Z1490,Z5233,Z1490,Z1490⟩,⟨(R u109 Z2325 109),Z5756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3085,Z6780,Z3085,Z3085⟩⟩,⟨⟨(R Z986 u84 84),Z4516,(R Z7787 u94 94),(R Z986 u84 84)⟩,⟨(R u16 Z1637 16),(R Z5334 u84 84),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2551 113),Z5830,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3270,Z6874,Z3270,Z3270⟩⟩,⟨⟨Z1169,(R Z4720 u127 127),Z1169,Z1169⟩,⟨Z1883,Z5525,Z1883,Z1883⟩,⟨Z2748,Z6140,Z2748,Z2748⟩,⟨Z3506,Z7230,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7257 u94 94),(R u1 Z18 1)⟩,⟨Z1177,(R Z4923 u76 76),Z1177,Z1177⟩,⟨(R u109 Z1918 109),Z5530,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2762,Z6168,Z2762,Z2762⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3793,Z7496,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1347 90),(R Z5017 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2205,Z5668,Z2205,Z2205⟩,⟨(R u104 Z2883 104),(R Z6500 u94 94),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z618,(R Z4105 u76 76),Z7639,Z618⟩,⟨Z1507,Z5253,Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z5761,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3092,Z6786,Z3092,Z3092⟩⟩,⟨⟨Z993,Z4540,(R Z7792 u94 94),Z993⟩,⟨Z1643,(R Z5352 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2556 113),(R Z5837 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3275,Z6880,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7412,(R u1 Z39 1)⟩,⟨Z1193,(R (R Z4942 u76 76) u84 84),Z1193,Z1193⟩,⟨(R u70 Z1979 70),Z5546,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2796,Z6320,Z2796,Z2796⟩⟩,⟨⟨Z343,Z3829,(R Z7532 u94 94),Z343⟩,⟨Z1385,(R (R Z5035 u76 76) u127 127),Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z5699,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,(R Z6576 u94 94),Z2952,Z2952⟩⟩,⟨⟨Z750,Z4224,Z7669,Z750⟩,⟨Z1574,Z5270,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5777,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3139 109),Z6806,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1009,Z4582,Z7844,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R Z5859 u127 127),Z2626,Z2626⟩,⟨Z3307,Z7092,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,Z7433,(R u1 Z91 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z4973 u76 76),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u104 Z2076 104),Z5563,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2837 u127 127),Z6384,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7573,(R u1 Z414 1)⟩,⟨Z1412,(R Z5051 u76 76),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z5715,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2990 90),Z6628,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4294 u84 84),(R Z7733 u94 94),(R u16 Z796 16)⟩,⟨Z1591,Z5289,Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z5794,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3181,Z6828,Z3181,Z3181⟩⟩,⟨⟨(R u22 Z1102 22),Z4632,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u43 Z1789 43),(R Z5390 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2668,Z5970,Z2668,Z2668⟩,⟨Z3351,Z7132,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3721,Z7463,(R u8 Z154 8)⟩,⟨(R Z1275 u26 26),(R (R Z5001 u76 76) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5579,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u40 40),Z6434,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4058 u76 76) u84 84),(R Z7600 u94 94),(R u43 Z519 43)⟩,⟨(R u90 Z1443 90),(R Z5205 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2313 109),Z5745,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3065,Z6734,Z3065,Z3065⟩⟩,⟨⟨Z941,Z4476,(R Z7769 u94 94),Z941⟩,⟨(R Z1622 u127 127),Z5307,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2523 49),(R Z5816 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3232,(R Z6853 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z1158,(R Z4692 u127 127),Z1158,Z1158⟩,⟨(R Z1862 u40 40),(R (R Z5411 u84 84) u127 127),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2718 113),Z6020,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3469,Z7170,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z7283,(R u65 Z22 65)⟩,⟨Z1181,(R Z4928 u76 76),Z1181,Z1181⟩,⟨(R u109 Z1931 109),Z5534,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2772,Z6230,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7503 u94 94),(R u65 Z239 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5022 u76 76),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2213 43),Z5676,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2888,(R Z6534 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4110 u76 76),Z7649,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1514 u94 94),(R Z5257 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2335 45),Z5765,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3098,Z6792,Z3098,Z3098⟩⟩,⟨⟨Z997,Z4554,(R Z7796 u94 94),Z997⟩,⟨Z1656,(R Z5357 u84 84),Z1656,Z1656⟩,⟨(R u49 Z2576 49),(R Z5846 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3279,Z7041,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3637,Z7418,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1197,(R (R Z4946 u76 76) u84 84),Z1197,Z1197⟩,⟨(R u70 Z1987 70),(R Z5550 u127 127),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2809,Z6336,Z2809,Z2809⟩⟩,⟨⟨(R Z347 u72 72),Z3847,(R Z7537 u94 94),(R Z347 u72 72)⟩,⟨Z1393,(R Z5039 u76 76),Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z5703,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2970 u26 26),(R Z6588 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z773 u80 80),Z4238,Z7681,(R Z773 u80 80)⟩,⟨Z1579,Z5274,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5781,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3153 u127 127),Z6810,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1068,Z4592,Z7850,Z1068⟩,⟨Z1742,(R Z5377 u84 84),Z1742,Z1742⟩,⟨Z2646,Z5863,Z2646,Z2646⟩,⟨(R Z3311 u127 127),Z7102,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,Z7448,(R u65 Z115 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z4977 u76 76),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u104 Z2081 104),Z5567,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2841,Z6402,Z2841,Z2841⟩⟩,⟨⟨Z455,Z3877,Z7577,Z455⟩,⟨Z1420,(R (R Z5055 u76 76) u127 127),Z1420,Z1420⟩,⟨(R u107 Z2271 107),Z5722,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),Z6680,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4384,(R Z7739 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5294,Z1599,Z1599⟩,⟨(R u113 Z2511 113),(R Z5801 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3186,Z6837,Z3186,Z3186⟩⟩,⟨⟨(R u22 Z1110 22),Z4644,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u107 Z1819 107),(R Z5394 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2677 u84 84),Z5980,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3397,(R Z7138 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3756,Z7479,Z161⟩,⟨(R u90 Z1283 90),(R Z5005 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5583 u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z6442,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z554 107),(R Z4078 u76 76),(R Z7604 u94 94),(R u107 Z554 107)⟩,⟨Z1466,Z5224,Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z5749 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3073,(R Z6739 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z962,Z4496,(R Z7774 u94 94),Z962⟩,⟨Z1626,(R Z5311 u127 127),Z1626,Z1626⟩,⟨(R u49 Z2528 49),Z5823,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,Z6859,Z3237,Z3237⟩⟩,⟨⟨Z1162,Z4702,Z1162,Z1162⟩,⟨Z1873,(R Z5415 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z6112,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3493,(R Z7193 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7401,(R u65 Z26 65)⟩,⟨Z1185,(R Z4932 u76 76),Z1185,Z1185⟩,⟨(R Z1964 u40 40),Z5538,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2782 u86 86),Z6300,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z300,Z3816,(R Z7513 u94 94),Z300⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5026 u76 76),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2226 107),Z5683,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z6552,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4118 u76 76) u127 127),(R Z7656 u94 94),(R u109 Z660 109)⟩,⟨Z1518,Z5261,Z1518,Z1518⟩,⟨(R u109 Z2358 109),Z5769,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3102,Z6796,Z3102,Z3102⟩⟩,⟨⟨Z1001,Z4564,Z7813,Z1001⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5361 u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),Z5850,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3283,Z7070,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,Z7422,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1201,(R (R Z4950 u76 76) u84 84),Z1201,Z1201⟩,⟨(R Z2017 u40 40),Z5554,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2817,Z6348,Z2817,Z2817⟩⟩,⟨⟨(R Z351 u72 72),Z3859,Z7557,(R Z351 u72 72)⟩,⟨Z1399,(R Z5043 u76 76),Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R Z5707 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2976 90),(R Z6596 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4248,Z7686,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1583,Z5280,Z1583,Z1583⟩,⟨(R Z2456 u40 40),(R Z5785 u127 127),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3165,Z6817,Z3165,Z3165⟩⟩,⟨⟨(R Z1090 u86 86),Z4608,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1768,(R (R Z5381 u84 84) u127 127),Z1768,Z1768⟩,⟨Z2650,(R Z5867 u127 127),Z2650,Z2650⟩,⟨(R Z3315 u127 127),Z7108,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,Z7452,(R u65 Z125 65)⟩,⟨(R u8 Z1221 8),(R Z4993 u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u104 Z2089 104),(R Z5571 u127 127),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2847,Z6412,Z2847,Z2847⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3881,(R Z7588 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1430,(R Z5197 u84 84),Z1430,Z1430⟩,⟨(R Z2294 u76 76),Z5729,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3033 107),Z6696,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4400,Z7747,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,Z5298,Z1604,Z1604⟩,⟨(R u113 Z2515 113),Z5808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3201,Z6844,Z3201,Z3201⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),Z4660,(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z1833,(R (R Z5402 u84 84) u127 127),Z1833,Z1833⟩,⟨Z2681,(R Z5993 u94 94),Z2681,Z2681⟩,⟨Z3432,(R Z7143 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3761,Z7484,(R (R Z190 u72 72) u84 84)⟩,⟨Z1293,(R Z5009 u76 76),Z1293,Z1293⟩,⟨Z2176,Z5653,Z2176,Z2176⟩,⟨Z2875,(R Z6458 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z567,(R Z4086 u76 76),Z7623,Z567⟩,⟨Z1472,Z5230,Z1472,Z1472⟩,⟨(R u109 Z2322 109),Z5753,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3077,(R Z6755 u94 94),Z3077,Z3077⟩⟩,⟨⟨(R Z983 u84 84),Z4508,(R Z7779 u94 94),(R Z983 u84 84)⟩,⟨(R u16 Z1631 16),(R Z5330 u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2532 49),(R Z5827 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3267,Z6866,Z3267,Z3267⟩⟩,⟨⟨Z1166,Z4710,Z1166,Z1166⟩,⟨(R u104 Z1880 104),Z5522,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u22 Z2743 22),Z6132,(R u22 Z2743 22),(R u22 Z2743 22)⟩,⟨Z3500,(R Z7218 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3606,Z7407,(R u65 Z30 65)⟩,⟨Z1189,(R (R Z4936 u76 76) u127 127),Z1189,Z1189⟩,⟨(R (R Z1969 u6 6) u40 40),Z5542,(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R Z2786 u86 86),(R Z6313 u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z320,Z3823,Z7523,Z320⟩,⟨Z1365,(R Z5031 u76 76),Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z5689,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z6560,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4208,Z7660,(R u78 (R u70 Z715 70) 78)⟩,⟨(R u22 Z1534 22),Z5266,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5773 u127 127),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3108 45),Z6802,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1005,Z4572,Z7825,Z1005⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5367 u84 84),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2612 113),Z5855,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3303,Z7078,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7429,(R u65 Z70 65)⟩,⟨(R u22 Z1205 22),(R Z4969 u76 76),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u104 Z2026 104),(R Z5558 u127 127),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2829,Z6364,Z2829,Z2829⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3863,Z7568,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1408,(R Z5047 u76 76),Z1408,Z1408⟩,⟨(R u43 Z2247 43),Z5711,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2985 90),(R Z6600 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4276 u84 84),(R Z7701 u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1587,(R Z5284 u127 127),Z1587,Z1587⟩,⟨(R u49 Z2490 49),Z5790,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3176,Z6822,Z3176,Z3176⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4620 u127 127),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1780,(R Z5385 u84 84),Z1780,Z1780⟩,⟨Z2660,(R Z5871 u127 127),Z2660,Z2660⟩,⟨Z3327,Z7116,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R Z7457 u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z4997 u76 76),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u104 (R Z2099 u72 72) 104),Z5575,(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,⟨Z2855,Z6420,Z2855,Z2855⟩⟩,⟨⟨(R u78 Z503 78),Z3885,Z7595,(R u78 Z503 78)⟩,⟨(R Z1434 u26 26),(R Z5201 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2306 45),Z5740,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,Z6708,Z3052,Z3052⟩⟩,⟨⟨(R Z907 u26 26),Z4414,Z7763,(R Z907 u26 26)⟩,⟨Z1612,Z5303,Z1612,Z1612⟩,⟨(R u113 Z2519 113),Z5812,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u94 94),(R Z6848 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z1151,Z4676,Z1151,Z1151⟩,⟨Z1847,(R (R Z5407 u84 84) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3439,Z7166,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3765,Z7490,(R u1 Z206 1)⟩,⟨(R u90 Z1337 90),(R Z5013 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2201,Z5663,Z2201,Z2201⟩,⟨Z2879,Z6478,Z2879,Z2879⟩⟩,⟨⟨Z579,(R Z4098 u76 76),Z7628,Z579⟩,⟨Z1492,(R Z5234 u127 127),Z1492,Z1492⟩,⟨(R u109 Z2326 109),Z5757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3087,Z6781,Z3087,Z3087⟩⟩,⟨⟨Z988,Z4520,(R Z7788 u94 94),Z988⟩,⟨Z1638,(R Z5335 u84 84),Z1638,Z1638⟩,⟨(R u113 Z2552 113),(R Z5831 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3271,Z6875,Z3271,Z3271⟩⟩,⟨⟨Z1172,Z4724,Z1172,Z1172⟩,⟨Z1887,Z5526,Z1887,Z1887⟩,⟨(R u22 Z2749 22),Z6152,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3517,Z7234,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R Z7260 u94 94),(R u65 Z19 65)⟩,⟨Z1178,(R Z4925 u76 76),Z1178,Z1178⟩,⟨(R u109 Z1924 109),(R Z5531 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2763,Z6182,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z231 65),Z3794,Z7497,(R u65 Z231 65)⟩,⟨(R u90 Z1348 90),(R Z5018 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2206,Z5669,Z2206,Z2206⟩,⟨Z2884,Z6518,Z2884,Z2884⟩⟩,⟨⟨(R u45 Z634 45),(R Z4106 u76 76),(R Z7643 u94 94),(R u45 Z634 45)⟩,⟨Z1509,Z5254,Z1509,Z1509⟩,⟨(R u45 Z2331 45),Z5762,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,Z6788,Z3093,Z3093⟩⟩,⟨⟨Z994,Z4544,(R Z7793 u94 94),Z994⟩,⟨(R u16 Z1644 16),(R Z5353 u84 84),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2557 113),Z5839,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3276,Z6882,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7413,(R u1 Z43 1)⟩,⟨Z1194,(R (R Z4943 u76 76) u84 84),Z1194,Z1194⟩,⟨(R u104 (R u70 Z1982 70) 104),Z5547,(R u104 (R u70 Z1982 70) 104),(R u104 (R u70 Z1982 70) 104)⟩,⟨Z2797,Z6330,Z2797,Z2797⟩⟩,⟨⟨Z344,Z3830,(R Z7534 u94 94),Z344⟩,⟨Z1387,(R Z5036 u76 76),Z1387,Z1387⟩,⟨(R u107 Z2236 107),Z5700,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2958,(R Z6582 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z764,Z4228,Z7672,Z764⟩,⟨Z1575,Z5271,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5778 u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3141 109),Z6807,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1042,Z4584,Z7845,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5374 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z5860,Z2628,Z2628⟩,⟨Z3308,Z7095,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,Z7436,(R u1 Z100 1)⟩,⟨(R u22 Z1214 22),(R Z4974 u76 76),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u104 Z2077 104),Z5564,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2838 u127 127),Z6386,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,Z7574,(R u65 Z434 65)⟩,⟨Z1413,(R Z5052 u76 76),Z1413,Z1413⟩,⟨(R u43 Z2252 43),(R Z5716 u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2991 90),Z6638,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4296 u84 84),(R Z7736 u94 94),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1592,Z5290,Z1592,Z1592⟩,⟨(R u113 Z2508 113),Z5798,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3182,(R Z6830 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u22 Z1104 22),Z4636,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1807,(R Z5391 u84 84),Z1807,Z1807⟩,⟨Z2671,Z5972,Z2671,Z2671⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3722,Z7464,(R u8 Z158 8)⟩,⟨(R Z1276 u26 26),(R Z5002 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5580 u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u40 40),Z6436,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4060 u76 76) u84 84),(R Z7601 u94 94),(R u43 Z522 43)⟩,⟨Z1446,(R Z5206 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2314 109),(R Z5746 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,Z6735,Z3067,Z3067⟩⟩,⟨⟨Z958,Z4484,(R Z7771 u94 94),Z958⟩,⟨(R Z1623 u127 127),Z5308,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2524 49),Z5817,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3234,(R Z6854 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z1159,Z4694,Z1159,Z1159⟩,⟨(R Z1863 u40 40),(R Z5412 u84 84),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2719 113),Z6025,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3488,Z7172,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7289,(R u65 Z23 65)⟩,⟨Z1182,(R Z4929 u76 76),Z1182,Z1182⟩,⟨Z1939,Z5535,Z1939,Z1939⟩,⟨Z2774,Z6294,Z2774,Z2774⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3806,Z7507,(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5023 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2222 43),(R Z5679 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z6536 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4112 u76 76),(R Z7652 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1515 u94 94),Z5258,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2337 45),Z5766,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3099,Z6793,Z3099,Z3099⟩⟩,⟨⟨Z998,Z4556,Z7799,Z998⟩,⟨Z1658,(R Z5358 u84 84),Z1658,Z1658⟩,⟨(R u49 Z2579 49),Z5847,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3280,(R Z7044 u94 94),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7419,(R u65 Z63 65)⟩,⟨Z1198,(R (R Z4947 u76 76) u84 84),Z1198,Z1198⟩,⟨(R u70 Z1988 70),Z5551,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2810,Z6340,Z2810,Z2810⟩⟩,⟨⟨(R Z348 u72 72),Z3848,(R Z7538 u94 94),(R Z348 u72 72)⟩,⟨Z1394,(R Z5040 u76 76),Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R Z5704 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2971 u26 26),(R Z6590 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z774 u80 80),Z4240,Z7682,(R Z774 u80 80)⟩,⟨Z1580,Z5275,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5782 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,Z6811,Z3158,Z3158⟩⟩,⟨⟨Z1082,Z4596,Z7851,Z1082⟩,⟨Z1754,(R Z5378 u84 84),Z1754,Z1754⟩,⟨Z2647,Z5864,Z2647,Z2647⟩,⟨(R Z3312 u127 127),Z7103,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7449,(R u65 Z116 65)⟩,⟨(R u8 Z1218 8),(R (R Z4978 u76 76) u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 Z2083 104),Z5568,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2842,Z6404,Z2842,Z2842⟩⟩,⟨⟨Z459,Z3878,Z7578,Z459⟩,⟨Z1421,(R (R Z5056 u76 76) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R Z5724 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3009 43),Z6688,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4388,(R Z7740 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1600,Z5295,Z1600,Z1600⟩,⟨(R u113 Z2512 113),Z5803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3189,(R Z6839 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u22 Z1113 22),(R Z4648 u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u107 Z1827 107),(R (R Z5396 u84 84) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u84 84),Z5982,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3399,(R Z7140 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z165,Z3758,Z7480,Z165⟩,⟨(R u90 Z1284 90),(R Z5006 u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2155,Z5584,Z2155,Z2155⟩,⟨(R u104 Z2872 104),Z6446,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4080 u76 76),Z7607,(R u107 Z556 107)⟩,⟨Z1467,Z5225,Z1467,Z1467⟩,⟨(R u109 Z2319 109),Z5750,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3074,Z6743,Z3074,Z3074⟩⟩,⟨⟨Z979,Z4498,(R Z7775 u94 94),Z979⟩,⟨(R u16 Z1628 16),(R Z5312 u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2529 49),Z5824,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3264,Z6861,Z3264,Z3264⟩⟩,⟨⟨Z1163,Z4704,Z1163,Z1163⟩,⟨(R u104 Z1875 104),(R (R Z5416 u84 84) u127 127),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2731,Z6116,Z2731,Z2731⟩,⟨Z3495,(R Z7206 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7402 u94 94),(R u65 Z27 65)⟩,⟨Z1186,(R Z4933 u76 76),Z1186,Z1186⟩,⟨(R (R Z1965 u6 6) u40 40),Z5539,(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨(R Z2783 u86 86),Z6302,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u8 Z308 8),Z3818,Z7517,(R u8 Z308 8)⟩,⟨Z1360,(R Z5027 u76 76),Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z5684,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),Z6554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4120 u76 76) u127 127),(R Z7657 u94 94),(R u109 Z663 109)⟩,⟨(R u22 Z1521 22),Z5262,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5770,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3103,(R Z6797 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z1002,Z4566,Z7814,Z1002⟩,⟨(R Z1673 u94 94),(R (R Z5362 u84 84) u127 127),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2603 113),(R Z5852 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3284,Z7072,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,Z7424,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u22 Z1202 22),(R (R (R Z4951 u76 76) u84 84) u127 127),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2018 u40 40),Z5555,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2819,Z6350,Z2819,Z2819⟩⟩,⟨⟨Z352,Z3860,Z7558,Z352⟩,⟨Z1403,(R Z5044 u76 76),Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z5708,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2979 90),(R Z6597 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4252 u127 127),Z7692,(R u16 Z783 16)⟩,⟨Z1584,Z5281,Z1584,Z1584⟩,⟨(R u104 Z2475 104),Z5786,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3169,Z6818,Z3169,Z3169⟩⟩,⟨⟨(R Z1091 u86 86),Z4612,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1772,(R Z5382 u84 84),Z1772,Z1772⟩,⟨Z2651,(R Z5868 u127 127),Z2651,Z2651⟩,⟨Z3322,(R Z7109 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R Z7453 u94 94),(R u65 Z126 65)⟩,⟨Z1236,(R Z4994 u76 76),Z1236,Z1236⟩,⟨(R u104 Z2092 104),Z5572,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2849,(R Z6414 u94 94),Z2849,Z2849⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3882,Z7589,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1431,(R Z5198 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2297 45),(R Z5731 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3035 107),Z6698,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4404,Z7750,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5299,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z5809,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3205,Z6845,Z3205,Z3205⟩⟩,⟨⟨Z1148,Z4664,Z1148,Z1148⟩,⟨Z1837,(R Z5404 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z5994 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3433,(R Z7144 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3762,Z7485,(R (R Z191 u76 76) u84 84)⟩,⟨Z1306,(R Z5010 u76 76),Z1306,Z1306⟩,⟨Z2177,Z5658,Z2177,Z2177⟩,⟨(R u104 Z2876 104),(R Z6460 u94 94),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4088 u76 76),Z7625,(R u16 Z571 16)⟩,⟨Z1477,Z5231,Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z5754,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3078,Z6760,Z3078,Z3078⟩⟩,⟨⟨(R Z984 u84 84),(R Z4512 u127 127),(R Z7780 u94 94),(R Z984 u84 84)⟩,⟨(R u16 Z1633 16),(R Z5331 u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2549 113),Z5828,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3268,Z6867,Z3268,Z3268⟩⟩,⟨⟨Z1167,Z4712,Z1167,Z1167⟩,⟨(R u104 Z1881 104),Z5523,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u22 Z2744 22),(R Z6134 u94 94),(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3501,Z7223,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3609,Z7408,(R u65 Z32 65)⟩,⟨Z1190,(R (R Z4938 u76 76) u84 84),Z1190,Z1190⟩,⟨(R u104 Z1972 104),Z5543,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2787,(R Z6314 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z340,Z3825,Z7526,Z340⟩,⟨Z1371,(R Z5032 u76 76),Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z5694,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z6568,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4212,Z7663,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5267 u127 127),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2363 109),Z5774,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3115 45),Z6803,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1006,Z4574,Z7826,Z1006⟩,⟨Z1678,(R Z5368 u84 84),Z1678,Z1678⟩,⟨(R u113 Z2614 113),(R Z5856 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3304,Z7081,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z7430,(R u65 Z71 65)⟩,⟨(R u8 Z1207 8),(R Z4970 u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 Z2029 104),Z5560,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2832,(R Z6366 u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3864,(R Z7569 u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1409,(R Z5048 u76 76),Z1409,Z1409⟩,⟨(R u43 Z2248 43),Z5712,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2987 90),Z6612,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4278 u84 84),(R Z7704 u94 94),(R u16 Z787 16)⟩,⟨Z1588,Z5286,Z1588,Z1588⟩,⟨(R u49 Z2496 49),Z5791,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3177,Z6824,Z3177,Z3177⟩⟩,⟨⟨(R u22 Z1097 22),Z4624,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1781,(R Z5387 u84 84),Z1781,Z1781⟩,⟨Z2662,(R Z5872 u127 127),Z2662,Z2662⟩,⟨Z3335,(R Z7119 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7458 u94 94),Z139⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4998 u76 76),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 (R Z2100 u72 72) 104),(R Z5576 u127 127),(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,⟨Z2858,Z6422,Z2858,Z2858⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3886,Z7596,(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1435 u26 26),(R Z5202 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2309 45),(R Z5742 u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3057,Z6710,Z3057,Z3057⟩⟩,⟨⟨(R u90 Z929 90),Z4416,Z7764,(R u90 Z929 90)⟩,⟨Z1615,Z5304,Z1615,Z1615⟩,⟨(R u113 Z2520 113),(R Z5813 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3209 u94 94),(R Z6849 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1152,Z4680,Z1152,Z1152⟩,⟨Z1853,(R Z5408 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z6014,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3460,Z7167,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3767,Z7491,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1341 90),(R Z5014 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2202,Z5664,Z2202,Z2202⟩,⟨(R u104 Z2880 104),Z6480,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4100 u76 76),Z7629,(R u16 Z582 16)⟩,⟨Z1503,Z5247,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z5758,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3089,Z6783,Z3089,Z3089⟩⟩,⟨⟨Z990,Z4524,(R Z7789 u94 94),Z990⟩,⟨(R u16 Z1639 16),(R Z5337 u84 84),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2553 113),Z5832,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3272,Z6877,Z3272,Z3272⟩⟩,⟨⟨Z1173,(R Z4728 u127 127),Z1173,Z1173⟩,⟨Z1890,Z5527,Z1890,Z1890⟩,⟨(R u22 Z2750 22),Z6154,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3519,(R Z7248 u94 94),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39761 ok39761)
