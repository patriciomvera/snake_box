import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 17181409340) (lf 57349)) (node (lf 26940786647049) (lf 107214866874426) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728441) (lf 116559507521576) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810645) (lf 15839420524) (lf 1810645) (lf 1810645))) (node (node (lf 110511187370119) (lf 3490121) (lf 1153029267752779812) (lf 110511187370119)) (node (lf 59927477723149) (lf 819749699845537836) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595131529) (lf 900814491796176940) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 6789194527430081380360) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422724115) (lf 3219847) (lf 7674728336952530599984) (lf 3422724115)) (node (lf 102816619585683) (lf 774702706307989528) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 14228062292) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 936842186350477324) (lf 17114718443) (lf 17114718443))) (node (node (lf 14765211796) (lf 1144021518340046878) (lf 9003074061943710777406) (lf 14765211796)) (node (lf 7010609527555859234970) (lf 100066161770526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777863) (lf 918839885421969472) (lf 1777863) (lf 1777863)) (node (lf 13872496542763149099064) (lf 91270471270436) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3178789) (lf 134154378182736) (lf 1597579)) (node (lf 101716705222821) (lf 1144024269602144328) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412161093) (lf 7822284270745919422504) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 1004403883784994864) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7379454317793767399556) (lf 3539285) (lf 7674692302657953431590) (lf 7379454317793767399556)) (node (lf 1062952877965025444) (lf 1179768) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 8707908112678497615880) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080579607) (lf 89620802043934) (lf 1153055656837546032) (lf 2080579607)) (node (lf 101717107957911) (lf 7822239225953552613400) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573265) (lf 837769593765707830) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 855787287454646284) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140077751713934) (lf 107213927415852) (lf 9003074071839315427408) (lf 8191210140077751713934)) (node (lf 105565801365676) (lf 819742001116659742) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288969) (lf 109959485194312) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675216444) (lf 107763280150566) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 6494019616045590200356) (lf 11074084997)) (node (lf 1400875) (lf 1144037463741677664) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 954855487496159272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1062957271447396420) (lf 1892547) (lf 1892547))) (node (node (lf 1207006484530044932) (lf 3539297) (lf 8707709972986590625834) (lf 1207006484530044932)) (node (lf 16040419471) (lf 109960827437128) (lf 16040419471) (lf 16040419471)) (node (lf 100344237589254090412032012) (lf 109964048269376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 11811553292) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759285257) (lf 13087408240) (lf 8707908139066776682552) (lf 31337759285257)) (node (lf 31339772715033) (lf 918817895189413912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 100063880609846) (lf 1728659) (lf 1728659)) (node (lf 68727597867093) (lf 1099008059235991564) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774711505958748292) (lf 13691805772) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575607) (lf 900806794409476126) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 1008919574550937678) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 17181261866) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 8707655926492527198244) (lf 11208351879)) (node (lf 59926672416811) (lf 83572548403224) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 123156845821996) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 103363220307976) (lf 7315693605) (lf 7315693605))) (node (node (lf 13892706443) (lf 3457393) (lf 7231952435987167510576) (lf 13892706443)) (node (lf 11216124835161333661736) (lf 139647641436284) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1695823) (lf 139651399532616) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 846766893925957644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667656) (lf 107212585238552) (lf 8560226102284798001212) (lf 972878684850667656)) (node (lf 1531963) (lf 1143997876692549656) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 954865383100809274) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800691) (lf 6936723447322287325198) (lf 8523800691) (lf 8523800691))) (node (node (lf 15503646887) (lf 1015843) (lf 15503646887) (lf 15503646887)) (node (lf 1581121) (lf 1008893186271871006) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1004392885984198664) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 127555295051826) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 129755123646526) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 918841539252813888) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545776) (lf 11275305000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1040479) (lf 1004393987374891044) (lf 1040479) (lf 1040479))) (node (node (lf 110510650499205) (lf 3457357) (lf 9003056033251550101540) (lf 110510650499205)) (node (lf 130304007577771) (lf 94567664582700) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 927836089560449068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 9002803816279254106120) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3441021) (lf 8560226095687728234544) (lf 1220629)) (node (lf 1089971177395601554) (lf 105563317338136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412361) (lf 15033368672) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 140748897206284) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14765490324) (lf 900827139132686376) (lf 1153035866970128452) (lf 14765490324)) (node (lf 9224218816401005428890) (lf 112160789856286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023635) (lf 954868682172563520) (lf 2023635) (lf 2023635)) (node (lf 8389615723) (lf 103365099356196) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 3309861) (lf 134155988795496) (lf 1089541)) (node (lf 128105521160357) (lf 112163273179212) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 7822320299542938452008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909264) (lf 1044957720908464176) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2885804043) (lf 3490135) (lf 6567833617236861780010) (lf 2885804043)) (node (lf 16040468651) (lf 900819990696493110) (lf 16040468651) (lf 16040468651)) (node (lf 15772246155) (lf 12214829110) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 8781713103371979554824) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893331) (lf 107213659177000) (lf 8707908135768241799218) (lf 10268893331)) (node (lf 101717107859607) (lf 7600896311467144855576) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 900819989085880374) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852679219) (lf 1062952873400696844) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 12214362166) (lf 8781713156148537688168) (lf 417827)) (node (lf 69823350956091) (lf 8264979101420431556638) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973286937) (lf 927853681478058060) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 130853024677926) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3195187) (lf 7010528450110397169700) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 139651063988336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302181895) (lf 92367030714408) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 1099005860212703315) (lf 1925283) (lf 1925283))) (node (node (lf 9961593097067773902854) (lf 3309923) (lf 1153025969620500522) (lf 9961593097067773902854)) (node (lf 16040583311) (lf 1008918476381487180) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323595) (lf 123158187999296) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 13153894412) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252196339615170568) (lf 13087408252) (lf 9003074058645175894072) (lf 84628054252196339615170568)) (node (lf 66524816023593) (lf 8265096191712208519192) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327135043605) (lf 7822284280641524072506) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 140753863868428) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1026915284114751620) (lf 14228414548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 7600977379558972555294) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 1144027563506466894) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 104465416306736) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 8560118002699601379364) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 837756401773658142) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 139649520484396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892837519) (lf 3195253) (lf 9002839867066505691184) (lf 13892837519)) (node (lf 11879686289) (lf 711652311524687896) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 13691125836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233612) (lf 1044925280483049484) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080595979) (lf 878296495940796446) (lf 8707908141265799938108) (lf 2080595979)) (node (lf 33539064487979) (lf 7822176178857304195102) (lf 33539064487979) (lf 33539064487979)) (node (lf 974937) (lf 1008908579166224442) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 1153029266276384782) (lf 16577880247) (lf 16577880247))) (node (node (lf 1384489) (lf 17046986878) (lf 1384489) (lf 1384489)) (node (lf 35738222010417) (lf 1144001175227334686) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224371956932425629850) (lf 122606955347980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 104465953177656) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 114362363281476) (lf 1335429)) (node (lf 57728185999369) (lf 107215269625920) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620096901296) (lf 7600878305864728363048) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2089183) (lf 1044951123033391140) (lf 2089183) (lf 2089183))) (node (node (lf 110511187435657) (lf 3440975) (lf 1153055656032239652) (lf 110511187435657)) (node (lf 130304007577765) (lf 12483428410) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 94566053969964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1153022668803866632) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 3383707) (lf 8707908134668730171440) (lf 10268876947)) (node (lf 34638441930803) (lf 116558433779736) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843418185) (lf 1015920) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 855780690384781324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777399822) (lf 107213659013160) (lf 9003074065242245660740) (lf 10551960982613777399822)) (node (lf 68723839311931) (lf 10604118046) (lf 68723839311931) (lf 68723839311931)) (node (lf 1630359) (lf 927851482454802504) (lf 1630359) (lf 1630359)) (node (lf 17114816747) (lf 129753378816036) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 17181802604) (lf 4630585349)) (node (lf 128104984289417) (lf 116561319690324) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377215173) (lf 7822338313941447966760) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 855785089840693304) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3490139) (lf 8707655929791062081578) (lf 13624270987)) (node (lf 12819243151) (lf 900822189719748666) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162635) (lf 112162668904506) (lf 59928820162635) (lf 59928820162635)) (node (lf 1049465172316979368) (lf 1153055654153191432) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546515) (lf 107214598701110) (lf 9002866893062316474424) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 837753101628162072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229322158224) (lf 8265096208204882935862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880243) (lf 140750239547404) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 12886237248) (lf 1153052362060709992) (lf 1466531)) (node (lf 34638576148511) (lf 7527136360068471586846) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368537) (lf 112158240014412) (lf 14564368537) (lf 14564368537)) (node (lf 14093884494345342271550) (lf 101166478721066) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 8781415881189735350308) (lf 4764803079)) (node (lf 15772000427) (lf 139651063988348) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 1144006672785539112) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 846751500762972168) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 3342697) (lf 1153049059365027882) (lf 87420906365063)) (node (lf 1071961176731369614) (lf 116557897138260) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306960662733) (lf 139650862661696) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 15972810764) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715094462613) (lf 10939990040) (lf 8707718990081450033212) (lf 101715094462613)) (node (lf 106115288719513) (lf 9371900836136794882072) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307415701) (lf 900822187572265018) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615636) (lf 114358739402766) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144904496058220550) (lf 15033720928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200551866551) (lf 9371864810638310735902) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 1144030862041284692) (lf 1810643) (lf 1810643)) (node (lf 141304291655872) (lf 129754184122416) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9740205152082650513412) (lf 3293509) (lf 7674692301558441803812) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 86871083286558) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 819749698234925100) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559503) (lf 3375481) (lf 8560136023695180660784) (lf 114910844559503)) (node (lf 106114751766697) (lf 7379454317788934766616) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858267791) (lf 116562057658446) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 846767993437601804) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269899) (lf 918841536971112478) (lf 8781713131959281877052) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 9371702681051725103134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 679959) (lf 1144016568390123578) (lf 679959) (lf 679959)) (node (lf 1144050111280365750) (lf 96766955749396) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57727112241189) (lf 1008913531129298998) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669808) (lf 94569274638376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 122608163454988) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 129754720993336) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 17181474884) (lf 1335431)) (node (lf 128104447402149) (lf 1008916280780783688) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 8264979106917989695528) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1044957720237375526) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 1153018272770555942) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 13825605710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 105565330604086) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 1153024867827154952) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108257235077) (lf 3506559) (lf 8781713125362212110384) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 10201563160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 17046683772) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695729) (lf 846777889042399244) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999886538786652302) (lf 837764099630121004) (lf 8707908152260916215888) (lf 999886538786652302)) (node (lf 106115557187757) (lf 7379517371482252951582) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288981) (lf 954873080219074632) (lf 6510288981) (lf 6510288981)) (node (lf 1144052310303654074) (lf 93469628776486) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 123158389456992) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907840311429) (lf 9371864816135868874792) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1062965523153518652) (lf 1876163) (lf 1876163))) (node (node (lf 1206988890263601156) (lf 3440993) (lf 8707691958588081111082) (lf 1206988890263601156)) (node (lf 11476983951) (lf 918844284810657864) (lf 11476983951) (lf 11476983951)) (node (lf 44535388872717) (lf 12483166266) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 9932275724) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 109964250185800) (lf 9002893914660080746552) (lf 12282159239)) (node (lf 1515577) (lf 7822320290746845429784) (lf 1515577) (lf 1515577)) (node (lf 679955) (lf 9371954895824997842998) (lf 679955) (lf 679955)) (node (lf 68727597867123) (lf 1062977062656868364) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274378863047984037892) (lf 13422362691) (lf 1153055660998295662) (lf 88255274378863047984037892)) (node (lf 106115691405495) (lf 864777998195752990) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008925627771322520) (lf 1144026463994871884) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304358985919) (lf 114360618450986) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 1417261) (lf 918817896531591192) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 3285391) (lf 1153055656434892842) (lf 113810124972175)) (node (lf 62125695672361) (lf 123154967003232) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062963875027697860) (lf 123158724870216) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792478797) (lf 765702099425329164) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 119309428007049) (lf 918841536568459288) (lf 8560172059089269456956) (lf 119309428007049)) (node (lf 105565532897448) (lf 83571206127640) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704470204565) (lf 918836586081779770) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 17181032462) (lf 8121147507) (lf 8121147507))) (node (node (lf 15503532199) (lf 983075) (lf 15503532199) (lf 15503532199)) (node (lf 12819292319) (lf 954849989938020382) (lf 12819292319) (lf 12819292319)) (node (lf 1827019) (lf 123153624793184) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 101167015591986) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432583) (lf 3375433) (lf 1153024869706203172) (lf 84122371432583)) (node (lf 59926672416781) (lf 864783497096069160) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 837764097012875308) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 6494001586253917896712) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248256136) (lf 3473785) (lf 8560145030894435418160) (lf 936845489248256136)) (node (lf 864788446778294416) (lf 94568200896536) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8191291231262545068174) (lf 13825441870) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856929871) (lf 801734195516096524) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12550660251) (lf 107212987826206) (lf 8707746012778725933118) (lf 12550660251)) (node (lf 103916399583387) (lf 7527046288075924013086) (lf 103916399583387) (lf 103916399583387)) (node (lf 974871) (lf 7822320312737077985344) (lf 974871) (lf 974871)) (node (lf 13872496543863466164312) (lf 1153018271562596372) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 31338833174537) (lf 900822190994817082) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744829) (lf 105564391079976) (lf 141300197744829) (lf 141300197744829)) (node (lf 15101305045) (lf 11811840048) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 107764756545596) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 107764890763326) (lf 90117)) (node (lf 57727649128485) (lf 107214866939962) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 123156577386536) (lf 141300197728433) (lf 141300197728433)) (node (lf 1810637) (lf 16375513171) (lf 1810637) (lf 1810637))) (node (node (lf 110512261111943) (lf 3375437) (lf 8707800041680603316260) (lf 110512261111943)) (node (lf 90673421238059478307602444) (lf 837764098355052588) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668971721) (lf 918828889500385324) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 7231916385199915925512) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3375485) (lf 8560172052492199690288) (lf 10134659219)) (node (lf 133603213631667) (lf 774702706844860440) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 14228095060) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 1044928579017981964) (lf 16040943823) (lf 16040943823))) (node (node (lf 120958896783508) (lf 11275624488) (lf 1153051259730493502) (lf 120958896783508)) (node (lf 9224227824150620029098) (lf 102265185058846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023641) (lf 927847083871420480) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 93469494558756) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3195173) (lf 17181573200) (lf 1335443)) (node (lf 97318121808009) (lf 927853686511222860) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412128261) (lf 864783495485456424) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 950362887279837232) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3359063) (lf 8707908129171172032550) (lf 1138699)) (node (lf 11879669927) (lf 1179772) (lf 11879669927) (lf 11879669927)) (node (lf 13758980235) (lf 123157516910646) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 8781695088973470040072) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691192343) (lf 107212988088350) (lf 8707709977384637136946) (lf 3691192343)) (node (lf 135802102669491) (lf 8264961083723387158552) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 9371783759039157452854) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 882808885621522444) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 303139) (lf 107213927448620) (lf 1153051260938453072) (lf 303139)) (node (lf 1564735) (lf 819742001653530654) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 1144024264971518024) (lf 8120967257) (lf 8120967257)) (node (lf 14020088513050138345532) (lf 114360350015526) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 6567806592340562624548) (lf 13221568645)) (node (lf 10994520700901422022666) (lf 10939727984) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412670172895966150788) (lf 954855488033030184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 140750642372676) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3162467) (lf 8781496949281563050026) (lf 1171471)) (node (lf 12819161231) (lf 109960827469896) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114947084) (lf 112163071557696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 12348489740) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428896601853558792) (lf 10939924600) (lf 8781695115361749106744) (lf 10330428896601853558792)) (node (lf 66524279136297) (lf 9371864807339775852568) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 1144014369366933558) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 140753326931980) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1026915284316102818) (lf 13825761358) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691372703) (lf 900806794946347038) (lf 106115691372703) (lf 106115691372703)) (node (lf 680011) (lf 113257751642190) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 97868346441776) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 9002803831672416895012) (lf 13355835527)) (node (lf 33538124898341) (lf 774706006990356510) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 11543642156) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 114358336749576) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 3482023) (lf 7674674293757002055728) (lf 10671480967)) (node (lf 1369155862660481064) (lf 86871619387416) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 44535523106831) (lf 113263388508236) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 855774093314916364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850651272) (lf 89620399226904) (lf 8707800054874742849596) (lf 972878684850651272)) (node (lf 34638710399027) (lf 92369580261406) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002017000365523092) (lf 954865383637680186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 7674638246268285353998) (lf 8523800679) (lf 8523800679))) (node (node (lf 15503515783) (lf 1335420) (lf 15503515783) (lf 15503515783)) (node (lf 35738356260921) (lf 9371954882630858309662) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056395) (lf 1004393985495842824) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 129754318340146) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 130854635290686) (lf 1106053)) (node (lf 31339370061833) (lf 954870336271843392) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620231151800) (lf 139649252048936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778271) (lf 1004399484933111844) (lf 778271) (lf 778271))) (node (node (lf 92919001325701) (lf 3490125) (lf 8781713118765142343716) (lf 92919001325701)) (node (lf 130303739125925) (lf 94567664648236) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 954857686519414828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1153018270757289992) (lf 15638257863) (lf 15638257863))) (node (node (lf 46730922074131) (lf 3473789) (lf 8707800048277673082928) (lf 46730922074131)) (node (lf 1089973376418857106) (lf 109961363914776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434569) (lf 15033401440) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 801737494051029004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 8707908145663846449220) (lf 1302559)) (node (lf 9224227823600260169882) (lf 113260301500446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 105561170247744) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 107763145932836) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3326245) (lf 17181769832) (lf 872488965)) (node (lf 128104447385737) (lf 112163273244748) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 8265042157312772997160) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1062965522348212272) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3359067) (lf 6789194546121779052586) (lf 5033517067)) (node (lf 12819243175) (lf 927841588460765238) (lf 12819243175) (lf 12819243175)) (node (lf 8634004080183119200394) (lf 139650191573046) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 9003074032256896827400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671562903) (lf 94568939913260) (lf 1153055656971763762) (lf 10671562903)) (node (lf 135802102669479) (lf 7822257240352062128152) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322191048) (lf 9371864823832450269238) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577896691) (lf 1071960072789655564) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 13087719478) (lf 9003074085033454960744) (lf 1351843)) (node (lf 35738356211743) (lf 837756399626174494) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120901657) (lf 9371873843126332932172) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902529118) (lf 17181229094) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 882795696851320965) (lf 3227955) (lf 7674611236765148987428) (lf 882795696851320965)) (node (lf 10994736881380117200906) (lf 10939760760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 98531217785703672605851654) (lf 92367299149864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 1099008065611399276) (lf 1990851) (lf 1990851))) (node (node (lf 1216014781350232070) (lf 3178857) (lf 1153029268155433002) (lf 1216014781350232070)) (node (lf 855780697633505422) (lf 112159850627148) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130305886871749) (lf 12885819456) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 13959299084) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573028832560988168) (lf 139651064135806) (lf 1153051259327840312) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 954846691403137048) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632900) (lf 864793390553235514) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 90169483231246) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 7822338308443889827870) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 1008922872817385556) (lf 614427) (lf 614427)) (node (lf 141304358772929) (lf 107763951239216) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8707691955289546227748) (lf 1122313)) (node (lf 59927477723179) (lf 900806796556959774) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 6863008545114027376684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 1153022671488221232) (lf 7600770206283894702214)) (node (lf 12953460905) (lf 711652312061558808) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929465358) (lf 13691191372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233580) (lf 1062939679260966924) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959676955) (lf 10940039198) (lf 8781695117560772362300) (lf 3959676955)) (node (lf 33539064487963) (lf 756691606333358110) (lf 33539064487963) (lf 33539064487963)) (node (lf 729111) (lf 1008908579434659898) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 8781713106670514438158) (lf 17114783975) (lf 17114783975))) (node (node (lf 26940786663461) (lf 17047249022) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 86869741076510) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 116010288283660) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 107764488110136) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 127556503011396) (lf 1597573)) (node (lf 97318121824421) (lf 918844288233209928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1597507) (lf 7822239234749645635624) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975))) (node (node (lf 110512261177481) (lf 3457359) (lf 6789194543922755797030) (lf 110512261177481)) (node (lf 130304812916909) (lf 12886081600) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 1144008871808729132) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7231970428395444469768) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 3408255) (lf 8781695110963702595632) (lf 14295408787)) (node (lf 31339772796967) (lf 123155503644696) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192781) (lf 17046683760) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1062946276330831884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960982613777367054) (lf 11544059948) (lf 1153051260133146692) (lf 10551960982613777367054)) (node (lf 68723570860077) (lf 10604183582) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023575) (lf 927851482723237960) (lf 2023575) (lf 2023575)) (node (lf 17114816699) (lf 130852890460196) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 134156391448686) (lf 1409392645)) (node (lf 128105521160329) (lf 116561319755860) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111478853765) (lf 918826690477129768) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1044951124375568440) (lf 1892581) (lf 1892581))) (node (node (lf 11476885643) (lf 3318163) (lf 9002803834970951778346) (lf 11476885643)) (node (lf 16040583345) (lf 102264245977146) (lf 16040583345) (lf 16040583345)) (node (lf 59928551710789) (lf 113262180548666) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 9529573388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159251) (lf 102265521307706) (lf 1153025970560024632) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9371783742546483036184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229187940496) (lf 954863184077553718) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16846315699) (lf 140750642249740) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 13087801408) (lf 1153055660595642472) (lf 1351717)) (node (lf 69823216705591) (lf 7822284265248361283614) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 1144026463994773580) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 103365502009386) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 9002776810074652622884) (lf 2617368583)) (node (lf 12550758539) (lf 774702708455473176) (lf 12550758539) (lf 12550758539)) (node (lf 13893165191) (lf 100067101294636) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 882780298318807048) (lf 1876069) (lf 1876069))) (node (node (lf 9731956871) (lf 3309933) (lf 9003074050948594499626) (lf 9731956871)) (node (lf 1071961176731336846) (lf 116557897236564) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306960629957) (lf 112163608428616) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 16375513100) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462601) (lf 13087473688) (lf 9002866895261339729980) (lf 101715094462601)) (node (lf 101717107875993) (lf 1008889887468552216) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704738771093) (lf 900822188109135930) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615636) (lf 129751902421006) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325087) (lf 7822347315643144585246) (lf 12819325087) (lf 12819325087)) (node (lf 1810635) (lf 116556555026516) (lf 1810635) (lf 1810635)) (node (lf 141304291655872) (lf 130853695766576) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 8560136017098110894116) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 1144001176435408926) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 819749698503360556) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3408249) (lf 8707709976285125509168) (lf 114910844559497)) (node (lf 97318390276241) (lf 7527028270378879615000) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967695) (lf 123159127523406) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307430383788) (lf 855775192826560524) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1532059) (lf 954870333990141982) (lf 9003074060844199149628) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 94568603549726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778263) (lf 102262903865402) (lf 778263) (lf 778263)) (node (lf 66528440393785) (lf 114359142055956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31339370061863) (lf 100066497790006) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187618913452080) (lf 774711502937882664) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820749) (lf 129756532932620) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 134152767569976) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 127557308317776) (lf 1597575)) (node (lf 97318121824393) (lf 109964249923656) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 837761897184313384) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1004399485335765034) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454313395251101828) (lf 3424597) (lf 8560118003799113007142) (lf 7379454313395251101828)) (node (lf 1062946280693907620) (lf 14228258900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214667) (lf 109963377180726) (lf 5302214667) (lf 5302214667)) (node (lf 66527500738633) (lf 1153025967338799112) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408773) (lf 3539327) (lf 9003074054247129382960) (lf 14295408773)) (node (lf 93696104703966975552176150) (lf 139648178307096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912858316945) (lf 7527109351664846848054) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722499121) (lf 1044936275599491084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 999903581552459926) (lf 918841537910636588) (lf 8781695128555888640080) (lf 999903581552459926)) (node (lf 12953559227) (lf 7527091324072197799966) (lf 12953559227) (lf 12953559227)) (node (lf 5973385289) (lf 954873080487510088) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366077) (lf 96768163708966) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 123158389522528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172896167502018) (lf 927833889731887144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 1098994320172548156) (lf 1876131) (lf 1876131))) (node (node (lf 1207006482449645572) (lf 3473761) (lf 1153022671085568042) (lf 1207006482449645572)) (node (lf 16040419495) (lf 927851484065415240) (lf 16040419495) (lf 16040419495)) (node (lf 59928820162573) (lf 12483231802) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 11006148620) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 112163273441356) (lf 8560226100085774745656) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 900803496411463704) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745107) (lf 100063612108854) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 1099005860212703244) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10773348921001831055364) (lf 13423370312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575611) (lf 7527172388865490616350) (lf 12953575611) (lf 12953575611)) (node (lf 761939) (lf 954876378217087054) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 127554758180906) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 6936768495413189017636) (lf 11208302727)) (node (lf 26941055131685) (lf 954846693550620696) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 112161729380396) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892722831) (lf 3375473) (lf 8560090987698906873904) (lf 13892722831)) (node (lf 62126769446957) (lf 9664659568) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472298815690) (lf 13422690376) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930637) (lf 792723697592205324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 828746454143238280) (lf 954870333587488792) (lf 8707746011679214305340) (lf 828746454143238280)) (node (lf 105565532897432) (lf 1143997876692451352) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406084) (lf 927843785873408058) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 6125057700878335901710) (lf 8523817079) (lf 8523817079))) (node (node (lf 100616656707719) (lf 1335416) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325175) (lf 954849990474891294) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 8322482288) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 103366038880306) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454791) (lf 3408201) (lf 8707718976887310499876) (lf 92918464454791)) (node (lf 33538124849165) (lf 927833891879370792) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 9371783753541599313964) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 6789149491433807593480) (lf 15369543845) (lf 15369543845))) (node (node (lf 114361021636750) (lf 3506553) (lf 8707718983484380266544) (lf 114361021636750)) (node (lf 1466419) (lf 6715389545532692463640) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 139651802185806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856897103) (lf 828755793682972684) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12684845205) (lf 107212987891742) (lf 8560226103384309628990) (lf 12684845205)) (node (lf 138001394393259) (lf 7600833264370896437278) (lf 138001394393259) (lf 138001394393259)) (node (lf 103367511432038938879508502) (lf 900825486644019264) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164280) (lf 8707908119275567382548) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57728185999399) (lf 900827140340645946) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744825) (lf 109962437656616) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305037) (lf 14161412144) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 114361826410556) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 114361960628286) (lf 90119)) (node (lf 31338833158153) (lf 107214866972730) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 11275206696) (lf 141300197695665) (lf 141300197695665)) (node (lf 794719) (lf 2097235) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3391821) (lf 8781587017975575740452) (lf 84122371432581)) (node (lf 97318390292645) (lf 918828891647868972) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 918828890037256236) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 7674638242969750470664) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403094675) (lf 3391869) (lf 8707746005082144538672) (lf 10403094675)) (node (lf 133602945163411) (lf 100065759117336) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 139652204838996) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1062942977795899404) (lf 17114718439) (lf 17114718439))) (node (node (lf 14765490330) (lf 13087604776) (lf 1153055657777070142) (lf 14765490330)) (node (lf 9224227824150620029082) (lf 105563719991326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777815) (lf 927847084408291392) (lf 1777815) (lf 1777815)) (node (lf 8523849851) (lf 96768029491236) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597587) (lf 3227941) (lf 129757942218856) (lf 1597587)) (node (lf 128104984289445) (lf 954875284275494988) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 7527172394363048755240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 1004406082808283184) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3424599) (lf 1153051258119880742) (lf 1006739467)) (node (lf 12819243179) (lf 17046831230) (lf 12819243179) (lf 12819243179)) (node (lf 15772278987) (lf 12214730806) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 9003056017858387312648) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080563219) (lf 92368640737315) (lf 8707718984583891894322) (lf 2080563219)) (node (lf 105015777091751) (lf 819738703387082776) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 7822284278442500816950) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312604388730732592) (lf 936852081955274764) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 319523) (lf 12214255651) (lf 1153052360450097232) (lf 319523)) (node (lf 35738356244535) (lf 819742001921966110) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288921) (lf 109959485259848) (lf 6510288921) (lf 6510288921)) (node (lf 114852565098911132447113276) (lf 127554489745446) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 6789167521225479897124) (lf 11074183301)) (node (lf 10994736881380184383522) (lf 13087211632) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1630279) (lf 954855488301465640) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1062977062656868435) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794827) (lf 3195235) (lf 1153024870108856362) (lf 43432789794827)) (node (lf 16040583335) (lf 1144024266179592264) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114897932) (lf 113262583201856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 12616957964) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573011789929414664) (lf 13087408248) (lf 9003056044246666379320) (lf 10330573011789929414664)) (node (lf 66524279136281) (lf 7822347312344609701912) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327403610133) (lf 1144014369366966326) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316500) (lf 1099009158747635724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8412490009117514285188) (lf 13826023502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 900806795214782494) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007699) (lf 113258020077646) (lf 1007699) (lf 1007699)) (node (lf 9445881521099197104318) (lf 101166881374256) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 1153018272636338212) (lf 11208417415)) (node (lf 24741897609229) (lf 10604380190) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 11543707692) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955783) (lf 3506545) (lf 8560118009296671146032) (lf 113810124955783)) (node (lf 11879686313) (lf 7379409281792660979736) (lf 11879686313) (lf 11879686313)) (node (lf 61028331806735) (lf 116561923440716) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824868412175078228012) (lf 882795691481792524) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269787) (lf 107212585271320) (lf 8781587031169715273788) (lf 1269787)) (node (lf 34638710399019) (lf 7084306415907579953182) (lf 34638710399019) (lf 34638710399019)) (node (lf 729171) (lf 954865383906115642) (lf 729171) (lf 729171)) (node (lf 8523800631) (lf 8707655914397899292686) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875298439) (lf 1015875) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260913) (lf 86869472575518) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 1004399483054063624) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 17181327410) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 134153170223166) (lf 1138821)) (node (lf 57728186064937) (lf 107215269527616) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231151792) (lf 7379517376979811090472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843423) (lf 1004403882979688484) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3359055) (lf 9003074047650059616292) (lf 110511187370117)) (node (lf 130304812884139) (lf 94567664681004) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 954857687324721196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8560117987306438590472) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074117) (lf 3506557) (lf 8781587024572645507120) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 112160387203096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192783) (lf 139653010145376) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 828759092217905164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960965571011592206) (lf 107213658914856) (lf 1153049061109858372) (lf 10551960965571011592206)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 1826967) (lf 105561438748736) (lf 1826967) (lf 1826967)) (node (lf 8523833403) (lf 114360215797796) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 130857722298476) (lf 1409359877)) (node (lf 101716705222793) (lf 112163273277516) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907840344261) (lf 900812292772921384) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1098994319367241776) (lf 876645) (lf 876645))) (node (node (lf 10403045515) (lf 3391835) (lf 6936768498711723900970) (lf 10403045515)) (node (lf 11879637135) (lf 100065222721590) (lf 11879637135) (lf 11879637135)) (node (lf 1679437) (lf 105565599039546) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1153051256106614792) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268893319) (lf 1335440) (lf 7010609525898806263864) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 8264979098121896673304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 941365585509941392) (lf 927841586313281590) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16846332147) (lf 140750105313292) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 12483584058) (lf 1153051262549065832) (lf 1368227)) (node (lf 69823350956087) (lf 837756400163045406) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 954875279242330188) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902398014) (lf 96768432144426) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 8560054952304818077732) (lf 1006706695)) (node (lf 12550774955) (lf 13087244408) (lf 12550774955) (lf 12550774955)) (node (lf 13893181639) (lf 1144006672785473576) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 9126903816) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 3211625) (lf 8707908131370195288106) (lf 87420906365067)) (node (lf 1071961176731369638) (lf 112159850725452) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 121510062301381) (lf 12885884992) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 15570108428) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560971784) (lf 878288798956634136) (lf 9003083065844430651448) (lf 10330573028832560971784)) (node (lf 66524279021593) (lf 954846691940007960) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762089264516544363790356) (lf 864793391090106426) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443654372) (lf 96766553096206) (lf 16443654372) (lf 16443654372))) (node (node (lf 10846928731713944436742) (lf 14228676692) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819325111) (lf 918821192918990878) (lf 12819325111) (lf 12819325111)) (node (lf 1007643) (lf 116556286525524) (lf 1007643) (lf 1007643)) (node (lf 17249059040) (lf 114361021104176) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 1153022670682914852) (lf 40134926082057)) (node (lf 59926403964941) (lf 86871083188254) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 7379517379178834346028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 6789140484234552836104) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015049) (lf 3309941) (lf 7010609521500759752752) (lf 97316511015049)) (node (lf 11879653521) (lf 711652312329994264) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644900102929432590) (lf 13691224140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 1071946878649925644) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302683) (lf 13087522846) (lf 9003056046445689634876) (lf 1302683)) (node (lf 67624059232307) (lf 756691606870229022) (lf 67624059232307) (lf 67624059232307)) (node (lf 680007) (lf 9371954898024021098554) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 91269397528596) (lf 17114783927) (lf 17114783927))) (node (node (lf 31338833174565) (lf 918841538581725238) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 1144001175227400222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 122607358050316) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 114361557975096) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 129755526299716) (lf 1138823)) (node (lf 101716168335525) (lf 927851487487967304) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 9371765736944066543656) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 140752454975524) (lf 1843297) (lf 1843297))) (node (node (lf 110512261243017) (lf 3490127) (lf 7674638259462424887334) (lf 110512261243017)) (node (lf 130304812884133) (lf 13422952520) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1144008871808827436) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 7674692286165279014920) (lf 1908841) (lf 1908841))) (node (node (lf 10268876933) (lf 3441023) (lf 9003056039848619868208) (lf 10268876933)) (node (lf 34638441930791) (lf 10201464856) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 1015928) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1098975073886666764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86441664369572064459407374) (lf 13087637548) (lf 1153052359644790852) (lf 86441664369572064459407374)) (node (lf 68723839311917) (lf 10604216350) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076798002143725928598) (lf 8265096218100487585864) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315707) (lf 134151425392676) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 17181818990) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 116561319788628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377247941) (lf 918826691014000680) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1044957721445335096) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3375457) (lf 1153018273038991402) (lf 13624500363)) (node (lf 16040468623) (lf 102264246042682) (lf 16040468623) (lf 16040468623)) (node (lf 42336231399437) (lf 116560715481146) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541313192) (lf 738668406630367244) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671546503) (lf 107214867136570) (lf 8560172056890246201400) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 7527172385566955733016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 954863184614424630) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 1062963868517138444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773096719422698307588) (lf 13422362659) (lf 1153052362329145452) (lf 10773096719422698307588)) (node (lf 69823216705567) (lf 864777997390446622) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272217) (lf 112158508515404) (lf 15101272217) (lf 15101272217)) (node (lf 141304358985975) (lf 104465013653546) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 1153014974101405732) (lf 4764852231)) (node (lf 15772115115) (lf 10201727000) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 102266124582956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1062924286097981448) (lf 7315726437) (lf 7315726437))) (node (node (lf 113809185431687) (lf 3342701) (lf 1153051258388316202) (lf 113809185431687)) (node (lf 1450033) (lf 1144030863249358932) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 113263120072776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 2097164) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 878301993096364056) (lf 1153025970828460092) (lf 101715094446217)) (node (lf 106115288604825) (lf 1008889887736987672) (lf 106115288604825) (lf 106115288604825)) (node (lf 121510330671253) (lf 900822188377571386) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443539668) (lf 130851414065166) (lf 16443539668) (lf 16443539668))) (node (node (lf 12282306727) (lf 1335408) (lf 12282306727) (lf 12282306727)) (node (lf 17114325179) (lf 927828392710619166) (lf 17114325179) (lf 17114325179)) (node (lf 2056413) (lf 1144030862041350228) (lf 2056413) (lf 2056413)) (node (lf 141304291655872) (lf 134152230699056) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9740205152083657170950) (lf 3162439) (lf 8707709969688055742500) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 11275468840) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614601) (lf 837764096207568940) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901))) (node (node (lf 96766755192968) (lf 3424633) (lf 8781496952580097933360) (lf 96766755192968)) (node (lf 106114751766673) (lf 7600815246673852039192) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717199) (lf 13825343566) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 140748628738060) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 1153051259596275772) (lf 10671579283)) (node (lf 103916399648939) (lf 6715389548831227346974) (lf 103916399648939) (lf 103916399648939)) (node (lf 974919) (lf 1144016568390189114) (lf 974919) (lf 974919)) (node (lf 66528306077785) (lf 129752305074196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 26940786663433) (lf 107214598438966) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421881) (lf 100066832859176) (lf 106115691421881) (lf 106115691421881)) (node (lf 8389369941) (lf 17181696012) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 17181376568) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 129756331606096) (lf 1204363)) (node (lf 128104984289447) (lf 109964249989192) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 837761897721184296) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 1004406082405629994) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454317793297612932) (lf 3473749) (lf 8707691956389057855526) (lf 7379454317793297612932)) (node (lf 1062952877965025450) (lf 15033565280) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 7181262859) (lf 112162400469046) (lf 7181262859) (lf 7181262859)) (node (lf 66528037642313) (lf 1153029265873731592) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954846693886673028) (lf 107214597963811) (lf 1153051258790969392) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 7379517368183718068248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573321) (lf 7822257256844736544822) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 1062950674377408524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999903581552459918) (lf 107213927350316) (lf 1153049061915164752) (lf 999903581552459918)) (node (lf 12685107373) (lf 7822239229252087496734) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 9371900862525073948744) (lf 8120901717) (lf 8120901717)) (node (lf 14020088513050675347548) (lf 101166210285606) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 123156242071648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7822338331541218279556) (lf 9371873823335123632168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1062953972912513086) (lf 1925351) (lf 1925351))) (node (node (lf 1207006484530044938) (lf 3490145) (lf 7674692304856976687146) (lf 1207006484530044938)) (node (lf 12819193999) (lf 1008916277358231624) (lf 12819193999) (lf 12819193999)) (node (lf 59928551661581) (lf 12483264570) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 11140382732) (lf 7315742795) (lf 7315742795))) (node (node (lf 1253401) (lf 123158389719136) (lf 8707800052675719594040) (lf 1253401)) (node (lf 35737953558553) (lf 900803496679899160) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728707) (lf 100063880544310) (lf 1728707) (lf 1728707)) (node (lf 68727329415253) (lf 140753058463756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10773348923200854310916) (lf 13690830883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691405471) (lf 7600959365160463040542) (lf 106115691405471) (lf 106115691405471)) (node (lf 761931) (lf 954876378753957966) (lf 761931) (lf 761931)) (node (lf 141304358953151) (lf 129753781469226) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 7010555471708161441828) (lf 13355786375)) (node (lf 33538393350187) (lf 1008889889079164952) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120453641) (lf 113261241024556) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 93467615510536) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480971) (lf 3408241) (lf 8707664940288851722288) (lf 10671480971)) (node (lf 62126769446953) (lf 9664692336) (lf 62126769446953) (lf 62126769446953)) (node (lf 1062970472097464516) (lf 13422755912) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930605) (lf 801730896981164044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 972861642219094152) (lf 1008913529116033048) (lf 9002893916859104002108) (lf 972861642219094152)) (node (lf 101717040758936) (lf 83571206193176) (lf 101717040758936) (lf 101717040758936)) (node (lf 8117540287063797563540) (lf 927843786141843514) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 7231862345302922264590) (lf 8121147495) (lf 8121147495))) (node (node (lf 127005875314855) (lf 983107) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833759) (lf 954849990743326750) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 139646433427568) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 104465550524466) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499207) (lf 3424585) (lf 8560172045895129923620) (lf 110510650499207)) (node (lf 59927477723173) (lf 92368641327144) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 900814490990870572) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 8560036922513145774088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114361021636744) (lf 3539321) (lf 9002866888664269963312) (lf 114361021636744)) (node (lf 11289920813158002606098) (lf 6862963498122637312024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125265038) (lf 123159530176596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 846770192460890124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14832607381) (lf 89620801880094) (lf 8707800055974254477374) (lf 14832607381)) (node (lf 105015911211163) (lf 774706004842872862) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 918839884616663104) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466033208) (lf 1153051256911921172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57727112241161) (lf 918841538850160698) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744817) (lf 112161460944936) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843421) (lf 14161526846) (lf 1843421) (lf 1843421)) (node (lf 3293453) (lf 127555966140476) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286727) (lf 3293461) (lf 127556100358206) (lf 286727)) (node (lf 57728185999397) (lf 900827140743299136) (lf 57728185999397) (lf 57728185999397)) (node (lf 869299194305118384) (lf 11275272232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778319) (lf 2097375) (lf 778319) (lf 778319))) (node (node (lf 92918464454789) (lf 3440973) (lf 8707908128071660404772) (lf 92918464454789)) (node (lf 103915728511147) (lf 954857688666898476) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443769540) (lf 927836089292013612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3416479) (lf 1153029268558086192) (lf 12013707411)) (node (lf 837769598262853778) (lf 102264782405656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434573) (lf 15033303136) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 1071950177184858124) (lf 17114718415) (lf 17114718415))) (node (node (lf 120958896783508) (lf 878301994170105896) (lf 8707800059272789360708) (lf 120958896783508)) (node (lf 9224227824150619963546) (lf 109961766567966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728711) (lf 954868681635692608) (lf 1728711) (lf 1728711)) (node (lf 8389615731) (lf 101166076067876) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 1008918479804039244) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 7600959370658021179432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1044951123838697520) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885787659) (lf 3473751) (lf 1153055656166457382) (lf 2885787659)) (node (lf 11879669903) (lf 837769595913191478) (lf 11879669903) (lf 11879669903)) (node (lf 13893197963) (lf 12214796342) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1153049057083326472) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3691241495) (lf 92368640958504) (lf 8560226096787239862322) (lf 3691241495)) (node (lf 135802505339063) (lf 7527109335172172431384) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556881) (lf 900819988549009462) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986913395) (lf 1044938474622779404) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 12215148598) (lf 1153055658985029712) (lf 352291)) (node (lf 35738356244511) (lf 7084387480700872769566) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901705) (lf 1144024264971616328) (lf 8120901705) (lf 8120901705)) (node (lf 14020088509751603462204) (lf 129753513033766) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 6936741473815424745508) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 13087244400) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302198343) (lf 9371900844932887904296) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 1062977069569114216) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794823) (lf 3228003) (lf 8707718980185845383210) (lf 43432789794823)) (node (lf 16040386703) (lf 927853683088670796) (lf 16040386703) (lf 16040386703)) (node (lf 114912724082885) (lf 116561118134336) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 12751192076) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988180) (lf 10939924604) (lf 1153049060304551992) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 927825094444171288) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327672045589) (lf 7379562422871689527354) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 140753461166092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1026913085091496068) (lf 14227767331) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 113258020143182) (lf 679963) (lf 679963)) (node (lf 9445881518900173848766) (lf 103365904662576) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8707664933691781955620) (lf 13356032135)) (node (lf 59926403964965) (lf 819742003264143390) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 11543740460) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 17180983304) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706439) (lf 3178869) (lf 8707691961886615994416) (lf 13892706439)) (node (lf 12953460909) (lf 7526983234382605828120) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465414) (lf 123158993305676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 936838887815544844) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080595987) (lf 774708756708950046) (lf 1153035866433257532) (lf 2080595987)) (node (lf 34638710399003) (lf 7379454321087469649950) (lf 34638710399003) (lf 34638710399003)) (node (lf 729159) (lf 9371900854828492554298) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 7674692289463813898254) (lf 17114783987) (lf 17114783987))) (node (node (lf 8486322021408760414342) (lf 1597564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356228145) (lf 86869741010974) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 116009482878988) (lf 2056347) (lf 2056347)) (node (lf 3482023) (lf 103366441533496) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 17181425726) (lf 1204357)) (node (lf 57727649128457) (lf 107215269593152) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 7527091329569755938856) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827023) (lf 950362886474530852) (lf 1827023) (lf 1827023))) (node (node (lf 92919001391241) (lf 3408207) (lf 1153051257985663012) (lf 92919001391241)) (node (lf 103915728511141) (lf 12214992950) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769480) (lf 9371900847131911159852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 8707691939896383438856) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243039678052057092) (lf 3359103) (lf 1153035865627951152) (lf 1243039678052057092)) (node (lf 1499191) (lf 113259898847256) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 983152) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 846773490995822604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613777399830) (lf 107213658980392) (lf 8781713136357328388164) (lf 10551960982613777399830)) (node (lf 35738222026797) (lf 123155906297886) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 918844282663174216) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 127554355527716) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 134156257230956) (lf 2483101701)) (node (lf 128105521225897) (lf 1008922877850550356) (lf 128105521225897) (lf 128105521225897)) (node (lf 112713432342661) (lf 9371846801737359360040) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 140752455073840) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3440987) (lf 7010555475006696325162) (lf 11476787339)) (node (lf 16040468647) (lf 100065222819894) (lf 16040468647) (lf 16040468647)) (node (lf 44535388921925) (lf 109963645616186) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541542568) (lf 1153052355618258952) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12282175639) (lf 1597584) (lf 8707718987882426777656) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 837753101091291160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229322190992) (lf 927841586850152502) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443662515) (lf 1062953972912341004) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 13087752250) (lf 9003083092232709718120) (lf 1400995)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 1008918475039309900) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 97867943788586) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 8707628904894762926116) (lf 2617319431)) (node (lf 11611234443) (lf 139651063988344) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 92367299215400) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 738665108095467528) (lf 1597603) (lf 1597603))) (node (node (lf 9731956875) (lf 3309929) (lf 9003056036550084984874) (lf 9731956875)) (node (lf 1071953479747289230) (lf 113259362254926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323589) (lf 12885917760) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 15838576652) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122774184073) (lf 774708756306296856) (lf 1153055657374416952) (lf 84122774184073)) (node (lf 106115288719529) (lf 954846692208443416) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632852) (lf 7600959380553625829434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443654356) (lf 107761669537806) (lf 16443654356) (lf 16443654356))) (node (node (lf 10847144912192706764834) (lf 15033172003) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 105015911309471) (lf 918821193724297246) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 116556554960980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249059008) (lf 127555160834096) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 9740061028098481635332) (lf 3260741) (lf 7010609514903689986084) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 86871083253790) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485861384) (lf 819749697698054188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 7231862342004387381256) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3252619) (lf 7674692308155511570480) (lf 114908697059465)) (node (lf 12953460881) (lf 92369177608216) (lf 12953460881) (lf 12953460881)) (node (lf 114912858300559) (lf 139651667968076) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307833036972) (lf 140748494503948) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1153049060572987452) (lf 1269907)) (node (lf 34638576115755) (lf 756691607138664478) (lf 34638576115755) (lf 34638576115755)) (node (lf 974931) (lf 102262635364410) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 93468420816916) (lf 16577781943) (lf 16577781943))) (node (node (lf 22542605918217) (lf 954870335600754742) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 1144001175227432990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 116011093688332) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 134153572876356) (lf 1204359)) (node (lf 92919941079177) (lf 954873085252239432) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 7822257249148155150376) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1004399485067329574) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 6198790635083801870468) (lf 3375445) (lf 8560081975002093977638) (lf 6198790635083801870468)) (node (lf 846773498580123812) (lf 13691387980) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7181279307) (lf 102266795671606) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642343) (lf 8560136001704948105224) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295441557) (lf 3473791) (lf 1153049059767681072) (lf 14295441557)) (node (lf 34638307680295) (lf 10201530392) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 17046683768) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 140749299908620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105014031999119) (lf 878301994438541356) (lf 1153055658179723332) (lf 105014031999119)) (node (lf 1423205656064114732) (lf 139648580960286) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1777753) (lf 954873079682203720) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 17181212708) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 17181868148) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 1144030866671910996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747289221) (lf 918826691282436136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1062950674377629752) (lf 1990885) (lf 1990885))) (node (node (lf 909820593553129611) (lf 3408225) (lf 8707664936990316838954) (lf 909820593553129611)) (node (lf 12819194023) (lf 102264246075450) (lf 12819194023) (lf 12819194023)) (node (lf 59928820162629) (lf 123157785346106) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108407095464) (lf 846754799297871884) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12282224791) (lf 107215269789760) (lf 8707746009480191049784) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 7600959361861928157208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942163) (lf 954863184882860086) (lf 942163) (lf 942163)) (node (lf 2007157) (lf 140751447654412) (lf 2007157) (lf 2007157))) (node (node (lf 10773348923201055662114) (lf 13423108168) (lf 1153055660864077932) (lf 10773348923201055662114)) (node (lf 69823216672799) (lf 864777997927317534) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564270233) (lf 1144026463994839116) (lf 14564270233) (lf 14564270233)) (node (lf 141304358985967) (lf 107763548586026) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9597689991) (lf 3195197) (lf 6567833613938326896676) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 900803498022076440) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 140746615259144) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671497359) (lf 3162479) (lf 1153052357899960362) (lf 10671497359)) (node (lf 35737416605737) (lf 123154966904928) (lf 35737416605737) (lf 35737416605737)) (node (lf 990906280989769924) (lf 116561655005256) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930667) (lf 747687700647411724) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 119309428007061) (lf 900827138058944536) (lf 7674728343549600366652) (lf 119309428007061)) (node (lf 864792845495894168) (lf 9371954879332323426328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134705007206549) (lf 9371846811632964010042) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 134149948997646) (lf 2023543) (lf 2023543))) (node (node (lf 11342766215) (lf 1597552) (lf 11342766215) (lf 11342766215)) (node (lf 140200551866527) (lf 927828392979054622) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810587) (lf 1144030862041382996) (lf 1810587) (lf 1810587)) (node (lf 17248813248) (lf 17181311024) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 9740205152083657170948) (lf 3293511) (lf 8781496945983028166692) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 837761899331797032) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 837764096744439852) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845))) (node (node (lf 114358941237384) (lf 3449251) (lf 1153024870511509552) (lf 114358941237384)) (node (lf 106114751733905) (lf 7822176175558769311768) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092566125297862) (lf 13825409102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574827) (lf 792726996127137804) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671579275) (lf 89620801781790) (lf 1153052359107919932) (lf 10671579275)) (node (lf 138001394393267) (lf 6862963501421172195358) (lf 138001394393267) (lf 138001394393267)) (node (lf 581655) (lf 7600959383852160712768) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 1153014973027663892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727649128487) (lf 107214598537270) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691421873) (lf 102265856147496) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389369933) (lf 14161362986) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 104466221613116) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 130855843250256) (lf 1335435)) (node (lf 101716168335497) (lf 109964250021960) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 9371783751342576058408) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 140752455024682) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454317793767399558) (lf 3490133) (lf 7231970444888118886438) (lf 7379454317793767399558)) (node (lf 1062952877763674276) (lf 1179760) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893214411) (lf 113261912113206) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 1153035862943596552) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 107212585435160) (lf 1153052358302613552) (lf 1237015)) (node (lf 101717107957927) (lf 7527091320773662916632) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858284177) (lf 8264979114614571089974) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992464) (lf 140749836845068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 999903581552427150) (lf 94568939716652) (lf 8781713142954398154832) (lf 999903581552427150)) (node (lf 12953559213) (lf 8264961087021922041886) (lf 12953559213) (lf 12953559213)) (node (lf 5973385241) (lf 109959216758856) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347516) (lf 103365233573926) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 1153012775078117412) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 123158389555296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412634141899923931268) (lf 8265096200508301541416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 140750239719486) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 8560136020396645777450) (lf 9887797121270128132100)) (node (lf 16040583339) (lf 109960827371592) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947140) (lf 139650460008506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 11408850956) (lf 7315742763) (lf 7315742763))) (node (node (lf 31337759301641) (lf 10939924592) (lf 1153035866164822072) (lf 31337759301641)) (node (lf 66524816023607) (lf 918817894920978456) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990867) (lf 1144014369366868022) (lf 1990867) (lf 1990867)) (node (lf 68727597867109) (lf 1071986461069115404) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95119098552453) (lf 13691543628) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117051) (lf 7822320294045380313118) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007709) (lf 954876379022393422) (lf 1007709) (lf 1007709)) (node (lf 141304358887615) (lf 134151828045866) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 8560081973902582349860) (lf 10134610055)) (node (lf 26941055131661) (lf 83572548304920) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 116559775957036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 96766150443016) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955787) (lf 3441009) (lf 7010591507102250238000) (lf 113810124955787)) (node (lf 1369129474381414440) (lf 9664692344) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1062970472298815684) (lf 13422788680) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722466349) (lf 828752495148040204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972878684850667668) (lf 107212585173016) (lf 1153029269363392572) (lf 972878684850667668)) (node (lf 105565532782744) (lf 1143997876692516888) (lf 105565532782744) (lf 105565532782744)) (node (lf 9003002018649834406036) (lf 8265096210403906191418) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 8781388847497343172622) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282290311) (lf 1597560) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 9371900839435329765406) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 139646433460344) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 114361155321906) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3457353) (lf 8781532974780047196196) (lf 92919001325703)) (node (lf 59926403915789) (lf 11543904300) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 900814491527741484) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 1153012773199069192) (lf 7449944167) (lf 7449944167))) (node (node (lf 1812111379) (lf 3187075) (lf 1153025970023153712) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 7600833261072361553944) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092016033906830) (lf 14227996756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573222) (lf 855777391849848844) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12617728148) (lf 107212987924510) (lf 8707908142365311565886) (lf 12617728148)) (node (lf 138001528610987) (lf 9371720695450234617886) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 918839885153534016) (lf 1827033) (lf 1827033)) (node (lf 13872496543862660726840) (lf 1153052356423565332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31339370061861) (lf 954870335869190202) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557171377) (lf 113260972589096) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 15838576723) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 129754989428796) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p38443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2642e83eaa60f18441e5819b0bce1f0a981c12307624c0a982c6110796471a96fd2df10294c0e2d2860502d647540c753018f221e3c328481d903a4b541f752ff8c221e4c1eb87c8a5fb036427c455f8a7617fc2af52fb8a76157a97cc603030d156e215855aa5ef180c28d849f09ad4bd609392aea5e719a437552f19fd20fa47e452ef89261372976c137238d4bae29d855aa5d322fc45e4307820e0c1a8ead1d5028d028609092ae813f027c00580a0a5cf1e4c1d052e58ad6186a971c7010e0a1942970c78b07221e8294bc609252d4b7e48888b48787184c1e1813703354a5e30d88b5122220544879296a5bb01e404291eea577182495d4b6d826a2db296dc177019a066296cc5fd03054a6e2cf853525354b5e8e483ed117a4b5645f8862a53b4a7444c52d38f0a472496392d1916a4b3e488890ea59b18243b283ad0f594b2e0848182a593045c0c152c78c121d941db87aca58b0f3c09b91d0a587169430d52c18f5a4afe48792bd922221741f652bb8be24a0495089050ad2241c45b861aa5731d941d692a0a56f04540888026a56b113424752b3a3ce1e82958c90712094abe30583a702d6063a956c89f117e24343d052ab88de4aa644c92a7920e21ea952d1e72391226e47b889aa54714d42cc854f23d64722950c6090f0a4a043d6929f920a4a764838912a537153c0a392999132241c4055297831e15e43d6529587aa1f0a3e0c6870f814a4e3d0861b23cf479c4825291917e2072947c77d251b22f445f88faa5170fb4944c815250f244442e5285825e1db4198528387560cfc7f452818f0a1e82379c60d0de506e601e81b8a4ff16bc300855ca4fb17fc215855ca4f70d2c2d5814a905b01c441688ff0fd949e6348868f0b2949de3c992758eda1f0a033c1ad0d22019a939c8fb102322fc40845598cee15643aa52718cd21aba937c66b0d5d49b612c86eaa4d718fc3a652618c8a1d320ddc1a30375235605985e89073100c1d0462d83622352315c6c124d106de02981a30c5a0744315862f036e4984934462d834620b441788ff1202208441c81b70c5a49a60548246a4cf0474932c6010309498e3458488a4c3489c4104871916621c292fd241104106f60d181bca4bb19c43a6525b876a2e1292cc451004d495e05380bea4ab10542a48426a4a7068c0db5251814a02e2927c5af0b29019e03381e6a3e7011c8f951bd8d861baa3fcc9010ff11f663ec80088fbb1f7400448ed8cea1baa474c8e912022332425c1ab2379132e26984cb0bd1211e47f88469027052c3f5c7eb10251f8e3a3810f0fc623b241dc84b11de20ea0e3c1ab0cde071a926c675249706ac0e3524980c61652221c4190885491e0338594a48b21bc475c8d911d520de33c81c38356070a3edc8370fb6490e3fb80b891ab041c90f47e58fca2352920c8ff105948fe0d580490cf6071a418c6870d5d1f7e3ef8830848b1afc122523d8d8a1b1c2f4523b905a23fc42141e58ca2009c0f28651004e1dbc91cc139066907260d586790e5e07240078308a46f029c12f8242a46b20bc919c901107148c60d581c8a45f489c3fb522d8832012433d843ea457191437548078832012433d8440839f06940e747e38fc6201a914c1ab0cde070a913c8ff106d212636486ec89bf20bc480884889b3137c2e984d891a747bc0c346e58dca02fc46987fd91661ff2912c5af244718042af52218ff621b6477886ca43f1cbc18541c18356070290ec1ab009219ec0e2482591de209201cc661007206f290dc6d3016a095a463c7df118e18c2379c5f90b5a188a377c6ef0c6a1bca90cc1a700a6074290bc9111029485633686aca427179426b4ac78af6206447b88a495772aec56385110a062b3a55dcac7157e141c55d5211836205bc0b9830aa41f144434e9198958f2b1c565850b15714836027868303a12fce5f986a118fd312e6258c490e823102905c23d046a19bc3564bc382e22d9e05a85e890ff0fc43f4c8f511ee218235bc6b716ce2f0c34f8bc08fcf23e447d87e70fd221fc408846d0aee0522904c8f9240f238c43f52058c1a16cc294862295d32b94574869d15d5480e5c3920197261a745c84b6d81a247e235bc6b716da1a745b546b78d421a8c5f246b58d6e18cc35a51ff8c1a14ec2d68594a3fb07dc0f58e70a3f7183428c849f09f147e60b68198a3bf183c8ef51f7a3ee1c7438d9140a3ef439438b90e6a3eb1b3438447958f2e1e54328449182ee009a245c4910b02122a8f9c4190ab219dc22151f1835619ec0e446cd8d9a1b2c2f451ef82de05c401351ed8b6e05828f5c8b723d3241c44c51e7920e22da8f2c4a709fd08ee0d581ad04751ed630885950f6a17a244ac7e9112915ce2bc85730f59478e307844d093e145c27c51e1849a0b9416851df889a13f28eec44d0c1a147427c51db8f261f128ecc60d0a4617ec31051d78c221db43c987c905820e1a399c7930e660c2a8eac815122220221c1c7ad02c7207445f891882b7058c2c2815a86f30de4059825687030e0c2f38380a3a719ac35651d182f2066a8e7c9df13b619428e6c5ab068a1df28e5c3ab2385472630285990bda186a8e3c16d0335471658b8ccd067a329a8e1c127031d47062d28616a37f192431a91bd808a07228ddc10706113b960d181b89ca73b9401a802f1ca53b96772802b1cdd) (ReplayFast.packedGroup 6 0x21ce42d887290ef22cc43b4801916620023f9c8b30fe5201646c88048c6323fc318444b91fe112a3ecc8ff0fb122c647f88d68fff23fc3ff4631918618c2457c8c90c6122b646286308b9f22bc2e748ab9162173a454c8ab0b9d229e45685ce8af7229c2bd48a5914a15ea43ac8a90af5112e43a844a90ef21dc22553f58eb64dce3c6816b26e5074e0d281d28c2f181430b53f38cd61d329f8c127031f182c0c746198c0a18629f7c01d0615156e2d785ff0ab54fb60b693eb8256066a3d8c6090f6147363af91cca397182c8e547c18c221f0298bc60d262d0c1e0d88306a4ff14ec93f462b834e18aa5b6c61316d947e630991f8a43f06c490f51db8c22476a8f2c60f23c91cce0d887328877106421d44418832110239ac53f0e690de60d78378838b06ac0e241e7835a079a313c60d0c4d189630686248c47183431146218c1a18822b1c53b0ac5157629d855c8ac314ec2b044ab883a12aa21ec419087910fe20c843e89f3183c27c46298c1a18a222ac41b08a9095e0d7825689f7183c27d44f78c1e13da27ec60f09f913fe30784fe8f9318443e447c58c221f12185c1b106150c360d8830c861306c418451bb836246ea0cfc613033d066630981988337184c0cd47c38c221f0a3e3c6110f8d4f262d993c8a6df0f3c9b7521b835e486a8ecc5b323b14fa601392b702520572909d21327bd4f9e02184d6a7cb04240c053e3826e0f640d0c61303414c8e3099322a38f184c8e353e182124f7e3018180a7bb06342e584e8a7b7113428f848ea7b3005c08e51c18b4a18140a593152381204e2d291c9102623029ebc0d702f20f4c0cec61303394f5699f877ca5db18441ee92eca7a718fc35753d18be21e143ad93b88f831dac3e053cf8c02046c0c053cd8c1e11342ca52958c224a5296dc61325b54f2e20f8488a79318342fd85230c454e2e36d93c490fb4e2c43e488b917e222a9e3c88d12194a9e9538884a78b1bd438f46b18cde1ac2961c6110f264a5245ed2a908d1203630292c3117a22e445f88f711f620349d540d1819a034401353ab8b560d3403686a327554f0e09591d08c37181430d53b98b464ee29e0c3430ebe1df29dfc32f0f414dde0909376a77b16ac1a6806d0d46052c939877ea77717ec28c84d4a77324143d053b791e61de29dac60b0242063a9d9d28707e14ec608492fa902b15ac40a53af91ee21f29d6c80d11ee21841f65399a73211a29d5d39702954d6e304878d26b54ea63bf88f1121f2444304890f0f594e9e946877ea74b1e3430483b30eca1eb294bd2970ad615a41c153a38eda184437a83db0f914bbe38f84e70daa4bba9d0c5a30f1a0ed494b52fd8c26113428f92fca73f0d0c9cec75f0efd4e6e309939aa4eb184c1ee9274a7370f7c0cd5399829a21e22a6c5350a994df69be83f2a6b3182c9ac48158c160fc442e8861122223dc40a88f5031e4e5e2bc877ea72b1a7c3518c7ca72710848c65391888e11b29c7c725271b23d49c5c8f711bd4e2640a891111e21dfa426c42108d11f864268009801222cc3f053198c164c629c3c121028d470e30583b723854d76308935ca70b056c9c1c15d025e0d629c0c59102b9227e903880e911b22fc44f414d922222320a1c14d0ad6050a9bfd2cf11b54df60a3937ba62621822adc53b0ab549f629d927ca6f3230443283f291c3238c47053778f161d6c9b9528b8c164a2a482c77d065f0cbc4825289874e04841f69289255d4dd6958885ea6e70ed41c1c60907054da62d59368a6e34d3c3be52c18c124b029b7c613026e05e40d0536d8d3a11b29b5c5910b1e0cc293bc61107a21f5c93b53358c0a17c43c29334913317d444c5369828e49cc3be432f920e23ca196c32d0b260cba44cc7850eb614d42ce874111314d9e090929aa6cb4c7c3bc43838706063a9b1c117025e16c40af53618a6a1d042a752c58c264b129afc39107d94d761e89276a6b71d6c1d492c0a6b3063c94483f0a6af1a7436d9024a6ab030c07a5353812247b244cc54f1132227c48388bf11e6244c48687790f561c2c3ce5351a3de06029a7d1e911e54d360428079004d4d2e309816d03322db406680ef256e05729a4c75b25414a4e30285a30be24a4a912c53b24494d1e1e48406909f2444427534591e61df29a1c5fd02da184c09585b5238e18941fc8184a593180496453418e021d9a96ed2dd02b54cfe96788f091472444451857a8ecf1d9c3b58650a5eb184498283cb0b261f0a433c3ab10ce4bd2911c53b24454cf62e692c6a57b1cdc3be4867902a0e4495e486590ce219299dc85d10120fb40a392cb871a4b2a96ac8bd07224b5299cc9171127238c44953378c0a1d7c3c683b3266b1eb4968861aa6671a7436d9168a3a3184c1eb91d0a663169c997c69d0efd4cb63069322a6570ee41cd8406878705b41e146178b42145430b51e381b2478a994c53f0bd14c9e01f8079264b47bc0c25323826e0f648e3532181ba009a98fc57508d94c763c292c6877b184c1de91d0a637036c8f152e590ba218c48888bf102a22f4972818ea6334b0c09088c1031e207e433881ea62f17ec293862290a323dc428531591724c4e47b880ca6231b6c8db530f8bfa4bea945d28b031d4b5696a83eca61b241c48287a2a61721744318911117e205445e818f0b82186a95fc3ad257e4b32943d287121d)) (q (ReplayFast.packedGroup 6 0x48cc42255418f420e340c1553f8756049c47a83ecaa7b02541a9812f23d954ee29280f8aa7305cc1c255378866046c93f551faa3e121a487c90f116954d645c91c8aa671d043be5531a562205aa97c00d0131549634e9524a9db0ee4a76552d8b362222a01c2eb280554ae25a88a8aa5302bc013552785aa1c82a0bc663282d549616a8724aa470aec3e448ed8d9223b2a90c785258d470e8e188b4aa3f010c221551d883a17a2a8dc7850e824b1aa8cd3fd2a2f4a348e45515883e135aa89d50718d554461dd8408aa1f17b430c550da5be4722a85c3c90e0e1f1aa84c8b5242e4fc2a83c16b076a1e3494b55058eb61df2a81c2eb03aa08daa80c173030d53fe35486ab0ca153f61e487c2a9f71d04632487190e210921c2c793070953e6408814aa9ef0b1c19a54f585d62fc2a79d1c9117222cc3be8579102553c61a6869f0f01095612a8386a9df180c2f454ed85d61022a42c16b290953ae36d8c5aa9d321cc41554e78ce610faa72c69d0b4e1d6c3048495088e1bf427388911126534448b85c50f55538e3778ffea9c311542ca5473824e51caa6fc9030f3953769a78778a9b71e2c45454d191664ebc452877f08da047c19c94d0a9b321d447d54d7a5d2186aa6ac72d0e99534e3c987c8a9a301ac0b054cf825e0582a66c44d09ed532e03f94c9825a0572a63c8b3275e4fe2a62c5f10a26186445b88852562516636d9459097d530e048815aa983125445454bf8b06164c0ae54bd8b26057aa5dc5e509b552e62239376a86f17b42cc850f084250daa5bc60325ee127ca5ac4410ce6136aa59c1a1296303740718026a95f1ddc7f854ad8d464e7aa55c08f02b552a609592db16da4ada181c3030e69529e3b2942ca88f4ebc4599446a94b1734a0e54a38cf6110aa50d01b1f4607c47c6549f8b260582a4ec8931175526e1d8816b27e1526609693e8a92f11342975495883e1532a49d2cf029a1e1437e87ab0aea13b29a5c12b2695524602d8236a91f107c39b92eaa91b163c27f548b87ba066aa44c893122e1ec2955c4210be64aac2a65487a6e2153aa42c3b52769520e9e3879ca9031824091876510ea24643d5547f89ce4ce43d5547da46e08faa3dc173074151e62fe8184a8ef164c0cd5299a532153aa3ac13723f151662e4879c88df16a439b8563083e11bca2c846aa57b4af497d547382d65082a38c78528d31d6ca34546f9126206aa36c7850f5551ae2bc877ca8d31bf43d5546789ce51962e487aaa67b17343d651c3a42e4b3c99e91c2a8c71db41ed87c2a8c31e14a2fc75b0f554b1e963933f239949cea2692732739517601f8098a8b719ac8e9863f0e954aa6954854a8fbb1f742f454598aee1ddc0a554578f1a51563ad87aca8a71cdc9d844f58d9a13d4255539d868a4e72a28c44d09f1513e25184d6a89b048c1a2814aa8971d6c99a5449808610f2a23c7410d3a4d92a22c6710dd5510e25085e8a883485ca0e51d78272475aa1fc5ed0e8247248f5d1eb0a9550f63019350a8774b4430d48898842153425f8889113950dea1b854ca8731d7c47b5437a3d222dc30c48bd8be6108445e854c912b139c38f889511c94d569aa84e8a86b19ac93591d2a54f11a495384bea86717f49a8536d888e4db2a18c131004d50be3ad942d8f0a1eb2a15c421202950a648487a0a84f19dc21f5425818603da9a2d34f0a951d5624f84f68e9f1d5431b874ea537167c3a085f50a9e4a6c8f485792689508e2fe8622a8431e341d8838288b31d7c2cf85350e8217d48e688f111e6228c8f484590a95507e24a84e8a83b030c0c6541b8cb63b92a0cc5ed0e8218648f5854e86db0db44545417801222baa0ac76d0f85504e22f88a2a82319b421f540f8e16139a94cd299028950360ea82d2a817075419a523983b648e29fcd3f90ef1502634e846ea80f22cc9d093f7083e501639b8562a807075411e54018fb2200a9ffc6cf04ad4ff63a091cca3e301248f853fba51a187a9fcc57508d14fde34e8780a7bb485c9dcc8b50c3d4e869d788b30d3a11a42ba877ea6ef12542735337808e10fa985c0d726dd4bbe36a84daa5cb075419652a38dfa139a3eec4a3004d042e016810b00e21f743f7526980ba13e291bc03f00861572906c13923fb01742ca51d78266009a488c5070db612fc2738907829a220a480c60725dd23fe30393dc91ef17c49dc48f58c0a4c2a477c60525c91f9e2d487e691c705ac9bb48d982d64e8246bc5ed254523462d1933691930f348eb41b98cce06e241cc1a524d10a4e1498838918b07d48fe48c383fa483245fc1a7246d09160d382448073068c01c41918c1606420e6c1a50399187e302861e85fb06a417e42ff83520bfa0e8c1a503a1091e0d382468487069c1214249834e0922125c1a70495109620a8424884f10542134429882a10a2274c60709d1153e29a854e8a9714d42a5461d8c0a18723d6c6090f5906563058194831b182c0c641938c16064a3d7c6090f5d1eae30487aa8f6718243d944ed8c0e13b2273c60709cd13ae30384ea836b068c0da48ab917e22aa43ac8bf10e9220645f88808fe323bc3f848ad920222b23eec9010fb921ae480886a90af240442b48239202208a444c8e31111229647b88a4916723dc47a48a7920e229a442c907110920fe483883e9153244445448559222215242dc85b11a1) (q (ReplayFast.packedGroup 6 0x33b466f851919f2526c2238ac6a92b5524313859d0a6a1d7c5ca8ae3170e2e243a081230a32480c5c587810c0e111ca6c5371a6e2152aa10d1d50bfa1cc43a78cbd0e825084a40c7cb206d50865c18cbd160e546c65f4e3f9a8a2bac10f85fd0e620d5454d8cb50bfa47545c68b112af2340c305816b076216ac3c5939d11e223cc96793a51a0a1f2c31385270a42339467885f70792125471f88a6a6cf05bc981c4ab0bd14ab64718d0495d734041aa821f23aa351457585fd0e6232ec5c9816b255a4c0c31352ad843e17f439883551a8a32ec8ea8b9302d62bac95693038f96345c3b29420a55b2a842908cf706aa087c6a28d0f0bfa18942c1954919ba1cc465d8d150f162c5c2cf8535088e4ab468b83c90f864bd62f38180a55b1bf4a404d45869e351465051d58bfa05b40c184012a8d351610f834f22561004aa18d44a3070ed48c2512b8bfa0622398c1730736060a10fc21f25ea0d3c3988b81069e0d543988ca102120ce46518b052a864d9a398c3552a6a4bd41a7873102120ce489591832b3a33f28c1c75f06aa0ce4aad8d0b197a4c0c58c512b971a56cc5ca48ab915624326a2c74f206d087e6a287cb06aa17f4312859725ea1cc4084834f0672087c5ca8cbd19522c6474dc16b07621e9609391d527e1087e6a283c9043d1b2e2fa874108b34ab42a7421f9a8a1f2c1aa85fd0c4a160c3e187830f8e1b2c74d85972a924bd4a9a959f0e6204241a782eb0e0e10341c6839f04ae0b2c10f8459225617d43a0854f112e226c90b89090f4a1b745c88ca5293632e2895c0f515353a6e6a287cb06aa17f431285830c4e552497a95350e9e4f64acf834f0e620c1c084833905d60f243e3840d09e60e7c07580ef0a4e1bbc22c82c122561d7caad8cb5171a33fc1d886dd2305116662e8b7318be315457c8c590c0e314c09383b108b23a6a97ac3551a8a0f2c0b6819d260a164c098811d008a5254a9a8109069e0ce4aa892f518be56cc62952f5869e0d543988d452a6a05b41e5819d260a164c098811d008a5254acf955925ea5544183874f02120ce4ad584012ad156ce3af955aaad355a4895cc9719421d04895918506de4362ab4c75f2ab6035c54d52f5880a0ffc97a85d52b41556612b82c12aaf1e443e4555181ae2a8aaa5c8250ff554d61a78ca70e6232ec68a8d4506aa042419c878b162e3404aa881230b3e17d41e5816d260a06742c2859302620474022949518ca0e4caa5890d2aae568420081470c4a4c4ca9a8d08aaaf180c67595558dc21e8aaa5cd01162e167c09181090672552aaa8caeb162e34045c985f502d60ec49818d090bfa1f2c31395492aa220640c7555199ba2c5c2cf889b0a9a2a84210852719d55256178839f052e06142ea82c10f913516398810906aa0d3c19c95552ab20d3c398835502120ce4aa88d03197a35142ce85351a3232a458c8609274a048c489891523d222cc98988a50efe0524222869500d6117c66f93c90b6633b424685f3292935163af875b1a8955460848355069e0ce4aa8875b2ab655a4aab85ab162156c62c28624aaaf0ce408495510eb6556c6509557162155e69029578aad30ce4084875b2ab656c2aacc34f0e620d5408483392b2255a464b875f197a5564ad8c731196955a61a7835502120ce4ac895b11a06342c29a86050bda32a43af9569024634643c683b3274a243c48989150a0247a44599313114a15343bf814908be107c34a806b0916337aad8c34f06aa0424ac883392aa21d6cad885f12376328419c8109069e0d54ac895512b6217c446855b18eb6328c9d2891511661df4ad7c74119f95666ad79599195556bead68cbf07622e5aad6c3b3076e2e0aaccd599192d56aead595af2b5a42b413d8ef6ab5f096c138826f1df956b613182651e1d56aead5905b1db609a482055abab563b6413a9046ab57097c12e8ee0ab53040c09d53d980164f62ad3c0452b4b19e491855a3824e5082ad0c16d0309567e006801d02394d9e2f69366ab3b2c446508b8d260632d2acdd1bf04ad56661da8b80ab23168cac85597824247549da5595808e110aac9c5bf0c352bae093812315d556462ce85ab16911a2e34586890b29563e2f38184ab1b1c24167558b823a05bc0c255898bda153a6e5cb4d0b4a372aac3c885098556163ad9420ab07145c26b55818eca243e4878618a90f17b4a43473187761cc41cd81732ace06142fe87ccaaff048c0a3557d820e0472abdc75b2ab555e667f869d19ad55de210854caaeb4f1c94055738dc210848bc4dad8bea17dc6d653d58f0a4f543d65571a5d21862ab7c77d2ad74a3430c5569963246ee3a094868e630d541cd817302120d3c19c83bf0f2654e41c391bb020e1cc431b8645023a1f0c3e4803f080a1f2c0c286030dd21c1c16080f50a5e03d43a79569154203d4ab5556d8b5622cc989877f0af2051aab5ca9b25361d0452f8fd5205e1c6c810556981ea2a8aab3c39b05d610325d1c121174555962e085bf0705558e2fe8624aac30eecaafc24d070d555658b8cbb194e345c6808123274a167caaa555d88021892aadc59d2ab31d042fa9486aaaf048c9d29555922a4c4c0a3555382464da2aa8cd050b3a1d042fa94872a9f1d7c655554d8842405aaa5c811028d55262d98624aa8f18941fa85850335551699f93a4aa87329c3a08ca8a467) (ReplayFast.packedGroup 6 0x4f2464d55c78de6148454755bf8eb651c4ab089152b7b327445993c92662326aaddc19f0bca164427f5453a8a6051aab0c7850db616b42fc86f30a021254a388913110a4ac4ab084beaad318943e58d171a1e2a843b287852ad2481498b85210f5633746758cf7122e224c9515561a91e1e72aa9c75f2aa54ec69d88146aa3705ccab05321ab6e1b648e3816d033a046c09a9320aa2f180443752bd8e9a19dc2ae4ac78baa175c1c347a58ebe16aca4d816b10321e9445981092579157e1758051153a157c2008189158d46fe33a86eb0dde19148df85ff099e1d342b152958bfe21be0b981848abf2a742af880b0fd6221447e8d0b1a0e545c684834f19461d7c1aa8b130b56014419c951b0efa4e7468687370d2a1a7466c85af0126156c9ed8ce719e61b6c2fb84950a0e12fc20f92eb091a17542c787c28abf2a741aa8b13069e328c0918d090b560ce40a381091a16341ca8d8d0d2a2e0bac1a78ca313a62744028840d201e21bc5c783b1196e476c3c9929507321c042c18c610ece1b7481886710abe1bbaab3c7850efa4cfc3d5551baa2e0d3c65189d313a2403c1db886f171d545e1a78ca31a121d7c1e383c907762e3c6869473196d53ce2d7927ca383116c451486f85ee0f1c43741898c02046c0c44ac793a6274443b89e580f6272e06980f481a356dc06848cb89d215ee449857a90ef47bc93240d181a21246adb819f033a04d4248486fab6e54d406b8135033a03d40bb8087004d204e3b387c6900b033c401c0d3004d1b66300849c889705c40b7821f810e01ec013417f82fe175c0c44051958e0144a8b8cfd069e328c6848d0b0e821b645c7821f089634343a78803239a40dc47883fb242e341ca4d8cb70f2605cc3988387049a180c63086ef0dba40ba401c3f5073640341d88cb68db32b1c028821f2a2e342467e834f1946342c2258d0d0bea1d048e686d911e6339c95886032ba21cc41c68cb70f131e2c3d046d9a60a164c0b691cd11e64ac43c487830db2546a3c4c79d0db6341a225c5f50e821e148e692c711e62e3c95892810f3a0e34ae895bd19ce1b846304051aa2e0d3c2d28051194e34542258d170eca1e2499a834f194e0e8c1d9956719751e260288d01069e329c68a844b1a2e4b4c5c9816d043e1b66200817e8897545c1a78051194e340410f844b0802101468786d90a2614545508ceb19ba024c3a146d98bda169430c88b5242e56ec5c9949b197605cc0bf444b8db201445508d01069e329ca8b85a5043e112c5c9950f116a485ca4d8cbb077e1d761cd95c28e87149407e46d980a22a8417b85011a1e145466e809301f91b5e98084c18f864d043e2449d82da0602225c16d2b7d043638584ea80a31d7419c95170dae0d3c65481230ebe27844f285ed0a6a1b642d2860503d2571c8e488130e761d0c45a88b7117201ac0a688a3110a22cc9898051273a4cbc0a3869719be04342a48aa300e2042c17b87ed0c62112c24e86f90a1a13ac06180a52a761304676475d8dae1b64a8b85a5069e0ce43a095c7239250fca7988b51172107c035814d11664fdc3be8781193615d434a848b151e14043a7834f05ee149428f8fd5193a327c38993768daf545c2d28d030be2186ca8b85a50db2271c4e58d03069e32843af8123116a22dc19c88b911664cbc8e687390e7e4e7434b93130296051c07f802d109e1b5c31888ad100620bc087810111860c6a36bc21f1a064ac42f887890dae1e8c1c68ce50c06062207fc02d110a17c430286db0a261d7425f842710d221bc31888050f12043c29c80ff114d1d762e18495092e228c457805110ed1d662d2861a8db333fca8b85a5069e0ce40f485ed239222dc45c91e9256222cc688874127fa1df42a5854f0f0226944d485790eb21d7408686d908c211948e046d98cb21a9446588cd0c6221ac3c484250db21e72ae8c16d25f1545e5638355069e0ce458b8b1316222c1458c95910ebe1d04a8b877ca3c7185c289850d16162c3452a91e3161d573e3c6890eab9b05e40ce55cb8b0a1644246550daa1a4fc2ae4c2732091571ea8b91ccab8b2e242828b8aa4bf196c772925f03a1570e17b840cab831d9499a55bfa8ee0602a74d4e9084956f61cf95bb82da05faadcc77d065e1e9aadbc131238d56d60b68182a51f4a3c30d55a38d4a01c43f988ceab3b178c3e25585824604845c04ba382462e8aa18c13528614a8e2888495088e4a8aa07c511092a503c444557981ae067271fc5fb1c7d55a62908d0f0dfa33daaa8c6ef236d2ce62ce85a716714c1e3e59306aa8f0bc43775535878e035c0cf5307a8ee18942c18585260d5366a6c877ea8ef175c2ea83cb28ee546e1e587c2a92b0f1c0cf53718e824dc2a10c5b30a5218a28eac741206d460e689869d19c144ae459877e9c7f149c3134d458db61e2c3d14aeb81d20672563c21f06aa0ce42fe91d51a8a2bac3af8e3f0b3a508456384010f96060c0b2918311e244ac3be5183a42e4b3c9d2949b172d44ae3a09494958f0ce41aa821f23aa35145758e3f28422b1c3a785f30bfa5524312858322560fd40c081650bce1f0c8c184212a361d0468c8b95024e5612a8dc59d0ebe4dc28c1cb8719be33843a09182958f50842fe874f158e10040c45495972a568c68c4ac78b3a14d43af91d50bfa0ce43139549292a182c09390370e82)))) (q (q (ReplayFast.packedGroup 6 0x48c02885af0b0a1e942af85a501fe0bdc4e5953512da25ac721818910ee01ec46588b91166480c9ce48cb8c0a03d407e80c301aa14045c58619088e16ec2de88ca9c871d7c30085a50c0a0ce41c6840107362e545c185f10f1623dc39b85630212117c45c89090c321e8c280850f0daa13645c4445f8ebe048c4599313273a0524232845f1c8622928e0c9a91701272e2d78585170e26a68e3816d07ea49924d2c75f02461694302880926261fac45c88fd0c36187c9ce85bb23811cfe0d681ab04711a5e02285628ac32e4c3af8b8086370114024855c81ff1e942af80510672559c2d180ff024e15842f8831b0d2e186c45a88b9242e4c4c9aa81090b8e526cab48cbe8d2f0c6c3d2855f2ace03fc1aa85c716350c6e1aa8697162a1e942af85610be2559c07f875f0636168c02883390c364cbc45a88b91616485c459949b0efe2c1c34a83bf0e7d1d7630092ea8e7f526c58387930f86163c8ed85af12a6254452a870101261d9c218848c8d2f0c6c02885430f4a157c30295670b4603fc3af8127067215842f8861b11724c4c0a588b5242e213c0d49355021e0e8ca4d873f0d2e37e239fc5830b5e1f0c3c98cb9265e32ba34bc60100a115863d2855f2ace03fc1aa8b190636014419c8d110b8e34644f189e7024e1d7c2d1932f19be16bca8d93fb0c3622d445c921711664c4c6fc949b239a4d542ea8cbd0e6e04241df91db0ac21f0c21893408b8f049c3af85a3076e559420bd1c30c35043e01693b50326171c0b48167009a22940878417280103fe18d956703161e942af805106aa0d3c19c8b052b0a1d7464d80ff24fa327207fc18b2b0a26a44d285a30a860ce42f78ca90c3622d445b88b9242e4b3c459931326aa052c08489cb0d2e32ac3ad87850efa1dfc3d5873f0e7219fc07f8ca48d2f04242f785a30c3622e445988b7256222d464d85af135226942a19295192e1e4c3e187570efa1dfc39f8739194a1a5c07f52958f16329436d879d0e6e488a3aec7a50abe0d541a78b0503165614ab385a30eba327494a88b90c3617c4654529586aa0d3c58287a50abe168c028833926264d540a5810900d62a3c17b80fd0bfe168c280940719491d763d2855f06aa0d3c582818b2b0a0c6cab385a300a20ce42f7861b116a22dc45c921725624c4c54793550212272c3d2855f0bde0d3cae1875d071a0e7c6548c9718a61e2caaa49cb87460fd49da81650c02060a18dc7a50abe559c2d1805106aa0d3c19c83fb2b7e0c6c58289cb1936145434e932f0c3e1d5c3ad88b9117632ac45993a12ada23849fb841f021232a439b85630baa17fc3e4938b1939272e1a7818b06aa0c6c58295852b7e1e942af956700a20ce493e89cb193949f62d789a71356168c93e810926aa4c4c45c93b10a02187a4e5c5af031656142d185ef0c3622e498993550212180497d855d0e6e107ca628ca8863756fc202840107f61e942af95670b46014419c812713960c6c94a85af2a364fec30d88b90c0237e29fdc5f10bde33b294ac75f2baa526c99781270b46337c65785f12ba6186a18dc1271f920ec418d87cc9bf322cc9899452863737e43af932f0b4618142a193fb0be2186c45a88b71172213c45188b3262606a420b91cd273a4d540a587370e7e1ce434b810901fe0c6c657929519a50c6e2d7951b25f632c42ea831aa7f71d7c9978cbd19be1e4ca8d831aa65f168c28a93fb265d546e2d7855b24fa1cdc08495528637546caeb41a9834a06a418d55d78dde3f44a75d5d70dba53aaaebcced0dbe319a4e5d5670ebe56fc3d2855f0b460d5419c8b190be2186c45c88b326622c2c1aa84050802014452a8093139557562d18819242e22cc45a877f0e3a187aac3d587116d272e4a889530312272c43b55bf8f4a157cab3805106aa0d3cadf8ca4aba722e498995bd26a956fe58a81270b460ce468885f10c3622d445c92172626526c9aa95bd1971559e6878aa10f4a157c1aa8b170b4a0d3c0c58ba3194e014419c95670c3e22d445c92172626526c0a38cbb2b7b0424ab4c6010e61559e280850d0a2a144c67b8cdd19d611342d7809308561222a33c5f10c314ec6a9b85af0c0210ac93e944f0226009c041845109114d562d581468f4b01442d685f906aa0d3c19c86250f9656f43d28b151a1e344468981230b561e14ab38b91263a4ec496347a586720d3c1aa80510b5a17e431287cb2b7a1014aae94671a2e2c6cab38b9726aa1cc465f83b10f494d563af89e913d616b42fc86f30a02046c5529205262e148443b8ce119de33ec9988495088e23c40a6807b26a9519e19c834f00a216b42fc86250f9656f437994672ad23452ab3c5ad0bf25574ad0546786720d3c1aa80510b5a17e431287cb2b7a0fec37994670a422a8c02886f306720d542fc85ad0c4a0fec3e5834f2b7a519c28e85210eca2a54497892d266223c4967931d26422992a33c5ad0bf21bcc28094672ace4f242948aa32b7e245445993132baa574c58755d58b5a17e4adf8915262622ccab08b0d2ba7048ca29c5ab28a64732ab0c5f72ac1519e3b2933111e2053496795bf19f21bf42239466ab8f172427355bfa8e24c744e189c526422e2aab3c7650b5a17e466f8b0b19aa048c2d586fd28e2559c9d8c9150e6e4c4c9d855bd994e32a46528cab0eb6571c64f94712b7e24542fb95bcaba3) (ReplayFast.packedGroup 6 0x191c0135379a6f2472270fce1f04ca37d2b01c2bd01e95806101827117e1385e01a8e16abff05ac9da55fd8cde08ac02081c4abf701c43f98828abf318f437655f78c2218343e955ed84a2093c70595ed03cd514e24a878528a538a601a80a51c2f57bc0de4e0b8c82078c0134e098e52040417e4de580b6079a6f1c6bf048d37866f08e171bca07bc7054de19bc607ac0fa8de09bc7378c1008e089c3300fc04d4e139c52384c70482031c31384e0fb81eb1c2538a67058e2903e2385aafac04d00e151ce3b29472abe71c4c170436d88ae14aa1b5c36b06d957c62f89506abdf552c05c55ed80361942af1c04f2bc557ae18a81ce83a7013c0e955e98d82091aaf3c0532bc557963ef81d0abc71a140e855e180a61a0c0e855dd8c3a187c2de856709d1543e2cc950ea4671a9442d88349c6b48cc16f4e21806a06d2706d5dd1c6a38841018e0cabbf16d431255ddabba38a41038e0aabbb07fc1068e12ab53053cad455db806e109491080baabb319d414586f0a47700d47725233a466091a171c0530d060b8c91d81d0abaf0f1cabc55d58b6a4c5aae9c4470a1213a2ae2c5b502bd570e074936eab7f0bbc203556b8c7e474aab3c6c30dd1559602c814f265d554e240866d00861102a8dc5a10a121862a62c105015a009aa4ec5a128cd52262d0861ea8ef169c34e94c6a8a7143437e94530f5615a42ba8619293a139aa29c9171232224c97484e70ace1862a00c6fd25461d94a4453f78b62021408c815ca7b7045c9d8c60103014e9e2d08515121d416e787905b04fe43ca89ec0430cda120421f513ba27a438c38c913a98571a7c34e8c2aa74340b47e98719204d4e5614587a4a717045c2ae41f9a71641a481e81f91ce14e2e9c581ed040a39f29c5ce8d03de426a9a0c8e1117541e622b86ac9cf3301434e8bfa9cd739ac10181f7041e39a2735ce6b041207c473c4ef9a0f24d0487b4e6b9df239aa9a0d06504f63c5a83cd34120f209c4796534184de09d47774bf397e24e545f98c90a65f00fc04e50dda1ba4154784827b2189437686e826904c63bba86ed0dd20f1412e825907104ca3c92825c26904c63b9a780d0bd1e0209ec82552959daa09ec7cb5047a52a411c77e82671dc1411e1369046a52b3ca483a8265218149f693e826904f6413a93ecf0504c63baa900ca3b0d3a28624c7c6950036004c20c898d131e025c246869d131143b6876920120f609dc837520184de09cc8a850eda0ba43ec13e90eca3c70bd4206429985ce0a628f0cca717ea1a7c65251c386863b728e0c2e7052d437679682652189432675f82631d75411e13f9046a15301441ae508f81fe0d72831ccbb07622e4a829d053211a09848315067a0ca3bbc13c908ea0af486c36783790bd13cc686490ff04be3cc2821d56b0efd3c2e175840e9df307f481c4edd8b461a7c9d3861a94bf088c0e04a5994b2297c86e825b20cd297e130826720ad296685b90a904e6410a0dbc1f1036d272e4e58edd04b63c2a4e5c26504be415a3e2cef9215209c482147a58cea070a344c5f90b5a18922afc6890ee1043652f851314b103fe08683550abe0fec07f8ae312a6254499080508abf0d5408680ff15c6272c58d947701fe0d540868ae30f4a157c58c8b17069e2c143af805106722c542f885a30f8a22dc45c8885256222cc3be93310e6e2c2c2d7855b25d62c3420f85130db612fc2e487a3071a56824e5c355021a2c5c3d2855f16320d3c582875f0b4603fc57183390f0a272c45a88b9259e22cc9d287ab0f5a1dfc58386f507460bac58a947126621c44389870b161e2c2c887911d0a2e03a48f086ee939704341aa8b190f4a157c2f88b17134b168c30d47c5a3c618622a8c5bd0c31117e3e287c70ed64c02086c0ff00a20d3c22f8419021a269c5c089a5151d043622f87a50abe169407f80510aa22e4c8e088b911664e74086842b2405043607f855117261e942af85a508be014453291c1117222cc9ce8695116e221445a814d05ee107c5c485ef23862e1c4e5809327b62e2cae28495097e03d4061810d1721470e3d2855f0aa203fc5c985a508be470445c88b324024e728e0c0ff0f4a157c02891c3085647042f88b94a3832e1c30b8b908aa3014422f84190aa2276c55089a582da4f3c5b680d107ea21da2a8c05108be154409186010f4a157c2d283391bf222e430d849d0212051c4d285f127f6546c66f455182da18042c28551238e0fd40c148cb8b0a0f1c8e3445f81fe1e942af805106aa0d3c19c860108be1574975811b02261cdc4658a8f154229943af816d24ce0e341cd8aa313522a42465c0510c02117c975855d0f4a157c07f8355069e0bdc46591c12b4256a403d805f01e9476e2f78618a3831cdc19c838d07ea0e6c0bd95792381232e028860108be4bac39b80ff0f4a157c1a7833911960e341fa839b238e47065ca8b83172615844d4c78b11ed232e1a7805101fe470409182f70c02117c97587370aba046c08487a50abe169419c89a90ebe473447d92e910220524035953512da25ac43b88cb170e1d0c8e1cb891722390e2f785130c3126a64ef89db17262db443b445f81fe01442c2845f13522e4a22fc34f00a203fc2c291c10b5e18043d2855f0b4a181419c8e4314ca2a548e3816d260a0ef41fa83fb03062a945488109274a117c48a4e438ebe)) (q (ReplayFast.packedGroup 6 0x5afe17281d523ae093c165558d872635120ecc2cb05a2075c0ec91ef23e9557e0b9839d2abd449632181af0c925632891c171030942de85b90c7224a0da48a850b7a24643041b190b6a2470dbc1b29122ad7b106c29e8594a6cf00742a093668e7f18ec32186ad0e7d4d162ce9344abf349c433495f8ad770abc15587c8ad674e2c2d894272d2552662c29498a167034c0ef96b2a0a7414c859827304b6434a859d11b04ce42ca88ad1152356098486750e39e1a12e487154bd8b0652f2705ce0b03cd5ae631d86432b2a5ae29c1c5b701224e0ca6152f58baa4bd2b5cc6af2b955ade2f091ef0b2a190c22a56b582e2129c05b4333836206b419953818b024e02b59c45100d15ac61d783a917055abe048964f2c5d5ab624784890cda110a961c7d725855aae2db815d02be02541ac56a98b6e4e2c08b847b02b95a9e29a85f3114d4aa62d385f708421d0403bd2a908d101d603a800100ed1dee3bd85690f015a96288869d25555a8e2f9859d2d454b2e3af833f25954e662ce8cf919be1254223869d08424e6427352cb8e824b2ab51c69d08424d169a28780a9b705aca6d56a1a7165a4c9fb9426ad3f04bc047835302c148062ce9200ad3b0f6c3b6812f06a6502a556c0e123c92aae3058aa715562ab4557965b0f1605ac24a88aaad370e9c1d58aa692fb25f44bf8026ad3304b4040815cad2f045c0c05695810a01e4a195693822e488aad8c19d033e175cad856918bee168c30c88b72d1f4ac43a0941902121e9aa28c0db0a3e5142b46c75b0f1a1bf4a3f568b871e0b6c1f556898a0e125436d869d2cfd4b2e2ce95b92596556ab43c5b30a3a188ab42c6db0dc22df2b41c5f72d0310849b8530380fa1144245848d0a3e15f4981567f8b4e17dc3a08421298e221c25f567d8bee1d0421092e12cf74f1c2a556798a4259d4b3bc5810c4559d606d870709f9482697d960f0e6e107c3c0920908d159ce29086230b02161427c85e5033159c62f9957695e31a7c34e8af093cb0bb44f242e383ee0b8a8e1c75f238544ee8fb913a9a8b17dc6a25559815e5562a78c5ab29e149ce2d5927289eb174c27a52ab8b364aaa45ec59b1179382e0d68e0a906319ac41855d98d9257626e5d5911b9550fe2cc943ea73b16ac9ce544d8b565132b08c5fd2c2156a63c292cca9170164ad44a5f8082297a59cc5ab1671513e301944e837304dca4541a3834606e2b37c60911310ef609583bcacdb17f4902560f8b5a583ab35c78d07525152b34c351025e571294bc785075e4a5ab33c81d0321599630b851511762384392524f8a76493ab31c44709cd15c690b860b0f164abc0b585711151598629d86012cbf17a427ac0b109e94a063ad89052501597602e847308a9244624a85f71221241e48384bea5b704ac0b092db269958e620c864b0c721804b1c565785ea595ab2dc3911a894bc697883e307ca3f12abcc16d2af159660b695d6acaf0e7c14e565581f603d4049852a890f106420d86410c7216bc24356538c060612b13c2f505411d4e1cf962688b31d4c1cf82f5080e05fc1dd84588ea71d4ca5582f708b2473e1cd83bb080d1d4e31c864708324e2c32586412c9e473c31c895d0c961d4cb2896529347266c4d18a2d0dbe291ab29c6470c721bc44f3898513ae266c34f91aaaca327343a089e6ac9f190431c86aeac0705ec823495d8c8e18e4375964c88b3257408484192716191c32586410c7226bc4e689e707261e2c2fa91cf0e82167422c5571aae22432365c5990d9525764ae839f1329257617786470042190400d96512c9e095cb01895d080e0d441aa815503ce49c44628984aca30bbc00986392462492cb018355080e25761e4813d0c8e18e437495d512b9593e17782971329580e009863905ea0e7c14e82a124960d540479603080d1e9e2fb87a7133b0e340bf499b93361b6c370899c933728a436e899aac9b180cb1a4385873605cc1df8384ac97244c958879ca71718049c553bb883210749dd56498b5a17e49755647883a106c29080db09f1591620c841d0bf6149c26a56438832106c32086390b6614a4243c4870912024c35756418e8246cab1fd27d208d58f61e4840eac77106432586390b6258e63a692eaac6f149c26b54838f3217a2900c7412905257620c86470c721ba4301841d0dd6135c280839f05ea27ac0c285db02fe192c32087cd0822103490083a312ca25844ae87850be2168c3ad890eac6b106420e84dcac674664884870f233558c631c864b0c8e19048e7561f8a4a135ab0cc223038948060ab961e9cfb480451c48c59cd65864462903d040239f2b17c419083616dc246504bab9647b2780d04b1e0158b61da962b8f5a58a62bc818eac4f0bd420856258366411c13e927c86fb0df42f45623ac4242e413990aaac43096c13390e6ac3f14f420d835102a21dc42ca56178c2214f420d8a238eda585a50aca230a0a143c50a4a2394461424509538b8b624e2ab0ec419083602442db8488ac373c3478e82611df558667358e8720be07bc84b5617825e1652b0ac34b26a9584e285939110fa1c92a07c8bd112e0534a0756118a42189aa41c5f52906153ab07c5f90ab958360ea83cd06691e7e3cf85bf0f4d582e2fe95dea833168ca0c56098b7e173498c55458b5655149ce5607836206bc1c448c3834a230ab02c1af04ae) (q (ReplayFast.packedGroup 6 0x1d32591c3a316ae0f14a76878b0f3a240c90b95ff29362c8aa76cb2d068a347aa6fc78b29b6537a5abcb570b9a05ac3ce94ed1ad92d5e5ab89030f3a1e2c3c28d6c96af485c96793b5285e2d5ab25d64b285d55ae2bf85e8a4731cbcb844da38ce231363398562985718dc32286e8984f0b9c2034b2f965e2a725adc39305b243ca59bc6b518564092597c5f7095a48e42d686890de64c3cb07966d0f9614042908737083e19dc916874d087e55ac0c48043071a100c200823f165e1b6c3cf890d1212222c4599477097e125459b94f1184d2cbe1c685f72e2624244598c4d165e2d6a626c5ab2e0e4a043bd8da30d46313291cc4ad2e5e1bbc1f084af0db640c4b9a9769244a49fc218874d0e56193420c95370f9a18441f084af0db612b4b9786ef247221dc228924f0272328c58983451fe148e6bb4922524fe10c43a6872b0c9a54dc20c873707c212bc36d8601071a0fe43cf890911662c4c8e694f11946300c91c9350aed30f8425786db095a5cbc37786010e625db42008405031203fc35a8c2b038244448b49769210d5dc634e96e2aedb1f341f084af095a5cbc3778b130db65db47f88345069a300c65182f7078a101abb6c6db071a0fe47f88cb719b2351434e85111216238438f86f52eda5dbe1a28ca2aedb1db4bb5d2f50f91536e30594da9b2b16742d38d94aed309bc6305767825e328abb2c057019e5b4abb1c6a30fcd5d8628291daaebf05ac0ca575d824e5bd41a2931526a95d6e33a92309d373a6c65b44b18b4617bc2585759ad8e1df2258c53528324d8490084b11136173ababcb071aa22be2baac67924955d4e00a8876aea34a749b0574f869a300aba6c811270d5d2e3009701a44a5c02ba4c6710e955d1e21f8562ae8b18042f457438bee32dc6868c61253f0ed494f57419a1a238c65b573f849a0b32b9ec601257b4af4911573b8d4617cc2109344ae7302bc169573781ce009ab9ac40102fd5cce66b9569195d5cc62f7861aa923524411f572f873e05fab96c39f080d5cae67894b919ad5ca61cf9626a9db53b4481572582d65c92b93cb0716222c6c0b5878b2e4b0ed4b91c4b3122650ba9b3d367004d5c863a08cb4ae3f0e6c0bf571d83aa5afc19a571b8e822a6ab5dc7411941555628795711aa31e2c6a85491a922026294fd42f0f0a4a7c6a854978e821e2c1c99292a8070ed4a2b53838782101a6a8c3932aa9349e3709690895f12bc6938cca9a7f1804ad04d2d8eb634fa693d659153d27d61e18ca493e727cc4fa802695a354f49c14acf891a525c24544af99963444a018b911a0e349c1a89363095e1f3469644af8b46349c1a893632e0a1d3c097860b0bee1db4b5d839b073e5c4c481890d25d222348ed850f0a0a2b3c9a98d511b2e05ac3c585350a9612bc4544acf895a1bbc2fb8ad115122b3c2db86e11c964f32b5dc3510eda04bc1e28335250a101c0bf81110e665aea568cad123d62afab7fc6732b294f2e08b817e9a5b1d3cb8290369a4f341c2fb85a32dfe5c4c486888d153e349c08481172e35349e2d19713121a4ba48ed85050a022424459888d1a4e4e2c30085b12d2658ec33b874d0c9a4f6c0b78171269a03f41ff815a9a4f168c2fb97051a4e1d7c9e0877d067252ac6024d279a66349c696854b0b6e024422693caadff168c2fb84ad153e05fc0848117022a5c748ed85010a0a5bfc2db80912d5a113467a4d279a6647ac693571d916e47a4b8dd36119fd12ce95891e90bee16743a0854b09665a9a8f5c50f084247ac30c5717ad3247baa01d40317214a3e3ad928eae1319e43a65403a806341a366c1730d995c0e27d84ff089a14caaabd5672aae1ba2a01cd1128065c0a597c39b2e262cbcb75c903076a53b6967942ea807168c2fb861b116a22dc45c921723d24ac4989971702124d84a018b148d9b1e4c5b394d30bd21b34b84540382125c4c0909387028a0ce4b83806b19fe500c3e694ed2dd5500e08d86010a7627544eb8121078a1db491c96d323de2d9c65c816b031a030c175940303aa08d419a866f2d7e48c25b3c6110f262d9c1c3571985ce1022b8bc5f70b46186c45b92b12e2605fab8ac6e1236d5c4e1c6839b073e32e42fb878b2e161e8ab88c4ad0dde1d3cb828c632e1f1b84817570d9fe25c2e3708c62ae131c1c2555707869a3012b82c74119fd07760ee91d2896712cc3ce57039a22168c2fb861b11724c4cb79970302124e1c58a5703ade617dc2d1861b117222cc45a9217194a1d7ca4d877d0e8232e4ab48cfeae0348b42b156ff99fe50dc66d56fd8a1e2afab7dc7372df316c4b4956f7878256faa01c34f28055bd62f78758ade72c541a28ca4ade30d3c17b932aaddf16942f796eda70e4c543ac56eb99724fd4689560d8b061614b0656a5867205840af8d0300d60424b5256e9822e5acc91b815cadcf1d3c817874119ad5b960b9839d03095b8e197877aad471d04b5156e186962c2ab6fc12126e55b761c89288adb74dd43cf52b58b66147495a481582d60e9c40a9358adb34e3c3bf56d785ba0b6c5f856cfa42e4b3cb6756d5875e4a2c2e692c0a6b305ac1d39358ada7044c08d8026ada31b6c3cf56cf875e5b36a2a85cd27694ece1d493b32cd55b2e2d5834b0efd5b263bc96c7865e1e72b46c495088e5a32b62c1af28655b0e1ea87932abd5b066678741198d) (ReplayFast.packedGroup 6 0x2c8c8d595612c960ed434e8d4e989759b435a92612eaa589c0c2817104ae44dc5f88bf322822cde1a68af8959f0e6c1cf817b08060704567911b23563d04b00908c959f498439685e909560054058932f01e910262568b2102361b34b3686890f9616b4b1c81130c021b6c2fb82f70812101c1d1964b164621bc5674b23ac9210fc336918323552b3e17b9261159e569c0c2817104ae56ac6344acfac4e448c0d589e5004d1b3637795212c7e5922204c2f70d121f2c08d8b210db612b41cd839f02f60fe4377902f095a1bcc29085ad2c721834300853b24c21cb42f4921b03b312ac00f80b103b1087654e8409043a131459086db16460d741e084ad0d9a46dc377839f23c51b3625695212061102620484c516421f34308821d07f6101420081130236180429d84ad16460d743b686cd0c021b6c256902f10631db43778c2b2aae448c18586390c7619d40c291d7052e179ca91833688132a7426285532c7249842568b212a4247cc3e68611043a0fec20081130236180429d86db16460d743b68b372eaa589c20481730f26534c5b38acf10624c0a204c11b0c5a32dc85b81af08112cde36d8b36964703fc10e4409aea6095a10ec4c516421b6c2fb84ad043a312caa8974f1c6e46dc377839f05e22c8c2044e37898a12b459095210db608748184c4ba29654848a74acfaa722d9c0d88026843b131459087cd0db612b46259551078a5d3c10e8331080e0bc46e84331873e374210ec331098a312cba78b210f9a55443b683c50236180429d86db095a47cc2a996391c6e483c203821d065a0cd40d8862d0e5e48445b391d6843b086c10e8acea41f5d3c3e69551078a0e6c31692e49c6f12b4a90853319b250d49074331898a312cba78b210f9a55441e286db095a0bdc203839f06623746377902e86631f34aa883c52e9e0bdc203817b2de21db4308811b0c0214ec25691f30aa658e4316832d066206b48eb8dd10126572c07a93f301621e3c2f44dd1ae9e554466c86db05ee101c1c6839f0f3e569c486890903ba2204459806b0b4e1a74288936498973fcc2628b210db6312a699c6c90dd1312e25695211fe12d5e33486ad169718f43744b219c6e5c145ab9037164238dc1f084af16ae5e1c2fe87cb2e152c8671b8b5707c212bc2fe8b21073e37443e595490822102c17883c5206e1d046258b4b1a66365c090875f277937466e883e1095e2c842fe839f10dd374657a8e370c16344c65c972519fd2c8671b8b5707c212bc08484ad2ef21bbcb898dd10f96102c1e283bf16424a7c3a08c8b16961b841a2914aa53f12b4377914f236e0d143708b009ba3042471b83e1095e2d5cbbc97130bfa21bc63ac5f718ea1d046458d61253e3742b89c4ad0dde17dc1cd97132e0a243463a888d0f964d848db970d8dc2322a876c79b235938de5ab83e1095e12b408d96491c6e58fc54f4e3787c212bc5ab96490bfa16b471b955d0d121f2c20283fb10de12b43778d1301fe318c65c921d21d938de1f084af0d121f2c71b83e1095e0e7c2fe970b90de5e0ab1fc39f2cda10fc91686732c4d38de1f084af0d121f2cb1f96f32f0638dc995563f895a1bbcb86552b8dc23fc25abcb570e9d2c86a95878b1a412bde57b83431641563617393829927160c2c2833098eb17dc3058af52b1a1b846498c7502d65c8aac6caf5240237446b083b52c9554ae699952b18dd077611a81dd047d54ae3709200a26f1b84b1f4b5787c212bc2fe85ad226e55744378b56a6d304849b452618c6a498289bc3e1095e1a243e58737021244dcbc18b152a565bccb8382f1265554ae09082e7265634b49b455219856497289bc3e1095e1a243e584ad16ae5c2c39b9137162a344ca908ca4a26f1bbc9958ff11c6f0bacb838b1496af0f8425797850d112cbe89b8e372a563c72396c72d0f3218d4a6a44c5898a2cbc5ab958d2efd5e3e02b8096a55b182c95650ed876a43b2bc6c69f1cf15636ac6817eae4f5dccafe9024a55b1d04b9392ad1969592e3c2964aab1b17f439884ad073e1bbc36d958d2dd71f2c818558daf161d046828c5f196a5bacac6578b8db640babbfcb57165e1314bbf85fd2f0e060c2f380510e620d74bc197898f9650561e29414af0f01442fe84ad073e557420097050dde16cc8db86b50dc22fcc8d9577f96ae2cbc26297872efd5c8e1da9722af0f5c1458a971105e25c1c7f9577f8bfa5dfc39884112f0b1f2cbc1572399265c8c6455783962a32e44718d12af035dcc7f8577f873e5c42bbec69f20495dee3af875b18295de62ce85ab169534b63af8d2c983f1e2c3c28c1eaeef421c1028ea0aeeb450483582091d1d5dce7ba81411cc95dbe843976d83fe4442bb4c1d704792c8e1dc8b22ae9f5d3c5895551aede2c4a71ac1d5065a0cd4099830a98230e7cad79550965f12b426283e1095e1b6c5ab8b2f2e5e1bba5abc4c50e9d2cbead7902e898b180459785ad098a55740bf44c5898a05fa57ac78b0f0a35c2262c39f098a1b6cb8544c5873e16b4300930f2c1e19dc0c0874d0c8a0de4395864d0d12100c1c684ad0a7658e45ab841f0e6e1bcc28087cb0bee0f843cf890d1116131425f85c9092a125c24c8af506363e447f88fd11f7a07fc1388e3495eb18348f7843f24625a1c228847b08f2165411f813900ca231461e8c11258e2bd25abc6771856))))) (q (q (q (ReplayFast.packedGroup 6 0x4b3c99e93b4a29b121435a5137808a5d6a869c3c90f99427634e917ea0af18d431b87989e3b041c1854c898c02076410e888919113a6e1a68c089d1f569c71bd22d2c913676395874d0c661dc26b6cb33286a59226b3c5ad261e509cb074c898d121f2c6448b18992b11ec91b843e9913048465e93f51a31320665e8cf91a325a3466f4c79992a31e4640968d1911355e17791ce9a7316ac09081489a3b11449274c3fa43617a2613c6c904ad30660d581af052d304e1cf86ee96432c841da83b11a712c866b683b71a3d131636f8ff0843b342c0ecc4c503b208745908c1895ef2bdc1a6834518252c862fe888916421b6c6138c3e98970ed41db8d1c988f1a7c6144c27895a1bbc1cf85fd184e42a4956958f2f11309e3a08b11184e30041a692ad0f963fd2613cc2716421b6c61fd6eb2559309e02884ad0dde0e7c17884110f964ab260cc21d2b5e0762608c2ef16b7104420383bf0f9920c69a387cc8647104420383c50f9908760ec84c5064608723f3ce370ce617a43cb86e8864712b408d86f30e6e592459986890f96180459086db064620c4812869f2f1a5a1c3f34831a47e12b43778673073e47023f3cc0b2ac22ffa191c4ad02361bcc39b9649166616b4b1c81130c022c8436d80ff0fce0c8c4184b3388f25042418c4ad1642180408d81130de616b4b1c80ff18961f9e377839f253d0c8e3bb9024843b1314300853b03b21cdc59086db095a087430887e7073605cc1df879316ce54e41c385e90da612ac4188c032e9e1a7cb7286ef18221c1c1ae832329a520c61cd83bf01fe1b323f3c4c5043a0764089811b0e6e2c8436d84ad0fce300cba7869f153a300c3008b3306ba0f143b6883105de300c65b89d113a6180460c887702722d6c63096272496061431b9211183f077c19b4c19873e100463082d9223920c61e286ef073e0bd44184b338c022ccc608d1410d6a16bc975923f0862120483586af1d1e07bc346909c96671bbc1cf82f5268d2b5639985e88fcf03fc2628cb70f1605ac10e89d113a62c8436d85f70c1612b43f386ef18c235444818a9d0792044c300853b05ee101c56a89e52aa25b4c597c61103aa033c19682d305961ccc82b4ad5965e439c78e827120d619ec42547e781fe2c4c2d58109073e0bc420383c52aa23a6c651421d962616ac2628b2102121f34686875b2e820874601974f0d3e1dfcba688fa843b0e6c07f82eb2a21076626281d9043a1f9c2fe8889873621ba3f3c74f290217dc0848b210db6304419c8b330e9e30642568ad50fce59b43778b390d6a222461f91aa9667182c3ad87851132592c1da97590b562caa3f3cc110672306459086db02122b549ec87e695ab0ce456a920125361e2c59947e78db60424b3682f516724cbc44480fd240214046238b511b3a1a7ca78806d0fcd30463a78b210db640bc25685f716421b6c3a78c11183217f408490370f9621bc25686ef0db617dc61383a32c963fcc6ab92010f16307c1a68b329aaf311c1a68b50987f480434f8c4698332c8436d874f205e12b42fb8b210db601443a78c110bfa1bbc1788411080e1f2c43785f70db60e8cb2581090db617dc8f1890d111a2d246824c1182120e341cd839f0f3e567c377890d236e3d04446840322362d2462f827104be4234acd90d2969316749b04b2d85d61042444c6db0bee17243c58d671aae14444444acf80a21b3210ec4c516421b6c567902f0bee13140848b2103b2087436d8b490f162cb456784ad0dde5b0c6084b2dab22357c5968c1926c24d3ca784b49a4021e745a48c3f121222cca7850b78cd22d2c9384d3182e61e4c1c34c118f9a40da10ec1d9098a2c8436d81090bee12b45678c111ba21f340289591073e0bc420383c5077e1efc10e90e9229a1c4c3bd88f323d24ac49b0879d0f16357a608c05118221044aa391b6959f07643a7421da9da08743c592011a610876a7683450f1648045a441d9898a2c8436d8601043a16b434481d92aba10141fd8acf25ca40bc08d860110de5d54150862d2eaa498436d818502e2095c89b90b718a94b9607f81d8959f1a241fd84050c0216b4aae84ad0dde5484b2486732ace1ba43648297247e085416641d996421b6c98181d9205d10261d1964b15490766981860102361a243e5840903b24b9459086db26ca0ff41dd975505422b3a9b2d3030c02046c34487cb0812076497284072a2e2c8436d82e7159f5d5493085f7159e592c1da818502e2095c89b8c54a607046c34487cb0812076497284ad0dde548492696490ce6470637486c923814b96590839b0db617dc552964b076a2a4271bc6730d8e1ba20ecc1d90d1216b4b1c86f30226046c3008b210db612b471b9649205e4a7e377867305e2448c374843f0c9211e423d9769004d38de3e58b210db617dc25695210d9a0e8cb258e370782483e58d83451955478e3ce878b197d38de5908c4b8db63fc2591c69d11661e02567d2612b4e06140b88257226e31a2366c2eb080d076620486890f962c8436d84ad07360e7c20183f90dde40bc256817b0b5a58e4306811b0c0214ec930872d2b4e17a490d86cd2d0e0762366d4352921102634487cb0de6183408d86010a762c8436d84ad2cda148436684090d6a2b3c43784ad16421b6c29d86010236183434487cb2cda1bcc29086cd08121ad456785f71896) (ReplayFast.packedGroup 6 0x1ba414c4f7b8f96182c256839f07f2304c84e8c75226a53ac34f8f7aa13b1d3c256909d29d62a6ca768ff10d3e47843bb934f17ed42764ea938285e305fcb05823b0d6a12b464485b502be04b40ad87cb073e0fe460982f10136010c84e84ad29d65e34812509d9a2233fc65c8d1318c6336c254c3b52ae50bc6256960b18260fe41cf8c8904761ad410d815b0f96182c22c80852d2a10f41788c75185253ac7bd42f1a13a275211dc21b0bfa16d4b0587cb0c1a53f4254823b05d602540a782c500fe04546ae9324858b190432587712d7908ee25494fd022a12b4262874f0bfa16d4311960b0f96062c0b0812d058a4814b43823b0d5611e4a7f912305e203ac89293e90c8e59443749017205e12f47695125835a4492a41c64b0c8e1074a4154ffa4620bac2038235035a0adc0c295ab132a47ba11dc12d022a08eca08d62f26490b162da8161025a04542fe82c50e6a4c949c9c63b0c861ab239ac6390c821ab2162c5b502c204b42c881150bfa188c11d873522460bc49f48407047a107422c852d05860b1427f4735847616d40b0812d022a17f4175823f246218e499244a9a9fa042425684c52c161f2c2fe85b50c461834305839f0806304c0bd84a9029e0254047807f0a5a357463a91f529d64e4c81287351c0217a28fac41d094e4ada39ac5df28211aa634586ac895353f40bd84ad2c160fe4201839f04360c1c08a8111021213143a785fd0b6a188c3e5860d031605842c58593025a5444a91968718f2572c35586a9246247d411a81ad18ea551c254878329d62a6c9008aa2895300842f48735095253faaa3c0eb2c0a0b42a91c1150a5a3574a919231046a08fc34686acaa4704b42c5863920ae4adc25385e8aa2316d40b0812d2c16100cb36845901ea357406792b6a9fb12b4262960b0b6a056ca65808b012a05fc3a784ad073e100c6098d5d286659444d1902ea13b1d3c25694eb1fe2312c2f994ed0d3a460c3bb909d2c96337aa76d0290a92462a84ec69d23060ed46574c4b9a0a312c84e8cd6a70750cc50093f51491086e2fe88892cd20454088810906a24d8c09785b502c217f4311960b0f96182c256821b27060ff40798e9b00b6026c24282e70dde502e63a913529d65df29c1c5b52c1617f431187cb2cd2502c1a89382a9471d0468253039a2233fc68985f726050cce0b885e1025e0cccb5e920d256d086e2da960b0bfa188c3e5966928160444097835102c2086c9c154118d16415c356421b87fa086c74d540b822a0444084835126c604bc0b0860b095a0e7c20183f918263a6c0ea81c118ea502c23d848529d644d434f8f1baede3c6a89acc09180222646054f1ba2823c6c25e9134a817042463a860b095a1ad461493bda9d64092614c69d0d3e30a46168899185d31d663a8d10a7271a748c18cd71132337a8ddc9d3004d357631d8643035a06ac3568236877f342c6ae874f20260efc6854d93aab633f21dfcd5d03b20efc1a883390bee364c0bf810919fa328c2ce875f23754cfe99f93c0a6cb182c0b5878b09650efe6c98d5d07c212b43a795af095e1f3436d936502e62d6c1df8793070e40bc14486eea6cb0f8425786db1aba364c67e8cb70f1648049a8c10902fd4d3e1d89180a60750bc2ce9750a2f31d3c6859013ab5e40da6d3cda70222075474dc335065a1da41854da7825e52f4a054d939a1635743a783e1095a56bc2578c132f15359620093ca9abb342c0ec84ad1aba35949c585b12d2619dc3a694d50e5653f26b2c1d9022e55a49e5839f2e85357608b85b1191254dcb4c938b0b625a4c33b81170c0258ec3a6864d26a1322608b938b2d664f2c021840102b5131608b938b06aa056c04a80432d65087602882f1082107660ec8c89043a131458c4d558d3a4a7a262c4c5154531e623d8479047e31ce02494a2898b0bbc2628d108af71a7c94f44c5acda17f4256857b0d6a13146408c790822103419c83a31aba35941dd83c91aaa31cc6d34d658d3a4e4a6aec3c91ab931e6256966d098a32042bd86b50bfa1f2c63c83391aba34dc66f4d5d8b5631146cd8dd70d3e01b4288875b253e1dfcbb18d6502121cc263cc4ad2cda1314640857b0d6a101c63c83a31aba34de34e84212025320621e804702fd31e6262966d1a6e366a262d66d0af61ad42fe84ad07360e7c6098e9b098a189c31296110a02160c63c83f522f2364c256843d008e4bd43e18c80a2f33114646869f22770b6488b4c79a28e43ac38c914a898b15ec74d84ad18260e7c1cd966d0d6a1f2c20091f7227614842628c788af759b4256805125ca15ec20887531826340c6c9ccdf095a1084a7591928af712b4b36805125ca1f2c8bc8407074615ec6cd8d5d9b4e31cc1dd8d5498e71d6c29a81210b56182c0b5878d28aa244c48a89192d4e22949488493092a11140ca8d930186148427c457bacda12b402892e50f9645e42fe8d37084215ec99596e50dde3fac1a2930318e515ee21085350a2204842d5860b1a321d6c80893f50a42357495184470af54c0e36f90149a6f101c6eb8d370776359269bc69d0b564a7c1a296f71a6d45e6256839b073e304c1fc8cdf095a340c2108d19197a53ac1da9178a5cb10f421d922d008619b411f52ad868a32a294fc75b0f1a0ed49d4524f8c6a18f435751e3808a492a8e7c6df0e4947063be88f1242e)) (q (ReplayFast.packedGroup 6 0x27e645993af0f02523c23445cf8b9e27e465e834b02424a24957881926264d544cec109133949ae892886107e148263b683db0f9147061a585ab0eb60ebc8e049f98b9e0d2cb6e89f9241259b4548520986965b741a58caf196a5a8c65c49f993f259b490485ce93f3173c4fc920986965b7454849f98b5a58e42e7834b2dba16ac2fe84ad22921bcc280852124fe49ec36d8ff106b60d7c97289f90d2a35b408d8caf1966111c90449f985e63f4437985210b5a558c30690250d3a1c4c4fc93a107b649ac4f287b72cc20b048f781bf05354b961d094e3072a315293dc34b2dba32e2935c9e505da07542fe860d1c2203d4169824f04a2021c3db9366910f221c48494589b071b6c3ce45cf8b9e333a253c76d0bfa18349e6844d0a3a04e48eb862123de129c2f487b709ed173e2e78a929aef32b40b589b102424ed40c683a301865c726a5c41f16471cdcb244773883e12fa2e7d27b24d612b4b3685cf0e9e5b0466586db16460ce41a68bf91982331c17992e52a99173eb3685f7024216ac2fe860b095a16b4379927f0a42352c6568ccb198233140b5878b0db612542238dff0b9e537c3b988a49a97360c36d8cca9a9314843794b23acda17dc2d58d490f162c8c0848d7702fd35266a48d4b2d46351a591c79d240224246c38b231af135deb3685ab0bfa0e34b3c8d769b0712b42fe966d0b5a49fc37985212c72360c1c6912302fe06246b693039362332c66096d30d3a45044f2835e9b0717dc2568d770e6e4bac9118cad1996330466280471a8a1a7424a8b3312063914a6d4d778bee56e43cf856f121222cc3c08d77092a537c6a5869d1a8d35de6c1869d1aed49fea9092eb2446011ca73527b999e315c1d084ad0dc245fca71526b8242477e65693f519a145fe1c98caca2931f3c3445145867e556a89ac75f067e1df2896c69d2db144ae33486aca25317dc6a85125869622cc9898851273a4734b0a927b06320c743948101224920b6461804f105906d6aa581b4a24b0bfc26f88c2a1471d043d04f7b8bee0e5437083ed25163c6e42f85cd2619035606a80269c8f1f5c3e14e33962638ccaa881d906b60efc6518e4703b233241d581211a163c6cb6183d518c20e548964f1b8bee0e341ce83ed2516318442f85cd0dc24c32723c9cf03b2332468687ad1a1538ce58983bf03b233244e78d0b0f5a49dc68647ad869604842d5860b0eb60ebc3c287ad1c4e245448c88f110124a443be927b028e1d040874e27a42e4b3cb664e1183aa0bb416544538a3e477a06ad1d703b601ec06a845300d1382e38f889511be15d48954d658ef64e3438f4d3d892a0534454856d26ed0efe0ec83be9a5b18ec691c64d0e9931be33c94d49897005c0ed8139243e0cda614c63324d527ce2d7927f244a10c4b1c874d0c9a1caca9b93b102e247bc44cd1d71a390efe6648d0b162632dc11dc34b2db9086e31c864b0e9907660ec83bf2c1617f411d840110de086a204c5dd09fd086eb05823b1aca0d5419c821b0bfa1f2c3058c6f0212102490289f3226a2a6c34f859d18961b6caad920111321d7c3c58d2293e734b467f955b1a2110263058409185227cc2ce8c4b2d4622646704c6fac165cd411d4c4b9a324a7c65e49f39a0a335c65a85a7253d10266968cdb0b4e33fcb418d10847717f4444823a87fb45143518d96860f34f43708c6e85e35c346e7423b843617f42da86232c161f2c30684ad04760bc40848111022e045418392052d0e0ff40a7808108ea12144f98e0b18961024173860b095a070489a94eb0d3e38cc7238c749c170b140c59123004e03ac8924c75a4f2079a4f9c1090c1612b41cf8c1328150ff62fe830705e2045408b823b2c1616d425681612d7204b41fe840313e6593c89193e893e704b408a94108813448c4f943fd8b6a058409685fd060e48141788115022e08ec10d960b0f9631d41fe912326490ff6b0587cb043608ec1788109022e17f42da8115060e48140b0812d18ea101c1d19303095a5ae430583fd216e44d4150874f095a53ac20481852ca247ba1fec12d022e0ff263ac74f0212182c256839f1826070463a913529d62a6c204954306863fc2204ceab211a08148a443fd8212182c25695cb2b2a18cc0f3934e860f0bc408b821b060e0454084823b2c161f2c1fe82e70811312e71381850bc21652204c60b2c161f2c1788117021208ec10d8e0b022a3c6c2fe85b50c46448c6258c290c1a053c16286b5095a101c89a8f7b00ba016c03c8aa30bee1b6c708924d081245041a196ba9c2338447198e270b2938ce843914103da428a713cc2b16961dc2708ce331c4e07fc7084b4b8c662d2a7bdce19256e14840779124989727cc03c8a9e87fb1ad43a7860b095a1bbc0e08c7518523dec1fe94eb1fe2312c8bf91ab22520c44aa14f7b8c1630a4256913529d6421cbb691409c17582c3e5823b05e2045c08a8f1b0d6a086c08881090bfa16d40b0812d1ef6448c4f9932505ce182c705934f918a44d2992c1ab249618e49f449f3822a045c088810913e64c0c1db8d129ef71ad430584ad0dde070463a8c29226a53acbbb97749e3712b421e86b50212182c1cf84031826070463a8c29226a53ac78d42f18476086c2fe85b50c46582c0af815b023e04b4178920508f61214046938b1ef605fa84ed6c523de18ec0d582998c92) (q (ReplayFast.packedGroup 6 0x16742f9854a8f034e3c3c046d38da615ac9ac46d3874e1b4a2b7c56f0bd11b4e9ac85790da544be34f84ae968b0e740c349058eda0f44a694887910e2a72457c67308751dce2d38772914f16dc08b95372d324e2c20c8b44910f129c4578b2b110e229c19c833f2ece4d4a453c4a7012216dc0ec84ad1116229c08481151a1633f471985f71692556c29a8cf3112e1d5c24a94db258632da453c4a7111633f42ce85f30b6e02440ae812f1a16328cad7875f1a0e44bc0bf48879656129c25688a7110e0ce41a48c03295604546858cd90e9e33f421e95af2a99221e25389050212342c3a78cfd2b5e556c443875f22f2328a482c9051c5b33f43a08d0a96cf4dd41f549059b2a129c67e8905110d296e3af95b8910f17cc66c8c030842221a482cb671a1633647168ca2914f12b42d89693114e1cdc6858cd91946296c2d3875f067e2414594515d884245728bcc3531fe544be36d838d2b71404e1ce817e9c67113428f96ac9c1759ac943968a9adb49642464b6786a652aa5a2d1ef27b52cae0ec8cc8915f22bc0ec87d122f122be0ec84a71992222c4574b298bee4b82546c74f202522be4578a5b996e242e0b993da915f12b445385b12d261cdc6858d0d194617dc1c892b8914f16c4300812f2dd1222e9c586010b62045cb49963b0cee1d3432695372e2e4f6a443c6a32689129e0ec84a71c65220624988a690ff1f7c3fd484d8a222132310c5b30a3a1882253c4a7060e2c623b9c54b113a47a490388f327f11cbe34f877a8da721fc3be469987220e9c970937507d915be3c98b67070e159636984aa8013141c36d84950bee182c0b5878b25c2537c481890d121215942b6856f0a6e14e40a68d3d111622cc3bc84e90df61be425f84c30d32031406388af006e0022253c4a7060e59b452a4701875e50ba2e7c8b328d5129e1bb8307094e173c397870116162ce436d85f70d3a14443b988811d1e2c44b4484210e8259fc57f94c70b920e54a14488196565a2459447738d3a1b6c2fb965b2cfa0c845a2472f967217dc52d8a5708421d0434e8511298e221a380c5fd2c2259e43e745cf894e0ddc18384ad14aa1bcc2e78b0702e63a3c9e786ef1ada4d5c58545cf961617dcb2d8d490db6169c34e8321161d129e1838b1486ef0c1c5844321888e12542888903121a242c0a6888111c213a49c88725018601ac16a80f4860f173c3b99325060e4e0cb36834b095a0c841ad96c307aa382c377912f07562a3a190d3832cda1e4c09084ad0eda0f443e486f52d861c0438386ef151a0ddc19084a686ef0d2c53f8aa305b65c6c9b343218b660d2c0b985fd0c1a14ecb1c85e90956007c05a872f07160424b0a86f31fe2203c2808321063e2384a938376a70759b454f53698d3a4e72716c75f2d0536fe9c68e4a860f4c943b985cf060e36fc1ad96c31c593a3e2fe96e49c5b0d2c25686ef1fe2382e25694ea9b7f0c1c2e793250ee63a3c3c983d10eda1f2409084ad071a0e743778dbf0e0e14b455d901d151b1b6c36f8a8c9b7f12b4377879307a21db43e486f5069605cc2d585fd26d259e43808e2d2706323466f8511273132366468dbf1b361b7c70553838db61d04b738cf11c171a742888e0aa6d312b4377879307a21db43e481730bfa59e43808e2d0e9e53ac8174e2d869617f4306853b279e59842f48d670956042405a96151c224c4cb6b886107e50c1e2e793250ee605cc2fe8e2d06b60c1c0c24e4b8e9e3fca183c39d095a1bbc1a58ff107aa4a0c1834e3b8b5a4c3a716c5cf264a1e4c0b985fd0c1a12b43b683d10f924da41c386cf2d861c1c12982a90dde12ac2f4853b0e9e318c9c68e3b1c5a09dc7255369a64a173c3c983d10eda1f243b98173024212b41c6839d26d21cdc3808707271a4e0c54f538dae0a34429c1c34b0bfa183429d85ad2cc24f3cb2486f30bd2488c6b6922d0956042405a96151c224c4c1af88611f0e3b0c7f7960107e54da61ce879307a21db43e486f5095a1c1c9b497111a214da61a58173024217f4306853b279e1bcc2f48d670a02124c084961526d220242ba814d09ce33d29b3c3950dc24d3eb6d83f2a4b3106c92c472f8a7605cc2fe860d244a583c9308c2908621944a6a872f0bd20e2c12984aaa64b1dcc2e79325269e0d2c090838d073a4ad425686ef0f9e346436d9030a64b173c3b99325269f0d2c0b981210b5617f48a4934f26ce0ebcb67933aa6cf528c68c534f869617f48e08d190306042494d8d04a64b04843b9834b071a4ad42e7839d22925c4468c4377866e0ddc1ba85e9059613d416653039ef631a2972c3451931129e2fe81730f26183429d85e9083a54dcb0385b30eda0f4425387c916ce0e1c36784aaa19b51c466248bd8be61a74abb88bd23d215d447993308ee7173c3b98e8f82e651e23b9c7732cda2a4a3b9c5cf073a315c66586df071a4b943c98e8f068a333c6608c990bee1a74288876d07a21f2437a871f11ba2214958879f0f461cdcb6085c90ee65922747c5cf25ca1e4c1ce8c5719961b7c0b98ccf19825a8c34e8cc7152617f4306853b0bd226cc25686ef18ae4f3c3798d671ada3a3c9818f39210e02d413290cca5cb173c1ce8c5719961b7c2d587cf199e330466885f70f0a1a743ad96c90d125b0295ac75b2da949fe28e844d0b66547c95a4e0b892a382a93dc7f90fdd) (ReplayFast.packedGroup 6 0x1d3c1f089e100a9306e6548c1b0fa234641d783cd201d306e30a8c0c80ab0bc430a84ad07c2015466f84210fae344480c869d087619b48154c0d87c249da594c6b5205224946cb86a3188126e62889358821f1d6c1d787852581015600485ef0b46186c45a921700aa043c4dc8cb5074e57fc58849b980120154087874f0bde168c30d88b5242e0f8430a89b9110f2c640508cbc821f1d3c2f785a30c3622e498988b5242e0f8430588871a0607641ad8b251fe65aec4e38b110ebe0eac091944d021e5d72592c33f194107662f785a30c3622d496787010e9e0f8430a81d924ee528a443c74f07c227844434ab3867e0d2c58249e18c2a26e63a089b58fae40da443c74f06c217bc2d1861b11720f840c5888706b626d47f98b192a8656143af83ab224926d619f834b1649221e2f785a30c3622d41f0861516325b3c93b8d1883b30f8430a81d9206d01563a780090bde168c30d88b7256222d490b83e10c2a01543eb9037271a221c681965b1969221e3a08cbd102a4abca9e857918120d2476e4815997a526caa147e1874e4d7a02ac74f001217bc2d1861b1182219445c88b723d2221445a92cf109e485c1f08615095a0d843eb9037271a144c3f080551a061b6c380903129465b0c3774055916601542a495430ebe0cfc1d591cb0efe0fc42e58719097d1f86a9e935d110e1e043f08c45102a375a443c741181234641a488158eb63b723f0c701294515363a08aa288471414a0f40558c1614d42a78b490a9a1cec20a8423195227843af833f0756049c8e58319114a064c0b3816905fe01543f044a78b460cfca9f41d9a4ee1f42004c4a7110e16d40048117271617f4311930f0e6e107c178850103b22054b4b817f02e60e346658cad198251dc4848d45199d20562da8117095a4e2c2fe8623261e19dc64a84192a6e16d40ae812d13710026178800903b2331a1a9ce4529b10cbe1c8832f1a890bc600484a7110e16d42fe8623095a0bc41a98339067e32849c58117102a22721a9c2f1110e17f425385b5095a0d4c4da81172d2e5ba40bf816502e6047c1c6928b15570e9c1d58c96950f0bcc11c80f514fb0ae414d4a7b8756348253bc5a722590d4e1a984a7110e16d42fe89b52a6e4e2c08b930f2c7610c4a6589b98e9a1934a1949b585e200244da8ca11a06219c65a49b58012076425388872c161f3c1788ca11a06249e1d581271ef65b0c62f43fd85b65b0c543435385e2002425381d9095a0d641a986b5113a0ff44928fee87fb1d3c620938d07f922769c596b3022e010c0ad435383b20bc41ac84a7110e16d42fe8623240a0d4c9c58117102b11ec0ad435383b20bc41ac84a7110e582c3e780091b7e300416e869f1f8a0c8440a8cb486435b0c17c42f1895a221c2fe84a70b6a04bc1a996e90012582c0ec87cf05e25a743c042f1895a221c2fe84a70b6a04bc1a996e900120bc4b4f8a9a85e312b444385fd094e16d409783532dd2002431182f10a422a6a178c353094e221cb0585b50bfa188c35a81d90f9e12b409796e90012140429682f1113a340c2fb86db19e2249466b8cb50b4e0c84b2d49258d3a311a44ec74f1ac231046e78dbb271a365c59486a30bee12544818e4929b50bc63b683d11d1e534c37a82f12dae227436d872111b60534b95489d9b36169c64642f1895a1bbc3a78c41271a365c17886a323551e061a48c0086a7129c44385b50bfa188c09796a9240a2a6c004c009094e221cb0581d90f9d0cce21092b8801307642a18887094e0024b6085b50bfa188c2808a930a52332c9ac8cc08013221c25385b50bfa188c19980090e82167429a860b2a863444551875f067e049c294852119be33e434e844729b1002625388870b6a17f4311850106a64d641998009067e2a3c2948c9a8013150c44384a70e9e16d42fe86230a020d4c9ac8333113a249454a85210f0232bc4dc8cd5136a00223c0c59d0db61e049ac85f30bfa12b40b98e8f25961bbc6368c0d05b60bb488d492586a6227436d8333110e17cc2ce85350bfa4814b43892515561d7cadc83911521249636d85f302e64b2c547489d894e221c2da85fd0c4614041a99359154614a466f435386660d4c19f8ca486a7221c25385b50bfa188c1998d110b3a2a7c294835319b659f465c43538be616742fe81731d1e32943af92cb2d061b8463e4333910e129c2ce85430b6a17f43118501025e585c1998741271a2a8c4f1852919be5a9445e81092d2a0572199c76d110e129c09785f30b3a16d42fe860d185a0d4c36d889d0672057c0b081090666153c44d890926ad227644e8353094e221c2fe8c2d0a861d3c2da862322f2140436d859d0f024d645fd489d894e221c2da85fd0c4614042ce8353185a1b6c3c092052a7a5a1c44e89248f030b7434f8780924b24944938a77001229ea44ec6db0eda0f44a6986f51aca1a7c53a4353910e129c09785b506a60ce41a48161153e023c6024353a64a129c44385fd185a16742da835319b65cecb3e8c1b2d3e2aca1a9c76d025e16742da85fd0c4614041e894d30dea336cb9d84212d064ae42ba8897113a0534903937708d601ac0b0835314fa148461d5325a706221a616c5430e9e16d431185011a224d649b38ac32d3e1ad49928c2ca6cf481455153598be610843b9c69d0ee54d5e3cf838d03094c9634f9028a573)))) (q (q (ReplayFast.packedGroup 6 0x5ac1ed90070eea1ddc34f9597187510c6379805506060ff421893c90a4e0f6c8068c29183510c66588ce918825b7436982dd18750ff61d38cb1279217ec6578cb907fa1bcc311874f196a16042188741204110c62858a912cea32ca1fec52715210c0e18183fd07c20f543eb900e87fb1f9c9e485cf0e8210c418187930c220f841ea8c6d2e0a5aec66b8b250ebe4a0c998835b11fa575443283fd07e131b66fe85fb0e6e31b23f3c5cf0e821cdc21883030c2201541f08c9d19ca0cfc093853b0b5a17e4b2481732d261f9c586835b1bf23fc4430879b07d9313628c8622937f14a437945cf86060f54806874f18521bcc62683d50606173a378c5b50c4510c637887410e6e0f443b694d306060154218870506920d2c3bb8c3b200e4f2435a86ad2d3a26fc58846f186060f44806874f0de630a43788c4da792149c60dd1d3200e2a5452bc69d153d1bc61e88303201a173e02a8ce92a424024b6194ea86071e4c02a83e107460eac18185cf0e6e49dc64e96bb1356269c2ff92c30b064bac21a87d70981173e18183ab07c2173c65185a30be2294c96188b711721d5c8f488b30efa0ce41a58b05297a04245a481171941173e606830387561e4c30880550b9e1cdc1818c9d2d7617ec64643038b9e1d0439b83a300aa295c19c8349069630ec9e487930eda0c0ca6986f11835295e1d185cf08631e4c39b876d0606534c3a0805507c21c1c21893c91836295c34e8c4d153617ec3c98611191b14ec636c6f32c92131c0b985e8989b575498b85270b5a33c42858fed20360d7c623c22f046603f252bc73713ae275452b938c983726dc4dd8cd714af4b8c4dfc4352c9110c63b694d30e0e1e4c39b83030dea1d0467489bf1382339467192e30de616b42fc96490a0210c4336867319a614b434e81d9088e4094430889129d61e6c1f984ed049a0b740618e1117f9173e1d580551836115c2e78c9d194a1a7452b834b11f323e45824a5787c222841ad88f9abaa2a3a450cff3286a3fba2e7cc1b074601543b694d311f2173c19c834906961bc63b684570de216d4aea812f2d3a1dae0b0815f066a077c70c46f195de583498b8a548b9f05cc02a8c1b07461db4a6988f90b9e0e34b2945cf87461e4caaf876d29a61c140b98055183623e42fd86f508ae0f84378874f188e1a743b590290d6a1ab4b4e86371142295c29385ce988f05cc67f8c47162a4f8494d4c47abaa2a7a378c3a30f261db4a69817311f217ec2d384570756184429d86f30bd2149c26381812716042454f876b270e1bc2622c233203523e637a8ce90e0e1a74671850b088e23e43bd8c4186920d2c61d48f991e223cc47c814d2562238427387230b9216f41f287a098370eac02a8c1b2ba2327260dc05518360d241a58c3b27925b84b4e8bfa98772ff4b4e8b0c98370e8c3c98c1b2792336caaf8c59072a1b7416d934e98370154669966d152d2266a9b88992da5214e3af81270632214c9749291183530b689a88f111f6485c9748c1ba3962c762e0861a94af4fcc8104a538be2186a4f0c5a32add22867f9902906be1a1c117912b1faa1c6c817488787e6219445045cf967214040c08109270e173a3b5c80b26261fac958886111fa1e7c1f987190ef51bc61f086f129a61db43b5835b163a3fcc34e91d31fdd1bc62fc81730de6140437a8185073a173e52b8a530d3a1b746b242f18b9e4a2a02ac2f10de2015465e8d19074e1d6c3c6937328aa15ac48c92e918365cc4685405585e21bc402a85f71836125c0b583a707221e2c00488d911de4a4c3f0873706965be458d4497996e32fc2d1875b075e4cd2178c49705e22a8a24cc38d0c020f841d18aab07c61db472385e72592060c5838109270d125e378805518360bc465e8d0b0b4617bc30d88b5242e221c957949b0b6215e4654969f18120d2476e8d1085e317dc17885a30c3622d445b921710aa4ac44f0816b074e0e443c58571255e526c970912906e20dcc24b8499024a1ce417e89f39076091a4f0c5f705e2168c30d88b926261bc402a89e1071a05fc0848117160e0d2c9c349e18de217dc60d82f10b46186c460886511724c4c02a84a7192e1db44f0833906964d8c58349e187da249c2f393db160e4e1c08492f4924f0f8449346f18de227842fb805513e60bc42d1861b116a4b3c3808cab0c025b9419f83ab024e4c0a4f9c6f107c201548a487d11c0e27842fb84ad05e2168c30d88b5116e22e496792b126261c040b986012dca4f3c9ed8c6916360e54370834b270e40c43cf81091b461cdc4f997468de31bc41c6951700a90b8e3af833f0756049c18e877f07e20b8c0c946f185e2129c4f085f70b46186c45c9313116e4ac43c9861100aa14ec2568c2d187605cc30093db2dca1b542f48b050f3e1b1c1a593870e6e1bc40848c4c98770f840b9860127b65b941ad8b0518a60d2ca954c2d981a306e30a82f093f317dc3d185c9097d173e430856b0b9d27861b0805507c20bc430a85a30bde186c45a88b9242e306c3af83ab024e129c9f8838d02ca4b248928b1883b31a742d388b313f215d4998405583b201544f085f705e2168c30d88b51182485c96788650e0232d468283a729361f84aff8ca10f025a7458849278746391a0ecc2f10b4617bc30d88b5259e01544f081d90e022c9465089271a092786681805585e2) (q (ReplayFast.packedGroup 6 0x52c084806b1876315c68d835f1a431f5c7fa4c3ba56222142fb917f0dc2354461d4d1b85e6060407a816528393236a0c92010a024bba620c90d25d2185a57bc345067217c43ac88b5116e485c8f496f71882594c0bf8165021231b448083a3191a2bda620cc412bfe346a646c2f7080d31b62f8931898830e8cadf4c178bee0bd417b8bf11aa2305a61dc6010bee1e7c3d187370b92158c912841f1a8e143c25f4c258e8217c42d186cb0f4204244868b2525d21404a4e4c1b80d6303617780f491ef1e2c3af839311ed2d261778742964b180c0bf93df071a2c92599c5f12dd92c962f284d70f42107cb3d48bd8a2222f258ec59d2a652b4e3a089b8951b169cb4142418b4e52b20e5c16b024e485c4278855032a0c741b980c3039609041674a5783b2237a4f9cad31586108456648e9ab265152473d4b509ad1d1e29386f28c6318c447347398e8e23a435246bd8bea137e3a092e085e30bc41f644c7898e168c52988c110ca22e445988b5109e485c3af833f0756049c4298c2d23960c743bf83f103261ce40b380530d0607dc17fc2ff09be0742263c4c70d79273e31c8026938f1db41ed8e46937b1d047f946bd8b46294c4608865116e4ac445a8855242e17c40b583a707221af247cc49f0a36136a433c515280d2076084956c8d7b1e2c9708571255e0dcc0c883ef06e21e8c39c86bd024a02a417e826113e5199e33381bc8fc34dec1f947ad8212556a24bc4bf1a961e72219c433246e0c6c025418f903a063a17dc5032971043e0ea876d07b60cd202ac2fb07c2043c68c83af092e1f44685900f0b8e32a402a8d030bda23641e68cbc80ab043c17d8d19092e342c3c08b1900aa33b44f389e30da62a8a3c0c5a3075e1d6c09096cf2c121c0645a8b1d0705125e02a810f19da0bec1f085fb092e1e0458c4497821e015467693c919be169c17d85fb1a320ebc1a581212d9e4fd465e81732675043e17d83e110ce1c0448c92e911f21f444938a8d0e0224649748927139e1eb4589810f06720cfc9b18ca2821f1c0448c92e9124e273c3d68b131236219408787e1071a125c0b992c8924f168c52948f990ce0bec02a83e111f2249c2fd8780924f16d4380891323d2249c19c8349067e2ff464e953d025e057c084889d12023392493c7011236219448991e9021e1f841c68cb10bfa05cc964818319ca0424480c5f5169123e63808913256247a41d7875b05f601541f088f9229224042fa874116924a8497091c102120e34583817325f124064e387ad162123e64de87ad1619219e17d8aa505f627a44f5805519de0f8447c87d11a1a168c52988b92626219c58d86d30e9e528c81b486786960484b6e886726a923e617d805519de0f84aea9149163634141a596dd2536219e65f817327c1205607e976501f51f9e9ec945c8f031f3caef47758ebe0cfca6c47558e8217d43bd934511e6107c8f484d7169217949f046d3a7b616c408b938b02e205bc21b8027269a532224cc49329b5117621585af24b201f424444318b4e1a74223853529b10ff62fa92e086070c0c6c786a318650c0e34f869d18490bee181843119520cfc1d583fd1a16168c2538c2d10a60bec24c8d03239222d490b845d10291266181843119520cfc1fe8d0b0756168c42982fb094e126465e845d871a0f54a9c43fd860610c46548127067e1d7c02a8ced07c2182c9e485fb19be169c1fe86f30c46340c2da85351a222c641ad869d24e63fb422e94d889330e9c0b5838d02fe042408b8b190696565a218c3e108620c0c6068cbd074e126234cc34b251110c61818431197a0e9c0b5805519da4f2466f85a707b6344434e90070d6a5a7458c834b2b2e267494444318606015467693c90bf61db41e894d307fa188c2da8b1908621c1c67c44318696337c688869d0a16406c7f68aa3188e1ad21fec52715450c0e02a830307fa10c436986990eaa0e443c584c719465aec9494755996e32d464b85a30e8230b234cc5ff0d320e443c5823b098e2c1465196fb25251a6665b8c970b46294c25388b5071a485c8e58165030910c61fe84310e9e1d5411d83a702d61a643a095af162217c4477969d0f021f823aac4310e9e0c0c1fe876d196e32d42d185f114a61d0445b91e92562153c0848755124e1a623aac5d50f06179caa0443188620e9c1fe875488630ff4218875587c212663eb83db201d10c618183fd196e168c52988bb11c222e498988b5029a0154218876d07c20e8c49387830f1e126494987370ab632bc4d689af196e17fc3eb8cb90f8e1a7428a86f50e0e4b8c6598435088e2402218cce719624fec0b583a7047623bc3f0834918750ff6181805507fa10c436987550e9e1dd43a096bb196a2c944334775a79240dc8068e030f7e173c3ba823b098e23e23bac60b197232bc6598c970d3a169c223875f067e049ca6c47558de6149c54884c7151d1b4e6588c9d098f0cfc433443180aa0c0c1fe8431098e4f243698741196a335c11d8b112baa295c1ed969d0d6a401a369c05506060ff4218874f0d330f6c80645cf8bf61464b3b8754898f32c467285f50e82310434c443180aa0c0c1fe86f30d1216b42fc84310e6e4c3cb248109008e173c9e48527098e133c29d861107c20f6c804879b1fee0e840bd85e90f6e402c54f870f0e163f2480382e50d69173e6588ce91666) (ReplayFast.packedGroup 6 0x5b0466391eb198216dc0488c1102120454a0c8e330a0a3312608d01318ae1f5c3779714965f17c42d180d500aa2cbc6618cad198e4d9445b86190a26332a597c5f12df216c439b8cc311165a84660889d025e143c19c8c9910cf1d7c4f041338736594a06ac05501aa2cac099817310ce0e6cb298ce690cf015466480d58266015406a8b2f10cd3036a17929d12012cbe0b9839b2ca62c3425786db0a265a449328b1090cf035440ac0551611035609980d50736168cb8f810916660ce460840d58be21d6445b91e9116a4b3c2d1813302e601544d889b30fae332c40a8109166624041a692e5198e2fe49ae93cf022633443ad8785266a43343d583a301aa1bd417680db04a60b4240ac17320264f7c37781dda9d640c2099c1dd02662c4a1dfc6030bca4f9c8f74133826607741df8b0d0c06168c583878b102a2c443a0886702121b2c646838d15ef17940c248678be25cbc0bf8b2515f20e3457b48158be20bbc3c588670226046c4a889530b462054280851b0a4a18645878b15161622e4223869d275e11b40358af1900a03d240ac95112a62052433c95112a6180c2f885a32e5e4f7ca79817f15f21794585838d15ee136c43386d505aa0bdc58a8af12cc92bde2f885010c322c5445b86dd2619219e57b80fd00ae03ea407c6d52c3609b413c90aa83bb219c09983bf19ce32dc3c5880f06725544ba782f703ba56bc67e85f5165e0424480889b12121e841c68322965f17d42d5972f02fe2c94630838d0a02149468386dd0f42336490089090282511a0eec2f7101e0ce430189d313a216ac29d81dd0236044c60685010a3614946798d0706463364223869d073e305c035807b08da5b4c43c92cf28e20f045978d0c982f305c07a4c0d85ee274c4e8881483bb0bdc19c860313a62744b9793df29e631842258d0701fa1b74bb984cf237e07742b1480f996e1e2c0b586030b56182c40795af19fa14d42fa881702122404900889723d21b5445488f309261dec26d8d070a4a1a7466c48178bea05fc592838d0a4a1e84683977119b1203e40b81130236042465b8d070b56305c606806b1a72202c40792b1240e306c63083930dba1e7c177873701f6156c280851b19b24db46794c1b80d6180c4e989d105ea0e7c07d81850a02146c292844b19e63364bc69390982f274c4e88804902f341c30189d313a216acb9793df29e605fc6308cd9071a1b7434e8c1b182e205c958879f05de1cdc07a856301a610dc8f74c1b8bca274c4e8806b1836112c60182d92c2633cc28d926915ed306e077805715ed305e2d58cb729e6336434e929f1a1a05fc0908c1729e6336434e92f527be32dc0b5860313a6274407a80fd018614040ca83b11946034c90491ef0dea10dca028d6495ef180c2f291ef086e135a433c133077e219c3a785f10eb222dc9588c1b069a2bdc1c6839f18761e2c94987a30e82317c36e8cfe987732d45fb8c550e820bdc3cf8fd504f23b4a60dc5f10eb222e498988b5242e16ac0908b3302960424035972f1876316c67294971961219e2f8875911724c4c45b92b1116a485c2d5812102660efc4338339069a0d1468d816b0f1652140c680c31a8e35dc0848c1b028935de2f8972f02fe0e3494987a30e6e1b749118c6918a62fc42c2810e9a8f0ce42d58c0d00d60514084817f071a4a4c39b92230b0a5c1cb79810f1a25346e4338345069a0ce42f887591176238445b92b119622fdc64b82f719720c8c1c6839f18aa1b743cf87a30e6e1ddc3c187852c12156c65f83a3195e1db43e48515278930ee9ef817f02ca063406180f5182f0ffc2018ff490cf16ac5998109024217c43ac88b92626052c03588b5242e219c0b5818d01863032582c78b29d6316c4dac3930f45219e2d586010a8632c4a79973310ce32e2099c05516120154664812100aa17c43ac88b5242e26d419c834d25ca32b48ef8bf92bfe0e8c08789c703aa04cc399832c936b015465685ab024217c43ac88b92626052c0358b33021222d490b816b031a030c07a817f0f4f0ba41d043bf80aa0efc4da84af0a261b6cb4887a7162226d41df85a30bee015425785130c3222dc95887a72eae0e7c17a8b05067220c64188752960b26d41df85a30bee015425785130c3222dc95887a72eae0e7c30081850bce0594b97811b05ea22ec47088b9116622d490b86db182e2c1c582895312a21d7c09383b110ee4cc40ca8b0b018601f407a4c1786460d3c5838aef0d3e4a7c38f93a316351e9e2d185f70a26186445c9313116e4ac445a92170db65a4409087a718760424bae8b33028a0ce41a6806b1942305c68d4c3bae5e32d48948c5e8f4f04842d185f70a26186445c9313116e4ac445a92170db630ec19c834d0f4e04240a2806b1a8e0d1468d8c972bfe35146a8c3a3071a101a6a3c5f705ea0bdc5f88d5117ed346e191838d0f46529407a47a786721804256972f0f4e1bbc39b87772f02158c89e9024987718042d185f70a26186445b92b111721b6c59981092e5e219c3d38737244a32bc8948c58936b015458489b506b60efc2d1805525ca30ec3a796c11fe526d602a8b09077e168c02a96f5116a22dc90b92b11a3630ec3a796c11369346e0908339069a26cc65691df17f205ac894876d031a315c6bb80c305d2021c07a4c3b8c025bd445c9313116a485c45b81211666))) (q (ReplayFast.packedGroup 6 0x53742a74dbb85d243aa6cdc1630329365e08b815a9b1f0ba459a4d878b06527a6c0c0c3281935e633984429aef05ccb034d6585b2473a6a3cb09069a2fe2692d66d1a4934e60e0923f0236158a623cc471fe9349e8e48cfe9a4b149cb2985e511cd348e0ed8068886710cc1f64d1b85b60fba679c27f1fa1323628a861e9913187c061850101f5311e7eb83e9200115762ae942725f53106a6b886298771d6c9d44c25808a0702610c51b296d306e1a4834b15dd305e06780f491d3399c7cb81ef1f5510ce2d188e8823316dc08c843291d3217443192cf25d223a25adc1b1035a0cda5a4c00919cd2cd607a80fd018614042744723a6821c8a597c00916692cae0fa95e296530bb43a143e787c60f9c7e34b25a42e4aba582d2f11fed242e226967491ef01f409c90b2914306c40d78380913f0114baa40d580aa0354667489da40e22ea40ac0091b010dde035810902b5035644e80d506ee205206ad5d501a90f463b683d129a60cdc15d838a88d7111c281846a913b015466180d5112f1854004488b80c2079a418c6730ce24baa40bc7d11fe912860a4889f27210dde1bb84a0900744ac33483228ee70ba407a47558ce61baa1bbc0d500aa0ddc3aa874101aa38fc3e793170b5a15f429393c90bf6183402a8773195a1e4c0b985e90e9e127c8108ccb1982142c66247738e8217d42d5812102d61e2c592810925324d840358897288203da3aace3f0f9e4c5c2d685850eaa0ce41a2834d1a4a043c6104755a62e16b49e485271b0e35e434e874f2d8222845948c47205115b62d583450ebe5362258c00919850dde02a80d5198604f41bb44a180aa333a21ad12b205510b606180fa83970ec463640d581aa072c21684a1086a04cc2b684592b5e180c4e88cb719fa12c43c585350bea042490089010daa225ca6d849309b6137428085251a0e107c3b98cd88adb56bc099833906a233f42ce8cb719461e2c3af87ad102d128602a81cb1656339a216c05503963322191c63d0dd509063759052839710b40e5813301aa09040488b48826705cc099424181aa10b40e58241094211641919419021205fc258838d136e26b43c58c24864712843a086030b460c8c084856d195e145465c456d9202225c29a85f10f16536c2498c8c8647140422c85f1064612c428a89b689431d042f885a306720d441aa84a10a0218644f088b90ebe22cc8f0877a89430d541a883390e82180c2f885a30eaa5e341918109290e1d7c8f04323964a1e2c65c424181aa10b40e584350c0617c42d182411392273466b8cb502d61e2c2508619116a22dc45d9217256223842588cff0d3a200c993856d064603d42038ca101860e8c09381948adb0b5417a856d0e49200e1c6839f0f4615b636e8c5e89634b749ef44a199ae145467f424186a20d5421a8cd71942300412088fb25d2185c67f41cb885a168c06a81cb0212045c08a8111094212c42db80911c66200c2b680d5085a072c08b81150222128425880910b6e38cc401839b0be2168c6728cf10a0a186441888b926a622cc0978ca116b64f0417b8c0090070e6c0b985f10b461d04b2889c919ca33c42828619116a4b3cb8294711a0a0eec1778793070e03d412988028963072c08480550962506460b88f68963222c21684a1073603540e581170be2168c66b8ce50a1e186441888bb11c212c467f488b885a12841cd80d50396045c2f885a30e82335c672850f0c3222e445d88b311c2222cb8284b196b61b6ca9244a181aa072c08a8117021210b42d184a10b6e024471984b10e8215b6a0c89010a0247a4b5688f30b224d4c19c83510efa1d7c64e8505193d12c62f88cb519ca33c428284950c3222d445b814d29b64ac42b6912909d2317c06182f501e9128606a81cb022e042402a84a1113a506425888f799a6145467444b18be2168c30591eb195e05ac3c584b0913b17c42d18cb519ae33943c5850f0c3222dc958879d0db612ba418c33906a227843af8ca0894303540e58117085a17c42d187410942335c67282f5073e143c30c88b9116620c4445c74106a20d54b5d82411801072e216971f085a5cbc2d180d500aa2274a61833906a20d5444581cb11ee242c60d817f196232741c6878b2871242e62d8c5517e2314c9b288f3278123de65a8c5f11ee32820e5d4c306a20ce4048972f0e825aec65a8c5f19ca1d7c1d8878b072605fc89483f508020ffc4818f3101ea0b040e5489d885a5cbc2f885a301aa0154485889d165e306c6698cb119d231045824c1b9a4e305e28984ae965f316c8f58c58913b2274b9785a3094122769c596f90b624f6c9e584c5113a5acc644922d0cee30a4b5085e7071a0fd419c835107fe002c04286b30b261f0c9e881e7118a302a485d72f0b461cdc3a096f9094317c465a8c5f19ca555466b4499a5d2223430c854b0a02545221ac60327165be4b1d86d3086a348a216c0d500aa2cbc301849902e6242c4d889b32ca64f7cb608cc7071a0424088941912021b2c280889b0f0a2424668879f0c221b5426c84db0bba1284251849f256e4d34662812d01ee14240318cc10b6e10b43b3859489332cbc30185f101aa01544d889b3195a1b4c3c596c1198e14d460b81091202323424c8896982f17c42d1817f164a0e342928c25198130463648378965f17c42d180d500aa2cbc4858cc30e9e) (q (ReplayFast.packedGroup 6 0x53cc215944f02261174b6952a1873e5682575c3c715d534962938d252ca605fc2f2804709ad49661db94009a4b1d1c69251eb821247aa8ddc3512ded46d6095816125b603bc0bac1750331378629092a09b0f5be49c58677022e18042d8815b192a1bca63cc5b1114e1b4cb504c37822e55a261ac1ef04024262252c4a509fd30ce3898719236930c66048c07180a302cb378c00930730dc6198c35186259bc61c4129ae5e04a41aa96af27120bd404880f50d570454088880482534e2404885b723da04b409496af1bc111461dd92dc8253024417a8743130647b409681291b0e11449c480f501fa033c2948c792b961aac99d81bf237511462288091130601448f6938924b14cee11a82c30572103c9c7829aa4b3014409482f501ea056c22c8115100911469c480910b6e5abc228812d1bc30bd407a972f073e045492c93e89adb125429a88aa88a302442db815d022a5abc9c4898301220bd43a185b71ada37846bc848d08a20e7c9f480f524b302bc89a4de1a71202442db815d05ea5ca4b2b811101ea4e0c05792589adb35b433786692e5135b69a98351067202442db815d13060bd43a19595249635b4227848d09121a54346850126761a2c3088de1180e4e642f685ef18614cee2e8839f26754e66bbd9042a71f555c3e64d6d81220bd43a185b702ba260caca9389073e044407a91350d5e02bc6b6538985ea06ac0d7839f052d260e45381ab035a190c31d809105ea365c1aa86af118a260a821c5a320854e0e91f924b0cde12329bdc88f26eb4ac46a252ef892a141436d95870c393e3e9778f8e839f090c91a81cea6e7008400f801510ed4db6926829d03814d9e2ce85a319f94d963ad954e8ef3168c34e8617251a1de29b1c9ab134e52c24e7c1ab139e492a9b0d4ab011e212c11a535f878e103a73cd78d1cf21a8c66d510fa6be445c388910ea6bf1c54389919ca6af04aca4a53399fa61efc7eb44eda67213b29a7c16b024e0ec40ca5345805601c282dc65911861094435882e9dc33b8415e82969dc3011492682bd053915de82d8ee08adf1e4c308856e88db5ce412b413f8b5215dc09f846ca68307ccaf546578da2095a2c6c15b02c204542c5858d025a195a99dc6430c8206140bf85e10bb605c495b812d0d154cc6309816d0ea14ca608a817ea64b4c64968966aa633168c30f44eb829a4b3c27551c18e8247023bec5ab06961df298ac7cb0d114c3e1a89362a60701040e34033806602e297dd05920d207dc81d4f8f9f0a3e1c1068f8ea0eb05b40ce505ba0ea416c13782711e51416e83a8f1304f6416a83ac27d04fe09cc7874ee1a0ea3b8476d828120b53b8613b8ee0a0eb4184775827520e94bbe977820303fe3fba977cfcf040e3f12972d27929c14b7e1f08ab323890c763b2831ca5bb0b9c1cc840689cf236c472814d25d2187430f85bd0ace139a965c6070bde5302964c3e101a9423e847835aa58705b41cd8184a5731db43e444eb89da13ac2ba9464a5430364b3985d30bae13e42c88198a53b0d449a952998c8a0c2a94bc17324cd19560158655097a4a2e232842480c7017c031859502ae0d6a941c3a526bd49cea4d92df124d49a63e5840aa4cb1d04949522382120504237520ba8fe170c8e74191875e4b3c90b8190a40f17c44da5201a7ba57fa854d0a906b513d62f284f4a3d71664ac44d958b4636528efc59b2ce1474e2db9698a39f169ca6851cb835a57b26fcc3451bf146fe28394e4931f106c4c7517f8b36511a8bcc5f1252d21de0c4887691ff17dcb2d47558eaa135a2e6d48d0f8d15ce0b592cf242e1e34b1641938e0e459a0c8c191032617342b944e9916a13a40a688fea2cf0f54a695149a42e4b3c3d787b10b9a58a247ac3af10ba218c47a92cf25d2564c2b95135853a493414b4ee184f23b82896c02500260472895c66f1095433698a8144a1671e143d150538a8214fc1844d1b872a346a809c70708b5402e9748a52a013169419e953e8707169409083b70eca105cb0485c107052cce2d28b329dbb345458b8edd194d3dee2d28a529dbb17c42d284169c4f4b945844c2d86962c32380d6090242168c3ad8e270e01242e28f890a90b31084a0442e3aa0e34620b3c2e302cd214e39b96f92d8121461a5881c9033128c05b47518a7a547239cc3490e5d1a060848b448caf47bc2f445bb8d3a1c7a263c6390c961d4222dc0db0a360bfe24f84fa85c70cfc2d18127075623d41f884a7098e1d7c16e82db05c6186c30f85c10e3a4e248e542e38ebe049c45a88b9242e213c459949b03260c743bf839700a61a0caf2885882cf168c616833f0756214c394812711ea0fc4263875f0c16059c30d91c90c3e17042dd91cb103222cc42888a50efe0c7422d86570d0207dc39c4167867e0eac1f8875f024e22d445c9217109e22cca4d91cb03260b8c18e877f02ce014c16b868305fd2d160b98b449d1f1e2c2f88a531c93479c3d14e47ad7632a24dac78b0dba26d2646c63f00d6482a40ec5a30d3a323428a88b9103a501a722d1670f36468a719c0e12e6d01a62c78068919b21ac466485790ae20ba40dc6db152d1b9e30186e7054219ec26e45518e821de228bc707093e145ca6644e99036485c44988b50aa213a2708c6510f2a4ca2701c76d078a1f1a44ec89d272137f64d889b323dd375e1768af09b7f) (ReplayFast.packedGroup 6 0x1d42031d3b100c20b5c16d82592c161f2c2fe86110232018c05684f3030204440c292e70ea2201407a808f011513ce08a8180815b09640b983a1265205bc0b98171015a13c60b8816f04834d34578411992ee290c06a893e815b096400d86390c8e58ec26387bb2c0a48c4120409b934201544b4408b989201545b540819afa2ed40048d8a80c72b6c02a8a6c80c3020403080630e9e1f74040806100c61d3c7ea933d2c16026c0308081011e47d4088809502aa3574045807f23de053c2da80630bfa02b46fd86110bd21ed43dc873326d502b630880ad20a62b52056c611015a1ee46fd85e8815b3f147e48fc30622391c653409b8b6a582c040806100c6023c04a808b00fe1f2c2fe933d0c2206040bf81730742026ca1996c50c7606b40d586491aba0a6c0a986e90a3202b4b5b87bd0595026e0b9816d0e9e022c03f86112c2e1eec04d90e902a65af43de90fd1bfa2aac4b6409b9356277c19f8dfc80c702549f840618102582c3e585b50bfa018c0309639022e5be4b9e94cb030205fca90864d02e647bc1d0831b02320a6ca1a8239056e0aec073406180c6020499e85012c161f2c2da93b101360184290969f14f24e340648ceb19ba33dc68a8d01092a111c6d686db0842241c59a40c9a7f203547238a23067e1d7c5ca8b8d0a92151c2a2937080df19b45434061813602043a7806303d24cf409e86150a5a13840308f4d0a9a3c5474480a50056013403787ed0fde1ffc3fc80c9017202ec12c80090dde2b6c36f911a89df4f845ca40e7a97e5daa030c74f1faa4cf404d80630a5a0184345866d0cde039c04085b52c16018c04d933d0a5a13cc53d8dfb09e213bc39f85fd00960454a628aad0f69012e02594328d1702042da806301364cf429684f314f637ec278873f0c2210ec356868b025a2ab40ad94330452012a556c12d155a4ada030c09b00c64cf429684f3010216d47e9938d14f613c439f85fd1f9e1c2c7e886ef115e01840df829502fe061407394c480c308e40308aad256e012c9f44a7b8e9e1f767ea87bbaca2277a04dd66d0e9e026a031c0812c161f2c2da85fd267a1844291873f0f7605b49f6812b033206040dc87bd0f72058408a81112d7a37ec03187dc94f31d3c7ea4a23970215845ca8b93228a2e323ddd60b2baa1c163e58475952606de0db8a64864b0e9c53d409b8a9a3f52040d60b01361ad42da80810f964e1408b874f1faa4e347e786b51cf2301c66e86a11f9d026e2da960b0f9602049c281170e9e3f542da80812c161f2c9c281172cda1532040c5fd1c3204240c085b5267a026c046808108ea59b4b05914d0f9617840b8816f139e1c141ac83248e0b184451143259f1e29d20dbc0551541026e99e809b01de06dc7a642c380120c0a04dce19021205fc1c685fd030205b40b292f5267a582c8a687cb1f9e1adc0db8f4d00ae02b404d84f3241201047c282c30f920d64a5e42c39e9a0e8c16196671f3607c453c41b79c3204242fe818102e605fcb0587cb0e0a4ce499e914d1f9e4fc41d0874f04b23f549c6870b28123f441ac828d052a0c947d68f85036e3e6a382d60b1c32042497a933d229a1eec2fe81810bc216d430887c927e21d3c7ea938d2812054c383870528091eee06187ba9c3338647b893f18bfa4cf42da81172df25cf491b96b318521cac28c93f09ee33dc43a78fd5271a386499e914d02aa50267e78fc50eee301c9fdc6a119b9386699e960b0f9616d423a847b27161d3c70c8fd50bc218449fc8f71029e05540bd94089c3316d499e84751c32582c2fe8181029e4feaa04c3e70f7a16529fdc6111bf61ed42ca85e30f771ef43b687bb27f5386699e960b0b6a17f402b80ef1c3211d428e80ad0302053ca0480eb016237ec3da5409829e0f7c8e34e1980ae38647b840ad815a05b40755407a80e3e12820c26d20810c8e3198322a80f3eb41328ec0a80b4fcc2ca53fb8f920b4c3478de48a9b2a842a68a9aa7f35b0466653f388ea017422a53f18bfa16d49c596392e7a48dcb2e864d23fe4f9e0969432a7c31d045c6538da71a343a8fac111022a055404a807f1aba009c8fa84a30a5943b687691b2a7bb089491448cd919a1a9a3d5c1550f554dde1478a5e8f5700fc11680ed2f1d13b637e84ed28e115d60a692cf26ee15d43d553d18eb61de2645c6e10db6322a626c5fb18991876289861ca017402c48653cd878e101a899c5a10a1e44a487fd1e723b543ae1738410a1bf437c87f83f707ea43aa87fd0df22660ffc87f50df88020fe420190dea78b168ca25474598820fba318c6310e894f06a218650a76b164c83a965f0f914cee2f885a518824cea9d8c3df27d94cf62da942291eb168ca1d966a91df217447a88ef259e15a499e53a9826e471a978c3c727d947b6096808123d9051e0918345028d4afe19e92bea50f4a1c9d252c18eb60d2c960455da46e1572582c50523b64b2c45a43e7960a4bc41f38fe6a7470eec12b5399896e118c212524584b21bb23f1c54924aa49143a247298e5204043f1527d8b0a0ca4033436f9f6a3fdc1b1836f1f653ed61b183691f69019e03381e700ca1652823d04724fa0a041358ed8a71f120c35a42fd8e520bf29c4c0a90c56032c400883ca70707440028246a6770cf494152dd867a55fa96dc0fd01f606140bf808900fa531222ec5252a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47e235bc12b23f2045408894b08d571a243a7914e8d17582c02587ce8c5f05ac63645e3a62a1f2c854840e80c7018cb7c45478c064a822a2d49902c113ce301816d29520602278c6d3114e5aca23bc6032dc911d63018af709b911a6563886e8877165423b8160886f06c40d6832c870f1964945432f82f21e4c1eb8386864b1a1436093828643490491392190c5e20e2149ceaf236211948ca42878062394a118c6690dd104661ef80e90f92178c2f384ff0b220682073c5f50e824d2206fd4b1057a56da064d21b0d92235412b40ad8a5e156c298408b87220e5463b404b809602b4550406187223452025c0c901be01840b680632df213bc0254063a67a148c2da874f0436045c045864d2e79012e2da80630192582c99e85fd0f96012c05680df0a46039c030816d051e179c118817b0742046481482e50d6d08c60bf8115050e1ad439a8230851f2e541c88b82850f480c8b64061ac164cf42fe87cb009602b406f818100c6032429180e700c20a1a118d393045e08c40b0858d09465262143c1170e9e4ec419082f90d6a1adc12c8185051e0a4c14384ef1e7642248d590cf006a02fe35f80a7017e48bc1234321a762045c084969d1445039e0b993c306425a749ed80e7030103960d881af0715037e064806127622e22064c05500c50186025960b0f96018408b85b5095a4e2c2fe933d2df219dc64a9385030203940bf4061ac161854004806300964cf43e585fd01921474030874f01be1ad49d893e10d6e40a216bcb8708422e32116c53f0615037e256850127620b94b4e84372d0a0cfc06f80e78212288a06fc2e50dde1c1c9d8811901be08b4a5f80e7270213fc2f185e50f92060c1ea83a081cf1c1c15880e681bf480c8a040618192582c30a80090b6a17f44f1806117290326b05933d0f96018c05686150012032406f84ad0a5a0c3cb5581092762288a06fd3b101be18540a8c0091721037e30a800901be4ec45c640df8c2a002406f93b11729037e9d887412c161f2c0258063015a12b499e852d0c2a00245c0953d06422d8c5c1832f0e71032630a8009025604bc5c0812b0c2a00245c8812b0c2a00245c6875f067e04ac0048b950be6167419240ad80c6012c16a933d0a02582c3e585b501e203ccaea966d0a420a6c06f811f025e02b40a880d505ae10dc19f875f019110de5ce8b99174a2e843a09358819303540648bc117b22a345f340c981aa03245ee8bbf0db629da064c0d50b3a17cc0648bc5064b1b6c3a0955b133a56e2064c0c926b10b5e5dd8bc917962f345cd85a70d3a111c30385350ee905462da960b0f9602b42fe933d0a02012c03180f32baa59b429080f10536037c67581510672056c08484371a1d0546097812d05aa0c94084811502a210f43a7843b05ae367c6e6938d084244e221dca4d1b4a292c6e991ef23be06141c68886864b0b540c0817f02ca05cc1c683250876371c6d28dd317d6350424a859b0842111c2f983ab07d6217442f8861029a22149d782fb097e1c2c234443b85aa13c421d8bdb1a6a11d46b144f197aa34bc6ad847587562d9c47f443b8a6a17dc3038495087622a423a878b175911d624a85350bee1b6ca6d8d530b36108422382ed254e1a8460e443b8bee1b6c4418903097e23fc2108d52864b370c6ed8be51b9a35bc19284950bee14d4a6d930881bf5a840ae810901be343c675843785ae371c6d28dd3088e166c2f9940f23bd0b5e66e86db1a0217dca96849519ed037e06a8b9117122e5416a86db01be237439282ed0d6d037e8f489011719018e025933d2c161f2c06f80f100c60a6e09591f880c7018c66641198d6a08bc118815a81cb05cc17283a0811716d404540dfac161f2c54940b7825e1daa045d38b022e4fc421b93e702b9020666680811985012e025960b0f964ec423a408180122e12030c61102da4fb4095819901be1ef407296bd256e0602025c04b00c2582c3e585b50bfa4cf430a95d51362022c04095d52cda4cf4290850100c635fc6c68d7b1b0a1b6c2fb8495088e02b46c4859b08424a9c3898910815b59b4aea85fd0b6a045c9ed93f102fe05cc9c282d70741018e06a8b848097018c025863b035606bc32480ad2baa1ba414d8992815b012c4a1805527622482025d3b100961c14b05409b80aa299a037c97900aa2912025c0632c161f2c2da85fd267a5754b3685210116012c05696e5013601bc4bc80d5148901be03c933d01de0214047960b0b6a1844b4a84f1029e4adc12780b70bba01bc308876d07b610ea04dc0f50232034c067969d270a585c95b404b8b6a17f4b0587cb00c2018c99e808b0096026cb6b808f13ca03d406793e9256e13cca3d817e809716d4b0587cb0c22012cb4e876d2c2e0f6c21d80f50d564e1221dc12f0bfa5b9499e85212cda16d404280ef00f25a54278811102aa4adc74d824f25ca177405b404b80c20b742da85fd2c161f2c99e808b0c22012c047808501de01e44c284f12866053c95b824f016e1774037cc75059e1efc165404b8b6a03d406980cf00964e144c292b6809717f4b3695d50b6a0b5c02593e912da03544ef404bacda57540098115037e012c21d88af00dd0b5eb7c96b306365484a1a8a8682332e4407a80c301aa36c46b78dc31b3e34ec9a78495088e51bc59a40ad992201545be408b8c2205b49f6934b0f72) (ReplayFast.packedGroup 6 0x1a0c0e748399072218256dc34502461d7c1d693b324d52b56223850b0dfa571ca2f4aad83da4392555cc910012320a546c1230ebe4e74a09944c950f14d42b64a8587be55e253dc351299d036606c91f894c70fe4ad048a99152298a53bc5070db61e1485986fd0aea240a454c8a9150922ae4558d449287250c62c4a5b8b3a1d0452d4a5f856a0acc83a4943acda29fa466c34b18c922c61e3907491530024545488786365692434d24725c901de2cd84210a06111c03b46ff8bea1bfa423ce811cf607ac736438780620e1a3fad09b0406424a37fc59b0a9d19fe29284da884b011c21e4329878e4c820efc06d18fd074e194832b03bd069e41b8d388203069c0e9826d1d7604040e9826d10e63b2218fc141005a01ca080c1d304da069c75d810103a609b476681d304da1b5412c93dd110d092e2d892ea8203069c0e9826d1d760404232831f03a609b41308ec126ee3932080c1d304da098476081d3063e10943fa865f04da1afc36a8259020207049bb81c31da6002c0228e4d0c663ae44e188692482489c45888c31d7a0aac15782ad03ce3b1c7688eb328ea1c2c33f86ff01523b5412584030752496a3fac1d304da069c75d46a583fa1fd2212c1d304da069c21280311d761a9413682231c991a9613682611d8110960e9826d04c23b04212868303a609b445481a7084a1a0c33f88cc884b074c13682611d82211c0e9826d1152069c21288471e960ab47c0442583d210940e9826d04c2069c90c86a5119e1fcc4a18ebd04263aea4a1c1e903a609840d38f851f36085cafa8e5e8d4b07a432f86a50e163b0445488cd9f020abc7c948a984263af2212c65f105e109441a484783d21fd40e9826d04c2069c7268ec104463aea3fac68308ca00c432f905b11861b7c919431f8daa250a0e9c7f51f6222a47db81d3034e3e0c36a825902020c7c11088ae863f3efc32f84570382070c005804500823afc319866f1ede397425e8fbb0a92270c43488471f7e23340fe8f9903ce0c3c18f8e091f5d23365fe855b18011fd645481d3034e3e0c12c83390fea07040e18045008219bc7b78e5d20963eec108814115dd1fd60d38f830daa04040d38f830fea3ecc13b8fad044a3eec7df879b0eee34523fac1e911523edc32f81a71f061b5412c87f502024f749bb82131f7e3eec72e8777119a3afa4e1c03b24a922a60d38f8310e709648f841d3834e3e0c12c81d323e23eda0e9c6d5034e3e0c0e987f510e608841128fbb1cba11947d881011f7e1ddc66e48738fea069c7c1825910e64f747dd4873834e3e0c12c8c2503a639740d38f8304b248747db84651ede3afc25e81c1106e3efc2a48cd719a617fc2de47f58daa22ba0e9c6d503a622ba3ecc2590cab01040e041d3834e3e0c0e4c25914bd069e133827f1d7d040612c88372b4e56940f480290092010453d88a914ee4f7410982210caa3ef47ba901513864094bc08fa7034e029c20a8683009e01cc3f692410fb2074c080830f03923f8a32ac26d1ede3edc7dd8fb11f32119432a8141009e21cc3fa807294f707a412c8eb9110e3b3c7648e4d27ba084c110865f1d9a3af476184650d06013c0a08a7980e61fbc3fa842590d6216c21286df0d49250e4a18ec51d7e09ac7674a779cca09b472e4a6d80825862521cf1d24220602511ca231f0609ec7d94a2384d209947c448cd9f7a3eec7db8f990caa119434188cc938740944dbc465202925de7dd82691ff925a681794af2049250e4a18fbd04d23ffa4a1c28104da3eca49fd037124340ac3bb8ff4920f241c75f825b1d75241e138825f1f05235612e8ebe915f221c454c8a904f209b47d648a99f7a097c7e848879d823b3c1308ebe90731d7c89241df83be4b923eec1231bf11dd61d791488ed705fc97a84010f851ade1a593b28d2f51740c045bd80921a5a19ac3510eda0cd2279c2f7011e03d206ec12b23f21dac06e8115022213cc4e989d1296113ce9d884f301ba044408a812b23f227ac4f494b089e71dd42de87dd0a0213cc41c86b72c3a24ba41cc12b23f2035c49646b78d6e03723eec0dd022e044408a812b23f220e406e8111022a04ac8fc93ed2a1e22d496783a326460f4c9b187dd274a26ba3eec5ed0b321ea43ee94b10f1a26b23bac0dd022204543ba812b110e47e22dec0dd022204543ba812b23f216f4443c9c5138652c22dec50901ba045c0888115025647e42de950f107327344e494b08b7b4fb409591f901ba045408893b1018622d40a695d30b7a172428485a107464c8c3ee93632b0227aa3eed32329624d8cac089e881bb4bc406e44f3937626dc2828cd309e62a522f5c5ed0be2340a06ec7750ed604ac8fc80c327da0e8c2f58cc5199233344d889b310721f7406e8cc08fbb168c28487dd2ba6053444988b5122e18642df9454907317ac9d88cd08bd71dd43b5812b23f2030c9f683a302da4ec499183d301ae5aac55285eb15422a6454a85090fba574c44989172cd62a423eec5a30eb617242de890e8bd7342466c8ca30eb60cfc0c085a70bd6180c3008ce71a165a0467e47bf82561c123dec33f2505037609591f92646037407192b72d551ed62ce87410eb64f523bac12b01d247e23b5d3430d151cfe8e883d70f264ed22e6d59d0b9911be2fd851909ad04fe2378109028605143bb813e8e6701040ad470581ae)) (q (ReplayFast.packedGroup 6 0x6a4162806f043a137c21a421d8352042c04b89c50c8218e41b5850d043a4c6481588b50d5a485c2b9949b1296151c498421d938a143403786470c7210d46e386e92056593c81190310906268cb1c839f043910d639a902a86d70b140d480970c820024513893d2c9a371c21a41a9858a025c26381a900120daa0d4c9c500de025c16284c709be143434f9319116a22dc90b92b1293606a44c389f7240e24c407f8753132d06a64e2810b098e191c32085470e1206a481a454780de10643258639078a1db43e185d50bce06043a689572259137e1f084af1452371c4a044c780de131c34a864b0c721d3449f44c781fe126e24d869d0d46263224dca1b0d3e2622224ca310e82291a1e5c741143d0b1603782c38a7227143238641098e1eec81b87cb0e1240cc0d4c9d70dfa27aa085c09700de10643208639271624bc22c83550d5e5abc263810b0c2a16d498b87bb058640a2085c419271601bc497845906a20ce44e289d30f7627342f689d713561434433409780de0d8429e80970c1a17f40859307122d042e03780970a722714323864b0c8218e44bc897312fe1d2c3a0810b12de1cd434e91b30f961c244c086fd235d042e9e4810a812f25b403783c303520b1422483cb2c72025c02886cd071a1eec4d589d312a6279c3af83451351025e31c86410d5e01bc224849b07964c141628361004a192c1e1830d07c21064009801b09be025cae5853109aa2aec2a3917b2332449c1b189a3073e45822a3c303225e263a26fd65900dd126e32386390dd2151c375444980de0f0c224835d0c82112431c86af058a192c3e696390e9624fa224c449058a58e2224c06f0f9a01441e38f0a858b232c03741a9a5e201ba085c97112f2191c32586390a7225fc3a586e912e61d04bc5406f8352042cb18806f138a191c32082c50892126c4ba92ed0e1229043ea8b9c8937590c9968922889300241b59643279224ea1b5c93d1b8e289a0d4c10b00de06a44f89643126106a64d9806f2c62042c16281a910be4ac41b5893d2792356c4a4436bac86371c51388ff147d0b164a09643147106a63de892f2c8628fa085d63100de26cc4e285a311ea06a44bd810b0b6e0b1430f88b51246485ca4d8930821725ec2d1810b0c3d06a647a96310b4626cc03789c501aa371c4b0810b26325d842868a288217115c0858dcd12b5042e45b92b1082617b426f896513ee0d2c2f685351182219445c9313116622d442785a30c0e1d7c1d2939d0246513496e88a325ae0fc40d48319041e11241b5849b0215256e4f7895b267628d2510d1db2a1e28924b0c0dd12d923d64b088f492f714344a048f591ea25224b0c9c5136601bcb188dc712c2035447a897b25da25fa47ad631136601bc02a85f107221e2c20c929311ea1cdc3a0895712e64bb451b497ba64626024b0d3250a0a2702162c61302564fb41ef82c492af16bc3ae45378e8214da48fc3a51af922ae4ba83fd8012289a037c9df0c9618e403789b30fae22ac3a5873507fa39f451f9641145d0ff6325863900de27144d987d711560ff43a58735123e287c34e87bb2365247e4e289b300de22ac1fe850d1b2a17c430c88b725621eec97043fd9436291451c8a4714621424a87874107fa22da455c9d7138a22ac51d8a1d149a1434a4e878b072217c445b92b111fe1e8c51586d50bfe58d2455c601115658ec4a948ab8c020d2c4e9881d137515b6091856c91271e2c3038495115501be30683610a7a17f40378893122f05b4a41489380de18544d9889312f22914524966b001224645149291290a257caea8940912701bc4d989c5123e2874527897b1b62245c48c889325224a8ca428a2b12c257544a2491f8c8e190403787090e6a271448f896f1302142c34e86fd2d1a466c4b885271245247e4d986470c8201bc3848735123e03544e2869d204e1bf44a5491f8c2a00245108a132cd62464948948512ae575449c406f937626cc4e28447123e2a1c29c806f0a163824b228d6d01aa1a744bf8973255225c26b6c607149a25ec5198a2b0f1617dc47f816b1ad938262fe8419083a191c31c96370dd12a1e2fe933101ae386248fc9c5088e012c3038e09264614e41ef91c7023e247c4a28941153624c434e8a869c3347e483a85850f72558a704c04b123e25144a4823b124537f612f8ed49bf718e4009923118ea26526fcc5ff2c7537362d796388df71d0450546f9ac1e569cb2445398b5a58e229bc7a125624eda063cff71f6a3f72062c6db242e17c43c5850d0c0e05ac0c680c5018e4b2c69e92ef0a6e14e472086f90df600dca0b4dc788321074301961e9b870f24b8c4c1d983a4174824825f1dc50fae177963c86770cec16e83ea9b630ea46c5c78d0dfa1eba6bec16b2a19356e4a088ff1275135620c841d0c06135269dc7930c1a17f40b987509a730d2c3ad8b1c9a6b2c743a088f307fb4ac41fe4c9580da3a92648c22b260531d6b12904698931404b0e8a14983b30741388265215d3076788825b1dfd2f561cd8380979b48f49794bcb888e10844884bc1844e5d524bbc9771d9915462cd869d0aa12eb67868edf04b63bea212c42503012e963c6945525a226925d0ca530ad250b25cec6fd20692e6e2d295c09733035c9eb95d705de0b2c169817727fd2d9e34f850d20852cd637e857495e30cf419f8b02839f) (q (ReplayFast.packedGroup 6 0xf1419a8e0292b30d3ca814955869e38d24a5d185226210048a941cb82d6072a087c34f021d25068f3879c927f19b433592ea866b0d4419a82af081d24de2c1950a926304bc94e491d86962c623aac52117151ca63aa86ee834304dc06b81a0805b00b4394422d8a8208b248bc2791c71241e1a58af115f507de0fb95e090ff07dc43f95e091eb08dc30f8bf08ccb19940de420d841a57ca2e8c5e10ba20612477c229038d23b60218d788c8b119432248cb98ca1d0462f48bd852e2fc2458c57d2ad5136e30184da900320cc40080ca9147097479448919122228c77b826b1e1d228e140826d2159224678990b104d243ca407c80f2c36097c85c4871901e439a433c86704e209e412f904e90cf219c775825b1e09219e13082731db12166916889f25d50d1e1a38c06908f14ecba2482ba14e46cc0fe8eb08feb180c47347e58fca3ccc8c484bb23251f963f291a309723d0a3f2c4b7097a3cda3f1c8b326264eaa3decae300122c5a0e6c1cd246a09121bfc6c12bc648d4123437d86fe0df23a9cbad0ea6416412f90448ea709c413290aa8ddb241ca0343338e820cca213c465084d1b8e1d788ee8cc3164c93e46458062416a22cc51108b1051e2d58146866b04bc19a463d8cbe4e6222ecdc708b9184e14588ec8acb1b0c979428780d60a1a29ec663138514beb23806e89eb177427a44ed80822f02146c28d1821128605a856489334eec03744378b3212620f2c43703c912762d484a088b3167442c43fd8b3a36fa1e8c79307a10fd62ce88bc86d7181c69e43638a0e5a321a0c53d29050c5e2f9952c861b16949c341f39836351a095c12b27ee03420aec6030c02110a0acd06903fa40ea086c27304f23aea046cb1516362c6458b8b0b161e111c276403988b20e7c0f484df073e04341fa850507fe095c36782d301d21b24322863d0c6a2e640718657080211640d7808d00723e04852909904e60daa01cc40100520ffc0f48f9703de07ac7e886611e2e3de4745827f0086027c01c910708ae20a425e8870811b004c00583f507fe07a4309812b27d60ff404685e1118a11540ac815c821b0e7c08683c7173104363718459021a187c0f4839f26be0fe428280e304ae18d431e86c907fa07cc7c08f9b03fe3e720f9c30d1f0a07cc7c3430d8052187c0f481ef03d607b442390e71e1a010c04f866104fe438422b8485037a438ca74410d8dc6127422c839f2436100c1fb82a92b6e141412b8b99054e1914364947526ae56c418697031f5614bc376810d06820d8c7f483171fb10d8e297836286830d041b1c36319491bb689f81ed1f191b8e22c81e9073e137a24ec60309391b3633187e28c3f1b3430f92fb03e607ec82f46cd8d9a1fd40ff8207212d1b3681d9039041a40f230fc1eb03e22ab2071c1af2b6e1414b02801b01c612422a3c6130bd2162c0cd410d821a2972282c1af001a0084057849089bf070c0e08635001a095a22cc39f24360f1c45880af0cae137c28282a701fe116420745058c2605b48e385fd0b1617a226fc39f116202bc12b86c9054e0b0431e86350d5e3014263d3a10937126c38787132049126e7e8870b1f9d11668e387cd0b2655621fec12b011a1aca0aec15f0b2a10041a884c10ee102362db808d02b90f2e3ff87f686d70f847d48f9b1eda3af47c08fa700721aec38786611056208c3f288450dc60b8425684bd040608047d08fa5227a396a1b1d03520461c3481842c38c6e4f4a08cd1d10b264bfa04bc707023101de06a8055126d01be26f806f026601bc0b99631138a107429e82c300ee1804b1c857f0b5e17a450a879313ce168c2f88619116a053496784c713d501de03b806f0736004c012809685870b0c1b183fd2c6101de161806f2c62271461b850506d6116402896af2ca20f2c51f8a2f144e262c50c85f70d4601da1e5c06f186e58c4161836b08b20144b578d952ca20ce42828c49144222e4459849b0ef50dae282806f186e0b0c1cd9631138a252449e8a9b07960daa282c13300dd137e26f963106c6035449b44df86c60154b1844c793762b544eb44838b66558a185d1b90616465221ac891122a2b52209c75f0246228a1e9c57717e10f2e282893a86d74d44a0c436392da01bc1e99579125d0c2e2a48f7e858b0f2c50b421d8bde514a037c06f135d06a635093908217106420e85270bf6135a062c7930c22107429e817329dd01be0379630812f04740bf406f93ae06a4162810b012e01bc4e2821d06160d8c28685a30832104c32386390f9a1ba41b58121263222d445b92172562526c48e89ed13ee17bc062878b1b050dae0b5895912aa25941d8878b0db62c141e48e3c86c724bc18589c5043a143404b82c50216191c31c9319116a485c1b18959092a17bc4b286e929b61b6c6ff4363938a14340b5806f0832191c31c81212bfe06341d180c306c614ac374836b073e268c10d902f12ae1eea1b5c3612b7e004c32380210c720d3c925972904ae37ea1b1c6470c720d8c37689a320390d8e17a80fa8617271410e850d012e06a4162810b00de24bc98c88b5242e526c45d88e106c2192c0128dc72c9a1cd436a836b0e4a0b54185830d12aa3f84aff836312ba0e7c7fe430b9b8e1cd41b0864b004a10d420083fb1ffa401c18583631fc110d63e6895d078a5cb21b5c69d1375087616289d28353) (ReplayFast.packedGroup 6 0x22f409d82a1040b20c4699413b8dde0f4a02ec1db1a5a26fc3a38d6703b60194095931502760814ab2809d00ba36748ff4205827626fc3a381db00ca04ac3798521262a07662fc8c110d6a16b429d860d24c230a48478d9d0e12081403388c518123014603835317fd04ee4df874703b617e498a852f0de61484280860d02760764608926118525ca41008c17063612ac0b98e1083b326fc0ed8065025616b429d860d013a48343b4874c827726fc3a381db00ca04ac37985210a021a2498a86330c6a19c4384813b03b619c431989bf0e8e019435a86f30a42140498a85ad0a761834b94820106864cac1dc839b06720cac6048c05180e076460543538dfa55841818af3181e0d148a141db83b61bcc29093150bf21d1c4df898d0b5a20c42809729040222241a1c635182e0c6e12b826683b71bcc29093150bf21d1c4df898d0c6618d438485ad10624bac71d804700ca04ac28086890277027402d9729040215dc13383f9073611b2032c9bf05ee03fc6ae852f0e8e15d4032813b047e08f491686f903b60e7c43b413b80ca26fc3a3857502762562100cc5b18c631a4633849718b901964df87470b5a17e407f82f70aea0c6c6b38d5d262a14bc37985210d1214ec306806501de04ec11b82010686522c5319074868721a493c8770840316b42fc831b1ace14ec30686370c7e26349f98d9d0b2a0ca4a45413b937e1d1c2fc80ff05ee3574297922d0df20e7c225818480cb26fc3a385ad0bf203fc17b85750636359c09586f30a4214ec306823f047a48b44ad86f92c921cac4348113073e0194ad0813a825713142d686890de617e498a852f137e1d1c60d812b0aea3044290885906860ce420283511742080468b8d1919de344c36d8352840315d42fc8c110de61404441820103b219846754201972a33b466f8cf924b232a20ecc5ad0bf22164379850104025584a388cd303b22452100cbff19c61b6c1004883980a34446878b9119b6329435187850b4e0edc61d4343937e16b42fc874710b215d41a18c0505de3e3a1a1c9bf0e8e4c542fc86f30a4230442ba85ad10b208143048501068633ac676830319a6338c3ad8785086a1bf4223920a8b87170ca3f4343937e1d1c98a85f90de6148460885750b5a2164102850106863454330c49719ed0d0e4df8747262a17e43798521182215d42d68859040a39e44418cf917fe1b6c8a083430cc1220e2d69561237e337a330ccf9193e1b6c53d908701e65db2102cd1719f6460c68c8cef19c2344c60586db0b4e450484381ff040a584a262c74709890c6e18d947c8657101c462866110d20cac5cf4353840230bc61e977b182a2dc42d3869d088e181c093835284031a7c8888ea10402421a2bac5f90b5a50d449f898c892f1bf43c285f70db612542ba88831206125a61fc3b51b1506a62d4806d035130de25085e890b30c6c42c97552e01306e31d8d2d131904ae09583fb236930462d69521106226325f1c6490c761baa5e0c1af2b560a5c4c948bdab5622f21a3c50f291107ce0f98b17068e33323a8c06f0c1e1d425d6d121212208047584ba98ebe410a5d0c5b102aa15725cfc72b0ee1272e1aa94aa8f8b272c3e24b9d809e1a0cad14b998b02160c3494b2188ca20b227bc41b083a13dc03748a396422e7c5d483b317c5219e65a88671a0122464488e251bda09a470d48919122387413a8de89123097c12e8df084c322441308b9904be228a5ccc261218209d4782426184ee09e41308efc860b0c1419b4b058382010407a4a41960a2902248d4b1092129065209058957704bc6d34a5d94ba2aea5b7c1c1184a27ba433cb8d1a0a236467e410d90ce04347c882711d9d219e7c28cf31d81099e433826696d7168c30c4b698082085c0e04871aeb6203e407887096a7221c975425b84b609c47844af195e241924d9d063194d099e4d9826704fe4102133cedb04ce3bda55dcabb20b92c16b11904504c241aa578d0b504ca3c5a56ad11d04fe3c5a55dd0fb04ce42ba556ceef20ca097c82a4a878c6a18dc9f7825694bb297483d825b218d297613095c8949f08649144a41ac4242aa18bc495062d28de07f823e944b289413982791c9d289673982711ca9288616a906704e609c47a14a17a04a4054230901c942b40c42018fd08de317ec37849f196e22dac5b7966f16d125d6344960b02390dbe0228f1d0c6e492a063c0c706de25d41b28fae8c4f17f431349ef810a056a4f6c75f2d95082e4f682050416417a4f6d0e5040241a24f5c7cf0c4d274ea8489268f67023c17b9361046a19bc11e44f989ee13e437a80c31b361eca4e6c1d9121127160b693ce89cf139c38f4459a8da4dfc38f437786ee11624e1c793071526ce43390612162099478949a98bea1e141a5875b0e824efc58e43ef87de217443189a3a59e4ba45d049978e1a1c547e8437986f230fa483c90715e231c24c7c13707b252ca4c6d649266e38ea3f0c7e10295262e32d82091dc9262613282691c1d20b60fe882c86ff029c0f7826506fd20b6015882c930f04047678fbd04ca3e424c0c66f044a1aba4bfc50d20451b5e03786d70e110a5633a82951095204e2cb92bd0f23372cac885990b3e2d4a3c7c78f0f224b8c409497b8a2a488c40e497586de3f6a4b8c1ad035e0b324b6c1551189258628990ff1a89256eb848e36866b)))) (q (q (ReplayFast.packedGroup 6 0x5e61f087cf177237a4542817889eb05b43c983d70232151c27a907482f337a4976816d071a2c642d585fd0c1a247429d817903020424557491da5da16ac0b6838d27ca24726f4c3e11bd22a8a5a0cb4100122bb2701c3a91c152ee65dc8e111c0538663c981730bf60f5c97687e120ea151c08c835b09920b0415a880e9c232a8c98b852701ee160c07e8e0f856a459a701cbb90bf60e3470185ad262e383c0b692ed0302042408d8e110b562abe55784ab074a2ada708c963012d383e70185ad262e0e34704cb19156e1a645384e03977217ec1c68e0302da4bb49e481811672042448ec3e106b61d3c48e8ff31c8e2c6425583a32af21532701c38d163232f434c8b9497730f843e74815902a2ee2199c0d5182a2ebc5d98bb10f0a0cca6ffd32d155d0cce19985d29bf72e540048cec9be317dc6724ded8d76405a6f4c0d51729373e3a7854d1fe537362ce87410bea19826e5c34b14e22b8409092b4879f0f3c96f47e18bfa471c2c286228ba717d485144fd8b560d2c09087e089f713f427d85810ba6188a6e3c5f50e821674940402f805e082423395fb07b11ace22b86b29afb35f46e344278062109a6e3d1611d2a11948ab46459de23c9c72886451e4536fe020924a82eb04c40ba445f835e0af422f4db3802a54ba20dd72f2ca600fc20d4db18022008c08e49899bee26246f74da7a0e63c9c13290be9b3b288c76245938e565c22034c59300d1365602c91fc9b17013c9a24d838bae52ea47cc60311f1082e325841d09f2082a6becd7d22b2119c7494d7d88c2118c74b4d79984a05fa075c27f1e4103068b1907104fe3c9205ed43123f1000e05e80030181017e05780eb00be492220dc16f0239017e02f80ea864b489c192427384e645a2105c41b041510fe22b843e8d6309943584d758d62552c91d46b1806a495a0e8c00103a1121624286b09adb05549974d5d805e57bc1ec4d5b88f248b26a5d25124f657d2536c675052229b2400c0a51a95014e05281f700a62002358c68704561ac255ccab90a265bf257bc5d315ed35360aa817e9a97118425c86592bb5351e12c86ee95732b2c28a8ab8917f22fc3fb4b3b964a2e4a597d6e119b92b965978ae4917f489c45f4b3181ae0f7cad842f984b20be2564c51115912cbe5978b3a964f2cc40048b269a7b1d04b714cf391fe54c40504c8b95b62f7a624c5f72165310691795e897db1b743708db295b72b6c5f64c3d8c6e48aa368c6d10f3114de3ad87850a6d30ee7df8fd504be3b4a617c505184d305e12c84dd243622ba5d3cd4d01aa2e9a60acd8d01aa2ee2607c1011ffd2fce1388f8891073ffc4418f8897df0ed41e0900e97d320c44ac41f583ea40fa5e3c655038201140ad484984b22122443c5b123e2221c1254333a78e0cca5e0d0771e56099486148498aee56ac418884886ef0ddc8ef4ba18db6330a304c7850f1635d20edc75b0dfa182422381da8c131d6c304869d086a111c8e748bd878e2bac07495ba8ad315a445e890295b72fbc5f48bd115a62f1a53bd721197923f612f8ec4840b1bf4102483994d21af453847eb8eb616ac56d83ad0fba4b7448a87eb0f6223f438996ca8fd3048c41c477d87da1fa43be46cd8bee29da01dc03b0d992b462778b92951b0f840f9498b83562f02213c659084d0f4e1e283d287171e4c1c543d9805e262a0d0c3d9034118f6018863c89eb176427a45a78b562a3209fc5a7027d10ee2db843a886f17b421b4a5b8bea296a183c13d060d24c64988ad0882716ac20940df835e037a2f1c04b0bc52e7e4e68d4496e301545324b2586962b8a559c3e106b62acc7f34af3867e2e02354c93f0d51206e657823b170d1be68f886f88e7f206c54f417982f21cfa0b1c163187d1e3e20d841d041513063c784c094fb352cb684a6385e603d244ac5a10c35172638f889511ba1724986435386a6322c63347958f2a4f024dfccf919da500466f495b8b5212aa4acd23d0dd522f6967942c900b01bc402488384fe3b12434cd0d274a328a3b0c12d00f2058235dc2d71711080619e820086774a1c19d4661aaea153a0cfc6df0dba36d204bc3df012e56dc0378490812f0f7c04b80e90b26067a32ec7d70f8d0e2e1eb8179071518c61d292d68b874acc52944f98e0e01bc97144eb8ad62c92262d2750bce06e20d4c50b035112ae19e93ad25b9125e2858bd288db04b40b043d386a24a121bac71920350d4e64586df1b9d0d0e34e8458865b05ac3c683b509f10cae38890f086371a74aa2406587520e44032420b89fe01ba102c50d09d508061d685a507da4afc2df8c4083ff441c2328e8a83b717142e141d98a02410a032c785258217c42d292bb14a64cd445a88b70ec21d8c96792b10f5e42cc32e86bb0c61003e4df85ad0bf21d1c032885905de003a095c12b03b241cc1408ee883b309f413f8f2682573ce4843827b22d101760f88e7a801f26fc2fc80650de614842808689262a1d1c2d6805d246e03d4007812b02761bbc2bb820082770a841028296825717e4200812b182229f2095c6b50dde0ae41338bf117e6082c7438e8d03fe39c2007c5f90b5a017491b80f5001e076c4df80650d6a04ac3798521262a1d1c34488c5027610041fc831b0dde23d4133832b06ea0762195c2c124c211b218dc68907f2100498a8399243e076619681d88277) (q (ReplayFast.packedGroup 6 0x241462b86ef0dea0bec5e589110b9205346c4846511b61be45128720892b30541c683a1174e4dec24a41b988f205442fe85270e4a06e44f54815975e2edc5698bb28f5b01b40a88cca899320546c6447982a21eb20b0c69d205105460718615071a0fe41cd84030f960e7c0b0966d001e1c9460984c912b211e449593a902a1256630a89bd241e4ea44ac49bd8c2a4fb44accc8b001233ba23cc725067218544de93a908f237ec4df94eb12b25dca4dfcae300122c324dec7252cda26f49568b1919524cf49f695ad0a4226fa4dec7252cda18544de9579139a0d1464e80091701273659c8785162217d42e9853712062ba49679403164d26f619c861527da056c4acc1091b9a24fe67280091719132668b8d0f067224fc58b8d150e4a59b41c68c65033e5dcc08480fd01ea140429080c3099124fe392966d071a4cf40ad85010a42042407a80c31a2a13263048dad18ca067c3d18903121a524c4468d9082c31f2c1cd83f901c60ce430a81611542132449593a908f2203a495d6f327da05460a88ce889932a9430a84c9068a2a3c9d4874d952e162e0048a64899318542648b1927da37ea285c0091729132619c8a551b2e056c54d81092cdd11e62da94ce82c30e7c3e5840307360fe407183392792058426493a908f22a844078aa506872a8c3ad8a7f15322a5436e86fd0a160d0a264c0e30736100c3e5839f09922a841a28a8e89930ce40b08a5488f331342e785810b061614a7b91fa82c34f242fe860d0b6a4cf46cb815b02c231340bd81150b1601bc23c921b0992128c2a281ab04ce24aa23cc5e920ae11044ac84dc8683389c8e24135984603545b240e380da038c665893f026a038c036874d150a59b43a38d490bfa183460a82350db6304423c8173073a0d0462b44798e8e08d460a86f30a0259b46a485ad0bfa0e341d08ba71a8a240c0a6849501aa11e224acd7b092a36123a6c1350096038c036874d25da0d6c40d474d80da038c49f874f27f20e3460a89bd046a1b6c3a6839d1ba11d365d38ccd0f161d324dec93f026a038c55541b9837203da3a6d66d01aa2ebc3a68bb2927f038c3d6c06d15251d3634e84319a7a174a1a0c6f906810dee15c88c48683261c700837a846b35fc06a8bb0826b038c3e7411f8a762fa2071c5fd0c1a0fe41cd840308021f2c1cf8235023e05b48e38341026a1d3437c84311c76046c071875318c5047e1fc840308021f2c11a811f07361eb4407cd131a222c545c888e319711eb61fc840308021f2c11a839b0db23fa23a6c74f271a3fca36ccddd1ade0ed45f2457b9a1e344c6888dc719fd10c683a816d1a5a1cb436c96d30162151a11ac431001e047c1cf839b046a15ec36c86f90236038c3a98a7e8af72a842bd8aa4846b0e7c37c86f30b5a14ec1cd85fd0c1a28dc11a893f2c921d34930872d286a30f41bc8457101e250a2bdc7ad0b562994548857b14e91eb658387ad15c510c608f839b1b9e59b4b2c874f08622ce44a589bd197a34645ca8d5519bd252e6828b8d196a355466b44319a2e32ec3d68b92823f0e6c1c685b527da29ec0ad81170e9e047c652938d12962e441d883b71ae1047e1cf811f2792295a08fc5b514f60e6c9f689cd26ca058408f815b022e042499e8501073e27e42188c4d14af304ca758ff093f3338466b966f19bd10c64eb955b086233e24ebcd0503b633c24e6cca720c63fa242fd2b10ba5206e9fc8e4a8f5b0ed47f4460785825732218c607086111e65d78b9f176108d611f823508f21a3490a47a7a7921bba248d5b709211c9629380fc8a073fb438d871d1fe2200c7f7416382c6521227ac2fb093e223a0c7c6dd05b6346c0c785c11e35127e36d92b114fa27e21fac74119c905e636d86dd16f2015464240e59ade35640048baa80db05e41f080e50f9e2aac03641b98f4e4c5a036c3e10d1601b4542813080db06e4542966d0bfa01b447a81b710364b241a58ad30a222e0c5c688ff0b5a2732036c3e10d1659b42fe8173073a53ac3778181021201b45c98b3b170e480c5c48b7307ea144416d8b8d0e4a16b452b406dacda0f8406a8cdd18ca399416d806d1fa20bb46034413acda0f8406a8cdd19d650ac68041b987c21a2cb3685fd1a1e2c5406a834b172205b40dc8de1194a33d43af84130e8e4f7c3d68cfe882705b40dc8ca50ebe048c5b6834b19b6275c4ea83e119d213d428183a1197234d40c08cff02125b4c0668a63180a39e4036849c836f32c411d8b8881cb2a7c1f0868b0f9e17f407281b702da06e442f93c9093e29541f0835b25be2a845488a95151e2a649b483a50c0e111c478841307be38c242fc3e102f21a2c54f80e5036e05b43e781b925be0e345488a97151e217c94148f599d61d465c98cf3197503961f0868b0f9e05cc0db81b925be0392098cae300aa2c5a072c16d03720d6c2fe839d0f2613d408c91d107ae1d4407285472792386409a81312b9a128c16382b5004e060402282350d6a23d24fcc885256227e2555d3170a4e03dc07e87a78f4e160c7074495892a111c6c7437b86f630da42fd37510bd14665558b7c893f127c28c8c4d0b9e27ac3db88b098931b6c624477381ae1dca4e1c3d5138536466c88dbd23be36a20bcc17907c21a2a5dcc25907412abe5708ab70f1a4afc6ff417982f2345227dc0db0a4213ea48ec0d51721) (ReplayFast.packedGroup 6 0x153402c4307860e0e341df838d017a2a6c55089a915490efe6e58ade860f0064ab185ad1536165c0b685fb071a0c1c1df85f50a9a2a940c081090cc10efe1c68aae86872b0c56080e715890c1e00c95630b0a05b40cd85ad258a0f3c2a6835b0d5505ee00c956302da16149cd417987b613020a1d0a90682453a05ec0190d1102869ae874f271a01661ad92df229d006600c80590142042c00c8059170a02f4050410b81aa3332072c5f51be1028600c8059152501b629091868033006402c868b068604c200cc343060e0efc00c966d0bfa0164036860d071a1f3c05080e5021616b46a48c110de615742ba850101e605ec263849b0f6e211c25088af11ea0e7463f8c8709ea3212085c0e501420efc1a18307003259b4036944911ea0e745c986ef02f2104a072c0a100b20efc3e78343060e0064b3685fd00da01ac306838d01aa0d2c072853b0b5a352460886f30aba15d428080f3021205ec263849b02861edc404880b0bd2053424f84931776598c5e440e58e9e51242778dec814301641df87cf06860c1c09e80192cda01b403593170a4e042c3a385850b2e03943a78109007e05ecabe8c21085a0f441ce8b93024205144049217014232ea1e8c13d071a0e841e88ba306b64b7c281937c885b59b406a834b09de4a6c8108497177d03969ef80e50bca002c3fa4343803202f654280bc860f343c1c6806d003201643e7891d2cda17f40b68343060e4bb41d18d9f194a16a49f284aa877f3454036805900320e3406a8b95060f0d2c2fe806b02da0d0c1d183ed10c24c4c9f28142803302f40258a5515420e34183801906631a64548401980322992183c38d00da01ac00c8a9f073a299427e82db14fd0bee5a08b5c803301b42fe80bd009600642d9862308f64f24976838d25be2954551873f15422a5c5478a5b0b5617dc3af8a9b164656e211accef172e002468b41db89d6240a0dcc0551a2d05465a88bdf060e3752072d3df0bca0efc00887f481c7093cb5a40bd80b21f3a05bc8710ea500660b6801900361a5a00cc16d0d2e36cc005801900ae02f204ac5ab06961af469a890d0af253e2043c8151761016602c8d1100b20e6c3e583f900da0e3457a8095010e003c1a1938d1a1e344cb36800f167233fc30a85d312062434967888d02a20394a018b90810f025402c87cb07360e7c200840300da0e3468780b70bfa183404340b7901e0f0cb79857a812b01643e58d130802018c3a78059271a0fe49f687cb07362bd41c68095016e35845ec83b5201902de6e685d30212240cb3492cf194a56b4a2a40958802018c3a78059271a0fe49f6839b0f961b6480640598f96016468c8059073e1f2c1c680b7012a038cb36800f1672528c3a78c690dba1e7c486888d1a0a0cc40a8c5fd0a4e17d4480854b0212107c90940e380b21f2c5524095816e01641cf839b0f961004036806b071a4cf4280806329461d3c07180950dba59b4047879f02a245344929028812b4cf428080b700b20e7c1cd87cb080601b4035838d29461d3c07186dd0f3e06e404a93c90caa304c846911b04e23d020dcca9b02a324248bf8ce081c7250c63d8c8f22fe1e2c48485d2816f01643e58d16810f16b437c82fb0f4e0542031c0631b0d01661cd840307f201b430a80590686021c05b80e31bf606e4293842c83732c6465e8b950242500c0b583b51b35038e1cf808718ce01b402c84010806023caea8b6f1826043205bcd15010f01b41fc80590686003c3a7839f080618541c681b9010e304c11a893e810f0e341cd8059001e01b41fc8343037202dcb3687cb0a5e10042018527262e03ec02b80e316722c444e4894b068a0d341df8ca118024f7c64980872af9038e06d80e2837302dc03683f900b20d0c007966d073e0e6c1c68c650dba06e460994491b5a42cc481814d03b50d0e83a80ef0fc1076e36e81db19ca36646b18bdb0a224a8c1da8dbd0a4245f20edcceb172632ec2548cdc8373003c1cd840307f20e3429387e101f6030c68085f52166240c90b8b17172632ec09083b52ebd02de02c800f2cda0e7c1cd840108060fe40368615071a023c2da933d2baa4fb45b785010a42304c05b80e319ca00240ed40b7821a319202ccaa3073e0e6c3e5840108060fe4036838d016e2a841a180592792304c17d8a9a80b317f43068059037232d45c688e316210d0e3c285430ba61d3c4818235259e1bbca3093c90dea173c1a142fb8bfa183429d85ad0de61be40a8845708f6250cb2492610e5a0de413341b98b5a1be40a840598bfa05b48e380590d2d02de1cf839b071a02dc0dc8c131b0e1d3c54d82358f0a16742fa87410ba614dc481869d259e250ca3086dd0e26446a0dcd33d0a024fb42da93c9189a018c07181b883b72f4c0ed8bbe8373275c66b40b7873e0e6c05b8c131b0e31949f6839b0dba06e453783b5156906e63a7854d230102de9f680b700c62a6a05bc5b5189a4f242fa8c65156a26d448192cf14de4e941da8c3f285a34bc3ab8abb016d054691b853b013e0264a4880590d51038e2fa87850b3a174c29b89030d3a4b3ca348bbd2806353a036c7ad037211e4b36815101c601b430a868b0f9e0d049768235170a12c466e851105f63524290874f27f2408217dc68b06824bb411a966d0c2a2e142588cdd0a2230542fb8ba1071a36142238495073a))) (q (ReplayFast.packedGroup 6 0x5fc3f386b5192a2a52180c4c9076e0c0404a839f07320ce456c8a710c02448c55b8add02424fd4300881d0c0225244a38ac315c254dc308876d23ae226468e88d289930edc04a835114c10ede1fd8339073e0eda1fdc09506a22952180caa3012a0ce41cf8301076f2a74532935116650c061a7835106720c041a88b1286032c545778b110d3e1d0418091c886bb2faca398dde812b03fc04a835c84830dec07a41578c06149496d4155a3d223cc3974095873e4f2c04a4129a3a647ba04ac355073e0ce404a83b705ea5cbc994812913160424088815702aa44d407a80af07f609046518ca51952328402593172cde15d2120c98b0ebe132429782408993364c68543b7812a0d541cc8339076e328c64b91e11702329c650804b0b3a4a7c65543b7954202541cf839906720edc1aa8339153a012c53283b10992344467f87b51a2513262648c091a06346434f859d253d132654d87b515490ede65a8579170632f40258cbf076e1ed204ac355073e0e6419c85eb012a0bd4b9793290252262c0888155226a143c07a80fd015e14042648ca517ea14dc65344c997520fee4ef8240812b2a3c55085eb0b1629943af85eb06720ec404a854d13c102563a7833907f602542f5832f0a1a144c53a854d152a2a6454b851709910fee30a874f06720fec3e6859f271a40322cfc5eb065e14342898a951532145c54b458b99762fdc64b91c3197115ee08882408af335ac6b48d1f1abe4d44ad9455f87662e6a0facaef06a22fd20f5c1eb0abe30d40fa457599c2344c6778ad31a2d07ae2af8e7703d639fa2afce8b186a41922a7c4cf05410eee2cf854e87330eec1cc824d158e0b9c07f8b45226a011414b455d9e861e6c7a4454b82122cca29bc5a31c8e1a7c30c8301a51a1dea044c08900fa475c0138301066d14b65d6866f1055146630092c28a1f39e460393fb1a1d142e2d28121219a1d62281c06f01b6082a27ec1cb1955021e28a869d103a168c043420b8c72082a1e5c3cb019513d6287949c89d7185c28a86a10e4513265528aa1151e4e942d1933e89230f1c24843139fea3f941898faa898b1ad4161855f08751306385910c89633b8407a44a99cae3c7c1088f3c865f145434e904282330464303832e82a317c40a844a18a0e2cd224fc59b1099126e00c8fe686834b7c1a044978056494224ac1391a45124e00c87d68907006496c447b8bf2304219dc3a9067511e60fe8b9c88a70f044aa443186aa1eca216c0e900de52c212ac79704a91096ad58c270aed0efe1d783be805b4d54a2691c90059104e20186ec87a3288456a906684b72bc412d8aac879f240c4d1890c877f21743719217259e17042df962a86d7036c22943638e821de21a9d2a5240d0d0e2f885c2866717c4805878886070e9419f83ec836f17c4903850d2ae1067e7e084031f5905e6201903682a3392449341438d864ae205ec5a512c1021e4bd8141263e1de201cc2b9007101661ef870701d2173200cc15100b2006430a8087073e4c54983874f0dde02f463388cb0a3253ac8db40bd810e0e7c02c86ef02a24c543a7801907360e3405e814301ca5c3c98393152c1618542a6938d15a258440048cbb0f1605e45a6931509063664b088dbd02d6189c28095630b0a160c1e482ef0f8e178c37a810f06d6310c43c81a882f305ac29a889319ed050e00c8151010e0e7c98a874f00b21bbc05e814302f2376c0cf91b682f3021c30a8151260e142c05e41439a2a4c1c98a889715a102f6043839f00b205441cd8019017a05e498a86ef0e9e050c6754179926e558a0a1d3150142120c313852d00de558c2c28583262a17f41e482ef0f86178c2f38b5b021e05e4212938f0606445426f867c817b016467640a199ca1d046754087817a050c0508143017a06dcb3680590c2a0ccc26480d5010d0cce0a18019017a1d3c02a8ad1206d050e00c80bd036e2cc40a840a18032582c02c8d0f1a2a333458b80a111e9021e0438bb481431d3c00c960b02a24d740a18059073a1bbc00c960b02a24d741ad92df014253ac8a54143a7f2050a0dbc0192c1601640a881b706b60ccc96f8dce86670d6c1a0881a836f582c30a935d098a06dc2c58aa0836f33ac6618ced036e2c320cccf1703324472198c3af14c90c1e74e8e57097a3ab20ccc4bd220d054600c838d00b205440cc96111a2e33ac68a8d0f0d9a33da0cccaa102a3054400c86890e9e558c2c2839f0736120c02c8615033258446098331060e3464a518c6917da46da198cce500120d4c8db953509dd0c1e344874f23aa33b46888cdf19f20d8c65e41998e9e153481b417b8c2a1d320a8c0190d1205ec00c960b00b218540cc8cef02a20024539966d15b506663a7817b0bfa0064b0580590c2a0e343a6966d01aa0ccc59c8b2509de541447892cf2cd62e0c0b984250d76465a0bdc0192ac605b42c2819901ae0064ab1858502da066c1d185b300b217f42d68425071a2a6c3a7854d232e0d0c4f9842101ce33ba02cc0192c16006471f801923b2016400c839f15462a84344854d0e9e2a7c54a8a7f0d3a1b748d98803236d02569c6903680b32a4c52a817b060e00648ec838d00b20efc05e8a9b1542167c1988741069617d45358a6910721e2c04a890d08622234232854a877f382456f405980324d7405e805882f705ec18340598e9e) (q (ReplayFast.packedGroup 6 0x151448095b3113631ac48486bc872f318463393150f961d3c4659036863b1694ae08123067a080418e93a507e2052c1cb88571655039e63380e70a8b317c2a285ad14fe4c5c6f0806f1286115c00c8c1b16da21da2a2cc5f0de615142938a7e8a8b1854454800f01aa2dca29bc0192795142e00c817e87af006408cc3d70231142642e8863029a4ba4aee44e98bfa006469244c5888e14242d0812109d25222241c2d50906121a260d10f223e46c438e91a48967128488491110e1a444a250c4a10e2e1c4488c44a18982442a243d6330e2a1c6c8d444838e261c748cf44779c3e3852236c46d04fa09ec767446d9d760a047c844519bfa3f021fdc06b0a1508162d1850d040a4ee21e7c28122390ede7eb82d91a210e7e3d288ae87333b04762826f1d75050e308811f1062179c0a186ea86cf47c45a9435d966e319218dc4131b390c0651190c91b390bee15482a70f1d09fe7cb903104fe3b5217ac78506850a662f88785079e1e72125cd171dba2e4a031c39f00c508fe2ff824a831b1694a33417b8a0e128437e88db0e3d041606d8804811b31b458b406382f60234031972f05ea306429785fd030a17942f3818d020a59b40078407023a011401f97290e4a12c45ab823e831b17f42da93270b1905ee03182f50731053e20c92f700dd04e628f8486825b2ae455e8ac915ad01fe95884b306ce174a031c063073e0632031ca8f08da018c04683b700fe120c3e5845106b901fe03f8063076e18545388add00122b349e4847707f62b0c55b831b15c101fe031839f076e17f4891808d02f6292c5268ddb16ba04e42da804b267a053c2a285011b0e36d40358dd3053247b4096807f1b4a571462786a102124aaa14cd2b7053105ee03183b7011a0bec5f38aed0096053c5e78d8717ba05ec5e28ad113710bee03183b70c2a002467683b70c2a002417d87a900c6053c58c42fb80c60edc30a830105f6012c6dc430180c60edc180814f16c112760048bde89070e7c24e42e7a6a2477a14cc48313b647ba0bdc08d073e17f4891968723da01bc0bd92b70c7606ac0d7829882f704e41cf909d0905053e1cf83b7279217f4891808d0c1a04e42da8c4d00de0b9c0bf81172ca604242f285e10dce3064220854523de11d40a7807f00b64934262861f1861018e1db806302f62a82031c08d076e0e7c9e4806307f62a9417384070746529c48a88b3153e2a849b48a9480c70e7c1db817f02124f240468301154a0b9c20383a3294e244c8f48a5500c6153454d86ff181a2b02180c39f0601145e624856912c11326289950e893b0234875446d873e023417393cc88773464654838317290fee17383fa88371b6c4a08e4287f702341cf9346876f0b9c1cf8399811a0dee20390d308210dbe7168d0886bb35cc1ae8d4080ff01fc2364301811a0c02186c01924d10c063e58dc2831b0234ac6415788761ad20aacb8f169234220a4ccbf1976171c64b4139873e4ca2094c74d1541025608b95370251023604680dd073e02341e18d3f215102360468095069e301c09c808d012a0d3c1a88aa1073e17f417a972f001e59b460c8185225a4f6435a91ef1ada011407a837b052d04e6046809506a204e45f58dd916ba16941cc8d7302d6048419c8adf05ea5cbc084830d10124c4c90b88b91912063209cc08d06725cbc08481391a122ccc5c94139812a0d4458b808d82aa023404a834f1812055404683012e5e042417a839f183202541a885d1069e0e6419c81570c0206249b98185226a0edc2ed85e702725ca436a83c1081a1f343b692b90a061bd4160870710ee03d407d806b241a14042cb836f02922f9c6d08dc502421a8c24e436f96b22cf45a3869f0e3e21f49c8415782aa0234180972f021202541a8833902ae2c641b78b952dde33b21b7cbe1001236ba0aac3012e5e042417a839f183202541a783510c2a003c2fe966d225a4f640c286b523de35b42f38725008a03d4bc48297057223144c1800913e10236046972f021202541a7833902aa2d8c5998c0282ab0234180972f02120bd41cf8095069e0e6419c81550c0206249b98185226a179c09c972902922e445998d0682931a7c0a4413982260d3c91f9755139e0dbc3ae81390b060f0460f41498b561b541e0840d0f9a4ae437a82c101ea03ec03585010e3e239446f881111664e5c0a443b78c02306422e85af027648fcbaa895682ab0234180972f0212025419c83e102ae05540e9c4af19d1055e1a8972f27b244b417a839f183217441a796530836055c2ed91ef01fa16e435a80450a36074c462415582aa2e3c5c68b890a2650620aacb3316910236180972f05ea02541a78351073e055400785fd2cda4f640c28d6d0bce03d407e97890186036c280808c82ab02541a7835115de0c04b97810905ea0e7c60c8095069e0d441cc833902aa062489a8b1515c61a7c5838601030a179c2ed937312a62c4c2d185f1253e2c6c1e2876d257222641608b0b01ea1c1c28a861700d62274587415586a20ce458a8b110e820554480430195460fec1808095069e0e6419c83b7262a2a442648b6311c6302a264ca650b56185400484c9253e2a92264c69f0d462b2c9e48abe876f0fec1808095069e0e643a78a91076e2d8c4718c0118161d04a4043b7812a0d3c1fd830106a20e7c3a786150a9a1d3454f93c90d3e) (ReplayFast.packedGroup 6 0x28645698a38818b0314130814f2cb20e82130c93d018b018c4f380c512ba266a062c0c500c6191c31c86eb0c9e0fec28187cc818b018c32386390dd6279c06287cd12ba266c1fd420b88922912062c0630c8e18e437589e700fe082c26a80c50a02098436e8a4514622804a87878b0726217c45b42618be209845228a3114021124a87878b128109864a285f10b46186445b92b1240e24d2105c0630042004c32386390dd6192c03780250036098410596050e0e0e14482830884c3018c32386390dd6004c4f3899b07f6100c13043fb8c9618e43a583c58f7646da1dfca1f0f764f42130c26103390ef60b681de877309a476043a1915628ea1aec2e900fd0bee031810d00fd0a7e0378419083a180cac1429d8582060a130c2eb0389082e031807f002618e4918826683bf0064a3c41cbad8601fa0cec07f010e0bec2bb418384c2057e14e807e829701bc20c841d08dd051600980250c9e10b414d41219f6623f47e3408b8bca175c29184d6810f0a7c63a807f98ca01fc0908c53010e03745b9838d0116129c62b839b18ce49cc62a412198ce01fc04380dd071a022c0c18c6518ae168c1cd930f18aa232c1994087829601fc1c6815f011631a457c8c5518ca16940ce8c5718ce17c43c58a530666054445c8737119622cc9d793130c02072c629876d07862dcc0908c6329d6156c62c93ab103a021c5f88339028a0bac22981d51919072e633815f18d2022c0e583be833b01fc0a583e10741052e53f815f02960fec6344197820a03d20a5c19d15f201fc1cd808b01aa315c1c68615201249dc638407f98ce052c62f807f2716106453f89930111052ea7d808b26a2235a044c18909e101fe57c8c6500fe065c0af808914fe0354985846916fd02260af8c6900fe065c1dc88a107c205cc04585a50c2a1db44828d311192319c12982bb0552082c52988b911664c4c0ef8bf12756052c63e8a89095e0224a9d8c8283bf0ee41a784068297022c2d28a53117222cc09e835d29e21a7c46595bd2ad901fe62a8c650116065c1fe8c57033a319c1de862f02960f145678bf118be1e2c2d28a53117222cc45b92b10be218143a0943f00fe1e74a78841f19061b5423a414b87fa315c0cb814b2dee29fa0a5c3bd0116052c30081970b4a319c52988b926264ebc2f88339270e29fc63189951326021c43b88f718b1052e1de8121032e0ff462b819d011616946338a5311724c4c1e28a8b133e2684adf887706720d3c47b814b03be2fc21dec19707fa0ef462b43fd98aa0ff404585a518ce233420b4469a5da2dca20bd2d514a50ff61fe83a718a90ff61d1819727522dca1fdca8516e50efe5b9808b0b4a4c142c28c6714a6546445c8c5f0c021f720cec15f18d1065e6338c650116169452988b9262605fc084814718a5057e53f819716e6022c63385f12a0e31540ce815f18be180439880d518c90c761df83ec833b057c62f811715f20c740ce808b0e02319218ec19716e506760cb8b73033a057c62f81170212022c1d783b518ae0c7457e82ef18ce03d42f883fa863b057c62f8601111106760cb819d07460c740d881af12ce0ebc1da8c5717aa26620cec15f18be044c08d819d02090c760af8c5f0236044c082419d82be317c08b81970116253c4b38701133d065e53f870502be317c0458a7f18ce0ff42d2816d026e065c0ce83a32b82314a0cbc18b032e0c721fec16d02be317c9ed8af886d705b4575806f06510c765b98995132603464e280d082bf0dac1fe92c5082e057c62b808b0b3217b430d88b5259e0c7457d95a918cd0c761b583fd258a0c7220bc0dd07fb2dcc0af8c5700aa319218ec08b02be315c62985990bda186c460886511724c4c45a92cf109e0eb43b2831d0f610dae04585990bda186c45a92cf02be315c62a966b18c9057e2a28c59082e0dac1a885b7025e057c8f683fd011617b44c98995256e541c62a839b0772094c23444378bca10da20dc5990bda106a20bc3fd011617b42a18c650eb62be4a8387590e0222e41d18c5511660e6c5678c6717e20d3458e43fd86d60ef61e18b7286d7314c3b284e3116a4b3c2b483bd18ce4c74a3686f506d60ff437e965916f90ff6b2c8b7a877b314c04585990bda105c5b98c6707fa0ef427188b5259e314c3b2946d0dea15d445e8aff0dfa2c022bacc5309c622e445993fd151515a62a28c5889c7472404543fd87fa318a196c78d0eca0cb20cad291024e05ac0ca84e310e90cb6093816b11020cb21fec569150215a41fe965916e90ff604585ed07f915a6045856918ce2a0cb2c92d316ed15a63b28545011616642f683b32b9e144c2868a7f18b6317498d8c588a8b319404585ed18c6185c45c88b30eb6154463340e78eb622d445b88b9259e4ac445980e706722c721fed5130115039e3c2942f1aa2174a045cc610032319c0738c57128631942a287410bea15a4084808b0eb63034abd83fd07460ce435194f5080d15a62858c6081cf039c6324397ab6e10b483a408b811631a2073c08b18d20e5c1a58c6118ce15148e080e72af61ed408483a3075a15a45bb93a918d515a62fe80192a010e5e57c805501ba2dca073cc6707520e44073408b98c20e5c62b808b0307319402a8b728117012c2fe8c6700320f5c0b692ed1286060c48381090ad231dc638808b074a256c581456998ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c96483e104160d644988111022a02444b5812f18f22e342f6819516c61a7c1a48157172e04143ad81d901ed082e009819500fe4b245b1869f069225ac1f08bc702ae2e5c3ea8e03228e3c7c8368b830d6a099404894c326a642ec08a8253293106569648b6306920b741f081950fae36ea0cac01325922d8c16e869f032a25ac1f08359025e31e45c687d709de1d3c39c91b311e61ad48f491eb126106569648b6306920f841af82e91f89055e03f92c9032a055c1ca8b94832b4b245b1869f06920b741f08195022a02149c285b10b6e2e345c385ed029d065603f83e106be3fbc76186b5245254dc7c38b8d04f64de20abc07f25922d8c1a482dd07c2055c1af8ff509263f9a0abc01316c61a7c4b584f1171a17b40a78b870b6e0244485938517160444082850d01ee543c29288bb171223846b2414f89d60cbc37a87570ac20f6c32e4147802606bca9441458f4a060a09cc2ef084904b696480dd171d043e13d904c818b338c67b8009171502660378ccf01ba2e549648d1480ef0e7403f406f8026016468a806f1a16168c1a88ca906aa30244f18d110d3e4e7c47d92e91c8633b4369805900de342c68a85a31a220d44654835518121a7c9cf88fb25d2390c676875f067217ac1978b6719be4c6c67c406f80b20d54031807f00325754007966d19da1bbc6818d110a1e1ad466f86df0842462c8f8812a80b3004c01691bb1952278c0448d0301ba2e54adf8d5707460f2465e8d19274a244c48a91e9275e016468595d52cda34546888ced06ee337a02cd3a51232245448987650f1a049c68185350c1617ac2cc890f114a14040ca8445065a33e2016c39b197a03745ca80191a16018c03f802d0a764c3cb7c85b12716180408b8887195219dc1d88d1524c25cf4a6a85c70e56346430883c90f8651141bc840314b900b668a839b197a006468585eb01ba2e549b3836100c6541c30d8d19116a184490b949b19525a7419a812f06a21db41e98c0908062f1c7c7822d02ad009600989cb011e044408a8dd680431e34b7c806300fe0e4ca1789132562174c65094731719006e09183450059004e012802113be01bc32386410c721ba4009801b0d5a01645038a1114122834288869d0db6466403b91ac80b3004c00d80250042277c02c806f08324e2cb1c86010a72161406c83a101aa25344b7885112f101de29087d68037016409c806e8027016420c938b00b214e4012802100b21f5cb1c80590832004c3208639003616bc04c812d0d5a14cc8ce9189028a3a7a012c6390c820164b1c85af0d5a031420c806f25ee37e4009801b0132161401089df004a47e481590191cce1194503805512dd009620c806f25ee00844ef8013004a193c21680771245031602c85390fae0086010806300b214e4062895d0741008602c84192716254c49780592c7216bc4dd89df021e22e4031807f00b200843f1814f2626180420c821b0ac604240a389c1130a26ac89996f1135d043e010892713bd008602c96390b5e018c50f8021068e2574516402180b258e42d78a1f08324e2c4b2858513be004c0128021003622d445c88b3041627dc1e1897d0fc626441a78261021e2942130c5732c1a2812105c0592c7216bc50f8419271625944ef9369148d0676031807f05f6100c13f414b87260cca062c0592c72161430086470c9614649828799266101663dd806f00b20314b08960b0026006c2fe8621013218e432086ad0c961d2c20c91b31d62465c0a2c4651271031606286390c8e052c37440c580b2126406281450e69031606283e10f9e016424c80190c9618e43a5806f24fe06741058a1b143a287c36d82c51a7645cc1c889fa8417016424c80c507c21f3c0ce84191a76082c5268a351a6e291a105c0c500b2006420c82610722082c36d933322b61084519420b80b2006432586390e961064518820b22b909865008a0315a627fa0cec63900b201bc93f80c50032192c3a58a2d078a28ac5148a130d3a45b41c88d3b13f9031602c80c50a5e2522062c0c5033a016403186470c721bac24c83c50a5e251402c86150e8200241de8972833b031437d8a0e818b031402c852f1276052e0a58058818b12b402c80190c9618e43a580130c8e1ba40a280c500c601fc4cd91731e82067413a81c505d6446a0a2c6390c8e1ba402c801900de107428e91dd09ee0ad414e40c5941e282c5038ad31419016606280591422283c5058741053e282432586390e96191c37487d72622283202cc385053e098418480c50c9618e43a5806f0832191c37487d7077e2914518820b1452168c02a9197236e12dc30c8979117201640a288b3149234e44af43bf818a1f5c31c829f0c8e1ba41c2864b0e9601bc20e83bf0f7644848db87190db646cc49d94510e690f161fa8a2a877f0f141c2829f077d0f1606287d70c720a7c32386e9070a192c3a5899b07890efe31c86470dd2192c3a582e505d2593c494894512762a6c34f86db0e8246aa1c2c261148e2934184806f083a193c4a4850328a20efc528429f8c8e18e4b2686eb00de1064009841d25ee180c14f88e70a021eec4ef864b0c721d2c32086ad018a1f5c8d982610612168c30c88b723d24ac41c28a0d148e28c450d86bd0dfe1a0450043858d3a24e2184c5ed0be228d2130ca2f147e24f451d806f083a053c1d08a2725fa) (ReplayFast.packedGroup 6 0x2ec760819f21ca440c87c90db2bb60c44b098c9e833f074c00c9203033e2c5c6848ca71a2a418c3178cba833f1a743bb95db21c102ee05d8ecd0e263b4205dc271033e00dc05d92210851067e83e871320fd05860e9819f19be058468a419f80320e343cf890d12124ba44599467194634248e68b12804b018c1cd80390d921bac3398c27289e14040a7828d0c06060408480a3150e0fe400c87cd0ca65114309811f095a0c8c00f959f250a067c0f48025046e0aec0e981bb0a9a3c5479d87131e8906ee1868035037620a43fe80ba861b15347ca419f984e00540f3861f003230246008c072832300a0a7c39b023e053c207419b9c2a37d41388e2e829f00e40318603029e047c61e807f04b61b2490d83c9056e4bcc37587990c3e08dc1468181021222c44188c30829f047c309814e82f343647bb85492195053e031807f08a23f5a08fc063023e0bac3d2411f823e053c0318c3d2e92100c03f8019033e1b249798179124234046848d1506a60e6c65d411f80c630f401c85ff023e368c18486eb23e21b240cf411f807217fc29d83f70806018c61e807f052a0c3408f857f0b0a154c5e6819b07363c7464983f70806403c0bc89211365047e418811f0dd61b2423b430d852a0a340cfc40305aa018c03f8ed51f2e09940cf43098bfe49742b142e9a7ba293c16642e5a0a209ec78342c59f2e098c7e0429f8166594a14ed08304f63cd20eec46d110506767fd82811d9505363b6876a817b018c27982b90861014e15c80f48073018c0e994eb012a304c00c838d053a00e439b88372b4e569407f804102b65e0452a8b1316322c3407a879f01b6030c481890d161e053497484230ace390a01ccc1300c6074ca75829d1fa2304c04a81d3033a1004029803903ba324405e41dd80c64ef205ec06303a653ac04a8c1300320e34527912b245210c4bc08b1316322c341cd974b160e1e444b0405383a6018c03f8c1329d60a7445781d31826014c03194eb1d9d00e6031807f00322a741cd80390179014e0e9871d0d2a018c6098095033a1004a75829d098e25a480e82c115423d4c00c80f5160a2da40498fa70a561384029419d80c6077204acc13033900e6009801f071a2a8c54b8a912266258454a85991536180408b80950301008e1cd806302da41d4282802302fa00e205ec019071a2a8c54e8a97152202f452a406f80c601fc037839b0032530c4e58bfb18062ff48998bf6853b0b5450a426180c6261c03f4253852a1cccbad421b8b06163c24684cf091d008e90d82bd0cae151a00fc01f004626c2105c1730435055e1d184328047055c12989ad041627a4011896b02d645e44f1402384a626b410589e90752055c06e89510b4a008c20b89e280470374011420b84a626b40ab826112d6082c06e89a712a24cec4f1425384a625ac130c05513b5094e4f18157035e06c41c580dd13d225443c285a514a622d496792cd134e4c2c496422d8be2063c16d856b0e89086e0d781b11385055e0ab89d084171db40d681b107ba04dc19b415782ae006410d804b041625444f189ad13b60e4411d896b25da2aca10dc7931aed055e00f81571361082e00f89b082af27444f48157003e25ac4ed80d512590796172807e82af03744a885fd02ae36c408485ad03a64cb44d387eb13b507662fe801910dd008e4ed834b12a1007e0318be30026192401181d904161004008801f0c7619341fc81e50806018c03f81af035606c45208a5914ba0c444d3420b8026192401181d904360ffc008801f0c7619341fb81e50416269a10dc1ab00c601fc0d7825a841706b40d8831283b3018c03f8649035e06ac31d86eb18e9074e0e981d91721053e67f812f1a0e074c5c8820b162a053c6898d1102ae27d46878109068a55ea105c1d301ba2e420a7c14f153d076609783bd1a0d053e0978d07029e343c06a812f1a0e0064031807f0f96003ca108cff1c7e336c674842107920c3468886ef0e9e4e3407f86e12322143c35a88070255074e0978d0f001233a40978d0709d22a7a0cac12f1a0e17f400c83bd03be21bc5c885e719720ed41d88d132f1232920abc5fd003256d20a7c3bd172104be0978b150b4a055c689814f172205b454f81a12af232941d195c11a21055e54f8d0f02ae03545428b90825f055c66580dd025e2e420abc157153e0654b2c8b90832b34442f88a9f162a018c03f81950eb232e445b878b07264ac43d191290daa0bbc6748603021a47c460b4157953e004c688806300fe275406e8b91032a32e40ab8cff0da6229c674913319b5055e1f0861502ae018c03f8d1101ba2e440ca8cb907261e2c30185431a22343c9c686cb0ba60424486843727bd053e0ca8cb9029e332ca8385ef0bda33a467f81d3162a1e0468741d3802627543698a9e829f053c652819519720ed468794570e02246458a92e9261e349a0cac12f19961854099815783a6343a0a7c5c71a1d04be02a8d0e825b4b241f0812d180a2e4406e834906be055a096d2c9025e300c5c7869f025a2a14686412d825a2c4c3ad96cb11e24b3cb3593d7196d04be09780dd029d055e7fa8a850fa9053e54683e106be04bc54283e1102d04be96483e116c60d240ca812f06be3fd40ab87d4825f004c9648b6306920b744b583e104160d640978c79171a17b40ec8b87065e1d6c0a78b9683b3)) (q (ReplayFast.packedGroup 6 0x2f40068ca3015a0bbc1e087cd1e610216b2c801d80da0214037805900c601fc09980bd001a007413080c104b60fe460e8ae3076a2c1a060c3ff023d007600980bd003e180c007805900c647c497b801d09b2137429285dd0bb2179425187cd27be3094425804505ee18cc31b89e5004e5b4c22a810300a216e42ca840f07821dc200ec06323e20a543d28025187a0c24028400d8266180c031921b001a47c430984dc801b018c099800f00fe0bbc0068c270f9a0f42006c0130c0604cc00f800f00b2018c03f8015001a0074a1e811d0a761f341e8819b019230f436840bd8266018c03f965302e204e405dc17f226e47c423a408580da04cc037806300fe02145ca8b830f0a0e4c9328b8d003e11745c3806300fe04cc5c183930be202ec8598903121a4b3c97494612a361bd422d8b8a8177018c03f86dd025d021600f813300de1d6c00783830e025b7c1d18c97197a17c449382ef116a039c967886728c2117437a8caf08b620346598bf71b021312037cd19001e34340378059163501be03785f10eb222dc958813300c601fc65f862f240e065203cc5a32946052c65f406facb22e5a036ccef19da003c673806d2cb22e22036c5f100da1d64a8382ef01ce33946588d572ad20ce42a5406d80b22c32007c05900c601fc00c800f09d259b464081d300de01b46728079168636dc34e86ef1b721b743a080851b561484b0880bd05ee014405d945b234245cc8c8911b08c609bc75595fd211902ee031807f233246ac05d91f72b4e5c9a05ecdb700c601fc35a8c39069a0b648a084052221021603684e900f236dc0078ce51b721d040e9806300fe1b74377965917a2182c037869d00b22d0c29a966d0032111c2b68d2b07822b3c35a874f235501e600784e900da339403781d300c601fc03c86dd01ca33ac3c2875b0e825b1c2a8407989d233b4036c06f03a6596400780192cda13a4640861500c601fc36f851100f2108404c887b010a2b4c34e849f088e0024377806d17ad021600c81d300de018c03f86df00f2026443d84210a22003cb3684e9190201640428b5f017a372429086ef230d02f6210859b0a22018c03f86df062e11ac0d4814118a201447f540858032026444792a308421444031807f0dbe021204cd1e905cd021600780192cda13a464080630dde461c2908cf680f3003c68081d300de59640078615093a1a74288806300fe1b7cb2c800f0c2a1d6c0048bdd0f0a11640bd86f509f62f4a037d66d09d2334cb2c966d170e1854004966d19b90166037835500b101be0378085180d01be042813d00c601fc02c8339003e07d404c8c0500de1b746008a5b133a56ca037c0130da600e404440598026018c0378111022a007c02c807923de594c37782ef00c6030403f407980b20bbc20384110ec216d4869405985de004c02c801500de007c08a857a80b300e400982ef00de007c95b84a300de05f400c81171aae0214031807f004a23e433f84dd100e099c05e805918062fdc60081d317fe16640db406f82fe004c0ad807913de007ca1e808500dd03062bb8183178e051c279408585de021204ac0c1053a09f41408ee6810b018c04281e9029e1e941a88095007210040a2807f04b61b2414686eb07364f7c0cf896c829f021404a840100c601fc1e8808506a202540318039080205140f4807f243a20dc5828655038608fc319888b0a5a4e3416c8e8b213207f488b414583d21ad40488742812b07a403180950d6a02440a287432bf105160f4809500c648a42bb807e812b07a403180952652070205dc0bb20e609cc87840bb817609bc13e91108177421c13b905e812b02540428d4d048102560f48063028a0582042c1e900c62f1c042806300fe15dc03186ef2baa0dec042c013010a0fe400f81e900c62dbc04a807f02661b4c301814f04ce486c15e84dd01ea554c05d40858026007c0f4806316de025400c807f081e00940dd861f02661b4c301826724360ae426e867f01ea0214220819f150e0f4c3e641bb804a07a40318b6f012a018c03f81330c06099c90d867f0d69067e319863504ae00540f3418d80fe137c1cf416589be05120b0d5ab00fd02ee15b861e8147093403f408d810e0aa42bb402580c6053c01292f30d920fe403f838d0636159417440418026007c64b8cab076a0ca45c04025804a018c03f80410826053a020c0a300c630f40a780390c060e6c012811f23e25d6c33a829504a60c2402086eb03024bd436186c702ca05b426b850100c630f401c807f0daa074c2f5808d017632f41718b94817702ec48692e9031a543c58840bb871a42cc9038cbe811b17ac1fc80190daa4ae43e488130eae086c30c82d1116a22dc0619217256202ec0b08d151726418c04641618bd60584568934f14ed05861c6879f0ef2337a05dc5eb194e32a464d83631941028e0318c3d007202ec8f882950612028a05dc063187a053c01c86030736290c01283f9023e01fc00c8753183a1f1418880ad1946324c0a180a2815b0e6c00c8cb71a1a0ed41d98b8f0786328a051c063187a5d2403f8025023e30ec00c836e804b018c36486eb0ce6194ca22828d0c26053c1fc811f007212b403f80190daa1f34308839b0c0630bc613921b150e028c057944f0a0200942a1855b106208fc42385810b2e324c3db91e5015a03d4035816103a6) (q (ReplayFast.packedGroup 6 0x4c0e983a30a2e4e9c661845d198101ae00d8ccd199e037458485a3071a249c19988b927f24ebc989812519821f8c5fc806b0a2a074a035c60101ba2c240b6801f027e01ac549818d16da060407a80cd0265049630080dd161216bc3ee92ed1931048e00d8cad199a062c2d1801b071a333c0988853066503662d2920081570ec41da8caa80cb21cc60b401b80ca023c00d83e1003202ac06c83ab075e329c93b8d1681b3006c68a8065011e02ac03b838d045a074a055c01b1a2a17c4032808f07c20e345dc8cbb074e1e2c3178b1701563404b7c87370686076c3d040ab8f1605ac1d385f10b32472448f8e8f066622d490b88550ae24abc1b883730156049417e883b1bc501960328a8500362a82032c0d901ba006c1c6812300ca051458b8cbb1a2e18247bd83a907de3a3c45a92cf0f5e04de38781d280cb048c06c80dd0036150c4ec89dd162e32ec0328d168247006c68a40d98036345c06e801b071a2c5c1008ca726162a8200dc32507c20e3418e801b011e035454883a7251205ac96b8a5505e25bec54d401b80360c740ab8325071a03640db8a85195632fc3188d0481b30c941c6813725da471c8fc80d90746030c67d83ed0a1214340e9401b81ba055c52a8aa500364bb4547401b863a2a4419285a3071a048c99d83a50ebe12ac181877d25ae042442e886110c61cdc54d9225109e22cc98992e9152a0c644f6869b00350c76192838d00ee015404780dd063a29545518f7b118221941f9832985b6074a18ec0dd064a0f8400c930b211e34820abc32507c200643d4815700aa023c06e831d2616423c40b431d80aa023c06e838d14aa08049918a8e82af0c941c681570652037404796b10639055e192838d04021e049ad808f192e04dc0ab91c686530c941c6935b160d0c961f0834b064a05b406e834103422952192c055011d06de00f836b01ba006499180e7211e0d041ef88168203007c1b58a928047008c08041458b321694588408f825a006404781b717720e345c78b951726051419882f524ee2e5a17ac5a305e906de03b8b9517061e2c0a28019171e0e345c98331252505160968019028a2e3a047c019171e023c096814582622e4a096cb95036e2992047c01f064a0514532808f06522e5400c8b8f025a2e342cc839b17062b440a5412d825a0e6c5c1412d972a00645c7838d0f165be45c987372525023e5c28019171e2e342f681d3064a2e4c2b08af3025a0cbc0478b29170d0ca65c08019171e0e340318b8500ee2e545c185f126762b8c1948b89066a007c1a28b8d028b05145324345803247245c74329895a0c9600c8b8f171217bc5c0838d064a018c5c28077172a2e0c99d8ae306520cd645b92b10f120cc639b96f915a10ca600c8b8f172a007c27a8b87114e2e3426481d2864b00e45c483250dc22e52192cb85170200645c7838d17262bcc5ca8bb90262296c0b993db171906de00c8b8f00b206dc5cb801d172506de00c8b8f00b22b8c2d2806307362e0c0e98039036e404c5c54131826200742d18019071a333c5ca8d1916320d2ca9f8699195249dc65e4131864a04c45844325864a2e1406a8a92864b015449388c110ca0e341a583f3003a0c9445c85a30032074c3eb82db1fea01dc84789c717064bd474781090e3255b2192ccd100aa2e5a00ec5a3071a1ea43ad801d06520c9452993c5116a22e446083af259e22cc4328ae3167651b4b6583f3065b1c4c0e9401d8736018c3d485a3071a0cb45ca8b831d1e1b8400e8a64865b0e6c3ad832d197a5b7c58c432d8736018c3d4838d0be21e1446c81510dc2007454843298f522e1458480d506461c02192cb951a322c643c08d1486472a941988a9286371b3c0dd43178cea49b20bbc0cd02ed0c4e93d8d8a85ef19d417b43118966120c38c848682ef05dc40c430f8d26009a186c65908ca11e2184c43b163109660b6965282cb09640b242f784b246f2071c25917c502ee12c80ba80ff038c03f41a784b2069a179c2590849050e12c814285d309641b342e78a9e01fa171c4b100fd018e031807e85b3096419142d18ee601fa150c2591af10a7612c8c3c852f096437c40c984b2032214ac25925e50a4612c8728851b0964613428b84b22f32144c25918490a1612c93dc84e7096441b427184b24e8a137d73f00fd099e12c944484c3096489b412f825e01fa12dc2592bf9095e8e5807e84a70964a75425184b21e92127c2592b4d093612c884a8483096490e423f84b2486a10fc29100fd06fe0df807e84370a2c03f41f5850a01fa0f3c28900fd0716128807e8387093c03f41c184b207120ddc25904ad06a6150807e833f0a5c03f418d85e601fa09dc849027601fa068cec104ee3b3a042c063031901b69208324801b01b4042800c8027004c0684089802602220cdc0131c650656009849082fb004c22f417b80261e520b0c013131d056e009821e81bf004c06f414f8026375a0a2c0130da504e6009844a8267004cb69412f80265afa08fc01323ad0476009887681cf004c99040e580264ada060c0130ecd02f60099300816f004c469406f802647ba013c0130ca1003e0098026801b01bc007805900c601fc060830f0c0604cc0728785162602f41a2838d1b8e596400688a3171e437c963908f19fa0b5439b80b70b7a1d4a072c00f1a150306007806300fe) (ReplayFast.packedGroup 6 0x1c648c64123995a0e4c66740b58c6a048c05980b506fa17a41e4905682430034090408f819a018c0068121001a018c06680d1011e08fc03cc603030a21bc0b8807881a303447ff8fd104ea3b3a068c1dd050203420eecfc704f23b120ecc23f03ab0034b2941bba422061205ec00d0179008e32c80228313161c29f830e82f707e410381fa80a70a8c029416182c21c5c388908a82c3420c385908482871534168412f82e6180c0bd4015802a005c94c81ba823f03043e4411b806e197c25e86e4821700ac05c405f80be3d0c13b80b1801a3cb202fc27904ea00348ba402d8622074a011c4650d060c343534021801a007c30880230312047c3a7835b0a76155c08d876d07b60754016827d059618b4625802100de02c40858c6f0bd100b600f802d0046047c0c4835b0e9e046c08983db0aae003402f8105025d017e00f802d0046047c0c4835b0e9e14ec08d811302c20f6c3b685570c22003402f812f825e093c0a180bc825f07541ed876d039604bc3168336823f008c11081e5001a498413381dc8043047c010418d823e0cda0c4c74f0ab24e2a0a7c019060605fa09dc2171bc904e600687470bf248140c4801f023a005423d818d002e359c29b85ad24ce04ec42c8139029d06362d685f903b20634b24898d245a18d41928086831b4984192808705d2063442c432583760d7218ec635037505860b6816084fb0f54698401b87aa05cc12a801a845b452c1408f1e81d708b4075828104fa3b8a075c0eb20dd069e30081a683f707ec1088e688633003478c430d88ca233c3f98d8a860b0a24285430392ea05bc0ef430184d23f0217ed1b70eee46b217dc391195d0bc6006900085cb102c066840685a3235c54d42a18bc23654037428b84a2087a13dc27b1bde37cc13b8dea84f709ec48b8e2284f709d41408e2a84bb37dc13d8def04ba37aa13dc26904be388a131c2631bcd09c6117927084cb0334800424b97820b9413482631dd908fe6a3806282ef0034085412182ee0482116d07b1e5e09ec8a841b78e2e1c440d440cd85d6100c03180cd036e033420180630602351c301965310de05c414641db8d9249b2066c1db05d6100c0664201808a05fa0edc40303ba018a0dfc17f2ca600fc03741b782fe067e33a80450381043e6d3810f04d2067a0d4cf3f22e209ec845419f84c63ba20cdc26b1e85063e2f380c9860203240ee410f821e3c0a0c3c00d06010606130817e82ef05dc13a88d482ef0ee47d64175801a07720b5c00d011d017e0cd805e82b743dc1e78f1682af33e41c88cb282a300340c3414d82e6052e006818482930e541c78cbc828b17bc30e413f84ca35d2098c221019904b69b6810a824b00c418640e1807a199a03fc0e100fd048e1388062821756ac0cf410180de061206ec395031d03361508062817b15dc0d440ad9d323ac43cd8eac8157015c0a3409d837e06a2047c08f073209d45f9408f87323f1c13d8f84810b02bc0d78147023e0c1203cc28d043501de11387d880d73fec765827b1f19019622b809c808341fc2328e74807302f43e4402380461d3a016c5530e9d0096af78ee48047045c1af40218eda0cda00dc0c122cd004e15382a520e9003600680191a12003400c801b171e004c02a8cc8803700640068a9d003200340098cc90036342c03b8cb703a6007c1c680d7150a55e499182d102ea34341d18ca3294e0cec4898c032562056c47f81c302ee339a00dc01327ae2ee2009c0130802009420182fb0072180c1cd80130802018c012840300c9004e0098063001a00641cd8cb703a600e4301802100462e3c00d80ad0762184465182ef07d650540a680ff051234242ef85e718060f4434f828b2275008eb2c8021801a006454e401ba01e004e0068019078e2e3c1d1801316260e6c65b95ff103e0f241e0891b10d1004e00c800d00b22a72006c01b00262a4c009801b00424f5c00640218216023a009c39b001b004c0318021197a32ec49388bb11c222e498988b3116e4ac445a800d0c0a007c1c68023160e2a440e980390dba05443cf85c50f065c8422e8caf0a2a16ec2d386f52412325a011c01300420164548402180462a84011801300b22c5c2d2806300423452011c023002600b4006804100c608fc035840107fe03fc1db8c0880d7018c01c802507d6180c201810d10e61372020c063008200941f58403115d010603183ff01fe0214376402d9546008e00985a300c600861c68e8f003b1b740e9400d8026010400e8d17154a168c0318d19071a00343708e8e803b01040098023025a00b402080210026008c0969403003a246498792e90bd62692020c0210026008c1c68cbb197a32fc00e8785261e5c8494940218026008c09681490026008c096806b004200b6af88d148043004c020802d0026008c096804100d6500c48992b1071a1e3405585f10f421cdc010406b815605ac68b8d1913a632aa020c013004604b4184824b003a32fc27e8b1a8047004c06e83c3004632ec68a8d17194e157c58b402380260f0c031838d0b464d940208cbd197e1e1499a81510746008a020c01300c6007c0208d1906d601e2020c0130786168c031806b174a23440208ca91c8e052a035c013003e0dac2f54013803632b4091808f1772006c666838d199e1e2c0358cd10eb6499466381010f1617c400d801f071a)))) (q (q (ReplayFast.packedGroup 6 0x12e0e98a9500962e1c54280c28097004c145804b15520354694404b81d2012c0b38cdc8097030c66c804b01d2062c0d0833d01ba337400980e901aa2ac411d8ac281bb3364061804b0316068407480c306c20eac09381cb05b603741f887e91b49068666c81a114a90a2e14580c381863382145c0e919ba01549768b86840b1b6c13e41d9874e03620d0c4e915c9030e00981a102e6030c2fe815102121a2c66f87a901d21f3c3448b2f19ae55ec66e40c3818603a20d0c1a1077a004c3d487cf170e03a402a81d905e1068666f80e905f606820ecc0e91b4a0e446a941a180261ea43e982f081d3004c66040c399ba030c07492c90f7e2e1a074c1a10186074c009829b0f521f540748cd919aa14c44bf40c38186068602a8b86818706840ec8cd903a62ac4145936f0186570c1028cd48517168c64d83ad2b822b0a0d0c01301aa2e1c00987a90fa25b840b68ff503420d6a0eccb0b19b259ac992891511661d6c35b81f92d9507263a093c50b4617c417a83e3251d071e00987d705e106e60e18176832b08040e3417b80260a6c0b693e306ad03360098cc8811f004c1ab4063875e06e2028c5d50bce052a00cc10902fd004e047801900c609fc028801302e60762011c14d032900660318023060a006202cc24104a20d0a011c2eb00a2016200cc05900320bac145401980b2033403181c905e20a14439817b00450036006801886e300346be4079801a01e2068c00d01a106ee00681ba816b003405a424b801a092a1b7c00d188d0dae00693ca82030034080401b801a006a1b3c00d0c89043e006810e835300340d441bf801a06fa064c00d019101ae006806a813b003404e4363801a3532056c00d015903ae00680ea86ab00344bb4353801a5682100c00d040102ee00680ba86a30034891408d801a02320cec00d03390266006809881130034044434f801a262a1a6c00d15ed0bce00682f28697003469842e7801a0b9a171c00d05c509560068254869300346074347801a2aca0afc00d02bd04b6006812c818f00340634345801a288a1a1c00d08e90d060069296867700347224337801a0f9a19ac00d158d0476006811c816f003405b4333801a3bc2198c00d1e4d0cbe0068f22865700348af4325801a3fe218bc00d22b10c46006909e861f00348ab430d801a3d9a184c00d22c90c0e006916a85fb003479542ef801a45da174c00d1fed05fe006817e85cb00348b042d7801a43ba168c00d21410b160068f24853f0034762428d801a3d8213dc00d1f3d09ce0068e6084cb003475b4261801a0e2212cc00d070108fe00690bc830300348624165801a45ba07fc00d21ed017e006915480b30034031801302e60164047805e80b30034031823f04c24be2009c00d00c6004c02c816501fe09ca02cc00d00c6023c77c4013801a004c0318265196e0e4c6854013811e004c006806303a61b748189001047e06040ca82c48027004c55180591631004e0478013031604f465e82591a322fbc1844259801a0f2420682ef15450656006829f0519004e006801f00262e54100819480272e540318259001a15dc0098c7484b308fc00682591729097600683170c261b14363889104ba17a2139c00d011e1042131c00d04f5066e27c819a849f00347fd422d801a3c020e8c00d1bee26241348262839b003486e419b818219720c7c365062a0732098c683104a1f7c0e8941a80470bac03180230546066a011c00d0262008a0a0cead235a07f4852402380c608b401184a90502063c756402380c60504127828104e6008a127cf331e863cf472b8ef50cbe1194018804f0d0629e20a0c06302820a0476a41419d5a008c0a0824f1ef906d601a81b50005060e0068182800318ac41e87fd014a139405c800127110b2e38881d2852f0a9c043c00d010d09f60068ffe84f3003412c42678fde1fe40014119801a046211ac00d1df1085e00f8026831316240c44209801a3ff2103c71903a507ee38b81d283f31c740e941b7801a40040bd819ba1aa0a04784417b84d2066a0acc00d00bd01760bd81f902b201747364159841205620c9cc410217029c08540239d5a464c8d68f43214a0bf4011418f842246b20b1c2271b7d04e60528024825304a48d891ad0e1e445a012c035004904a6619911d0e161c6488f40c5808a23ba00cd0ef065643d2004c18f265a0f8434584ad0c2a08d4062800915c62cec09485ab0eb6074c25680192cda480c5c381390efe144464082d71166404421a8754818b074c1f084ad0c2a4cb411a868b00322c5c5c983af025259b466e81390a2234046408421200640441e685211976058c062418fa65a17f41f0868b03a612b400c8615031e1b6c0c981b700122cec5c188ff121222cc094966d240604e4568877a836f074c3a88b1683270f6c3b6817304fa24140e581930ade0aa416d8d471c55063e5ca80091a2906166168cea812b003404a415b801a06da095c00d0255053e028868a816b562c0bf4051803217442fe805100c618340bf818510de09340c74051811e018c05a82970a160a240288019165902d60ad808f029e1a242fe80190ba21d3c05a867c829f1a242fe95490032320421c814e816b023c344954900c6006430686b500a20b9405a8c7482b7006404780630c1a08fc2fd86250afa0614437818e80bf017c0ad41dda326) (q (ReplayFast.packedGroup 6 0x76c0e842e980860a0a171c2f50c5103f61c280fc85bb0b740e9400b853e002a161c11900290a8e36d81d2854300fc03d800e81fb04b4311401181fa004207bc0f700210986130801084a3094400840938126004203ec07d002102460488010853f0d74008426d8a4e0042135c51b0021097e290801081df03bc00840f381e6004206dc0db002101ee03d801084a70bb400840d381a60042067c0cf002103b6076801081af035c008418f84d6063a105c5db054107c612982f0817f09b405f4185830a0dda0abc15706e502c62ae80b0826307c4098410b84be042a00dc20b00350a1622b84408507115c21e427b88ae1ad2025c489009509e6215804a84e710bc02542618a4a012a128c51f009508f623e804a841311cc02541fd88e2012a049c093009507ce240804a838b11fc025407d80fa012a0e0c44f009502163b480848113022400841b183623a7a0cdc3e91e3e3a440cd90ba836f161c20441b38a46012a07cc0f9002101ce245804b036606dc0398e84836f11842338e828367122c02591091d0e118c88141b1a33a11948c441a5a35a067e75684652325039e24580e6832f07140bb416d9dd23ad40fb8ed681af2a141a6827901ae55e4382859102da13fc15f870314be03520b6d57901ae05b40ef827905d6065c1ae82a51a8e06da0cbc16d03be09e4b2a805c831716dc025417585ea130209ad01d203e1c3c7e6412982e60982092cea108c6462a091d29505e104561c88c0882030d5c066830101b20b6a078c12903a503ae05b818b026502ce0d5860304020402057d08f047901ce88084652211014e26081d280630c4c001402386c23c7200ac053002a00c43648023052a048a011cd4709a2008a018c29f00620d12034d4250021014e0ba8031802a049401880af00d100c609282d5036602cc36a80eb05062104446827300a60ccc02781a5002a0cbc01884150cea0be40f4822504420cc418c8367118611943418659095a20bc4198835248a21ac3f9885b0d72109c039831f0d4e22b42f9873b077502be280812505aa06cc05986d501d60a0c41f88dd04e6014c199804f002a0cbc01880f104ca045419880af08ca07f403887ed2482579c3904115824a089412840eb84e6014c0088115026a03ac13d882d06a904d61428124822b02cc09282ed272902ce1398053002a02cc13e8115026a0cbc188882d062d04d609a8209164209ea09ac3310d4a0cca096c04b0a520042075c015022902ce092822505f2005405982250d6a260429485b324c502ce1a48125044a0a9433781ab05e2004e16182eb249e004a029c1250546014c1a44069850a048a029c1250426094200ac011002a011c0bf4015802a014c21e84e9038d014e178966d06bd0056300812d024a04d4078835302fe01440a6814b003e21ccb0180b300de014c00a82a9054a01a407587c9031a566209ac6f3038d04b66a382f106be13a4008412581a20484092812d024619cc0ed412d8022071c2938d46824b1b2414a41178f6e0baa08ac2730412119419240af865e0494198405d815e05fc02e835f06de045408b874f06f640da08ac0af03e63fd2088c0bd0ce2037a07dc0fb002102be05780f586c60d0a057c0f5068602ba07ac08b069e05fc088811501e9041615e8176815f02bc04582bd025902be045834f02fe041409680af001603940f9412d825a08040bb410580160d3c08e83370701002e005808b002e0d3c07ac1050021027e1a781970021022e07a801080bb077c0e080bd00ba17f40a7834f02fe00fc0378057026a022c0d880de8117053c267808b09d2027a09ac0fb0c4616cc04f405d83be067c0e08177029e0ef40bf81c905c60044b3683430d6a0cdc02e813485c70b8c00841c980a600420d8c6710ce606c20e0c17f0402227c9258201029e17f433d81b1ac9202d20cfc17302e205fc1798201033e070418e818282cf1a0c0f8925e829303043e64143849e0c9423082088247122c1b8804a8233052409140e788ca012a06fc0bd1a6605da041c0830095004619e80111541026e3c3873d0835025e226804a8023004454e83bd0711004604b801126462dc204bc01f154a2a8c0e493c515360e8c07383228023004404b80df02e608ec0a54097812e00441d183d5071e026c54d836b068d026e96b833f0135037e04b8011071e0ba4b4d8a69074a299a04bc01102324ec41c783468023059c1ef80970022039c0bf81090285025e0b383df20ea072c04b839701be06c4063416794ca059c547409792662a9c04b816714d10e3e1c78395156d0e3634f81d287170bac17841278dba049a1c4caa116e20cf21c2c5b300950e0e16082b502ed066e45f810a8027004c0cd41238026048a010c01300410206009808083e7004c0f9432380260c8a09ac01302690e06009881a86fb004c4f5437b80264fe21bcc0132bed0d66009835885f3004c17c43778026330a1b9c01319890d7e00987d686b7004c5fc4357802632b21a1c01306bd0cf60098a928677004c66743058026331a180c01316110bee0098ccc85eb004c3e742eb80261f5216dc01317090a6e0098cd085170cec8d3425386023b5211dc6031a8e004c30185fd03421f5c81841a184a6074a0c5c1c303050246048804a824f0e5413e40e98916012a06ed02b2046118480c40d5830605dc061c6750dd1) (ReplayFast.packedGroup 6 0x7cc0a3809f026a02540418197023e175431140178106065c0608043017a051caab827b04e5003e02d800f059a027c023813512e20b4c00b826f05da043c0e94017810608dc11c8363008602ac0ae8017007d011e041809f026a016c00782cd12e20b4c0e180d3017a05fc02381332dfe554c14280b4805b057405b400f80b6003c0418197028e020c0bb81af013e04d40219553050a110c0c481c5062200b4021813500a6046c175820b0c221ee4265400f828e010c30080830372027c09a834f02ee005c051800f05da056c21f807c82b7074c04f807b02b6043e087800c82b709ec13c4147810605dc04f82bd01f1016e041809f021a016a0a1c2b702ed04360218177057203e202dc1ad013e04d4041815d02ee0ae408680b700b603e2086c08302ee0ae404f8135037206b402e81d702660a14086413f85ea014a01cc0c1007104d6339866d005904c60f3812b839203aa090c3910409047696282ec822b1b0c2524113839205da087c11506b503ae11c805c815f011c26685550505027e14f808305ce02f433980de807f00fc0bf4091810602f2006c10f001a1c7438a83028107024410f812b0356012433d815d18e610fc91f8017013e020c08e4091a47e07940c181ab009219ec0ae812b18e6005c090923f03ca060c07581ab009219ec0ae812b18e6005c21f809101f2356c0fe81c3001e12540eb80ae802f005c08980b681d704ac639867b009210fc0ae923f0356088c04180ea825702cc91f807b0015048e03d8010812348fc024867b035602240f28c73050a0242090c0d3028d046e06082f4821f00341728713061103de125810f0e2208b2073cd830295038616080f8812b0e142d68284811b0254095808d02b503760c585b1050903460e582ec818f028c1764091812202d6130801080f33aa438b8ea2807f011c05a402b85361bf41b9400180020174703803d1daa05fc028834d069e004407d803f00ae024c0df806f108e0ba480c80dd097208cc1b783768003000473380791daa03dc01582a71f8207c405381e5043e02e47cb87fb0fee35743f8902b0cd20ab47d588e900da013c9a2903501531a1c3594079807a074c81887172056000473382f11daa05fc1a6802b050212ec26d81e500061fec412886d0c7a406402391f30cda40dc92586651f2d0006178803d1daa00048188281053d000676a80ed1eb202945368f97024600d40f380b91f821fec3fb8001206a0abc7d58131064240ac0f6868704e23fd2034c093002100f681180d100f208b47dc811b018e00f40348821244e02a47f680e129420abc80f817f0c561eac7a840e1823607a413d831106bd02a60348821244e046c06380d100f208b47c68fb903da3e8c157901f055a18ac7a8406980f23e34034901101a208b4070403d8236031c0f480791f1a01a4808803d01a208b473180e703de3e8c346927124de407481080a90cc9046e0688fb9049e046c1d1836502420bb419a837d05d5046e08d8fcd200a04d4159901e826b01e47c680692022034411681a310423ee403682ab1f4504861d1836506960bb208dc07901a20b540bb406980f203440bb811b107a1ff403484ad00f23e340688fb90d623b2a08dc0d100f208b47dc824f1d96029c12382430d820d940a1901e8153208491380d100f208b47dc824f1bc6091405483651ea20ac48024069823644f473180d100f23e347dc81211d9601a47a882ad1f460dfc15a901e8243034403c81768237034403c817700f23e3480d865b01a208b47dc824f010e3b2c33980a7006a046c0de8821244e04841b29005026a23b403482b11ea104d6068824f1f7201e411680871d96029c7c6901b0cb600d40de8821244e04841808c2b0c0206ea090c2490d721ba208dc07901a2021c80d81d30236134c0d9835f2045046e03c8f8d0cb61a840688079045a3e347dc80871d9619cc91d88290ffa046c256813e823701e40688fb9014e08b421f804700663dca03cc0d11f72093c03c82691d9501e603c8121044603447dc821f203a1afc76580a7049e05fc44f90210f36046c91f9010824301e410f901d01a23ee41278e6302423fb409a901b01ce084491f821303a63e8c385804f203e063c0a1c2b3200904d603c82250329048609080e7018a05fa090c079044248fa073d01b1cc6039c80840799f9a01e402e80c701a23ee412781211d9603ec00880a705920b1c1158227200a3e8c80d8fed06ca0c540e74121a03e3f3403c805d01a23ee41278ecb0022029c11582272bd2406c7f6922707d2210c10640d180d603440e9406b80d60a7c0358f8d1d96093c0638fcd01f60044082805d07060ae48028e21203e3e8c1f2882110461a14920884526820b847f687131889034609081f504363f34008901d00ba08ac0684121833a184c80e40d18e360dd203cc16b00f2184c090407980f2017445780d10582043604980f881a304d40e9407980f203446a3810c81a3034403c95d9024101e603c824f04ea3b2a03cc16b00f221cc18b82770286096c00a4317942e405412d84631cc901e60b5807902410c4e38d81d2862317f41c2862286033ee41b48fde826b04d44cb8fd30e3640b217ccd9500c9096626381d2818f07a402e4097818e0964176404b812e094402540fd8bfa03f2176c3571976035c02a8b8283670e140d9862283a3))) (q (ReplayFast.packedGroup 6 0x19bc343803520f2094201ac6870d9e0afc36b402f897a40c2012c11302b100460d880e8800b044c017865b0092080c0028139065a004401282fd058a027c19781a3104249040fb82bb066500960898005009200bc101865b1c52494c4108823248221140fb8025006a0afc15d8ef2806b0f9416f40258226196c714832d1da10016024832d008201ac0778f550226031c035811303ce0104024802f0406017404980950cb601e4020806b01de012401782030cb6044c1328035004a001415d8167051901e608981e700ba024c077811303ce184c0888f570226027c7a78eb324a6208c422882711d606d4210874907220b7a035c1130c26079c34a812a8083184c008806a805f0044309806b00920cb43098f930d92033c3098f8b057601240898613005e3e040768eba805f184c01780ef1e9500be024832d0226184c0f3869500f200bc04f80410122022a026c04d0795024616380ea805f01241968613002200ba03cc049065a184c0088079005f00bc84240798092044c30981e70d2a027c03c8091057639ac0708e591cde393c73480ed806e21fc92840e18d2a0a1c0708eb51eb62c847ae40e1abea1fb43f792410ff249440b64091865a41fc73a8f5f1dda00dc1078d4a80f3044c30981e7057203aa024c11303ce01243098f848093044c0f38ec10d2a012408986130261012608981e7006a00440248005014a059c03c80ef1e9901e67b182b921290126089865b1c2d00460fc81350022044c0f386c9019e3f2a017c11303ce0382008c1f9026a07ec017910500220242017c01103ea0aa416581fb0a021a5479f811f0cb638a470b8f6b000a03b401780788023004409a82cb03f601240d4918f04a60902024c2a9002304d40fc81fb0a02043c88282c1017a19ec024824101f20044049413583f207ec2808135027e043c1608f6510023c4a09fc695083e140423080e9026a0b2c0fd80ed05523dac4008f3e826b044c0f3850108c20192067c673019d04be2fe80468253053c04641218242074a008c011087d049e008836c801b00340e9407980f2074a088c0110221026e04d81d281bf004406f40d580220352091c0110341030e00880c2823f05840e9411b83ba074a08cc011030902060088080822f05140e941138022351a087c4a103a50436008815481430044050410792c2074a081c21d03a50406008823081ff004485b40fb80222d2a07bc0111855039e008952081cb0044ba540e3acca074a06ec0112acd03666a281d281a71bdc0e940cf80221ba2064c01106ed03060088ce48177004459f40b780222c3205ac011163d02ce28381d2815714440e940a38a26074a04ac69d03a5023e0088ae6811b00446734085802233aa03ec0111711016e0088cec80a300440e98d47024d010e028817f00b6041c021406982fe002c06780e480cb01a402e4061a24203fc3cd911c80270d84009405b82520bb202cc3d705d9015e12a82ec808f0534176404386820bb201fd35d05d900e60b982ec805b0f34176402b852e02f2013d0ed02c9006e03082fa802f0d8408c40118022180c0a681d50bb61784028801704a601640644017802207540b88603029a02ec1794011853e01741a78017053e0174008800b0166044c11c401385da004c0804015a20e3a2c23291168023004400a801b0456002c05940138722004c58c80d91a15006e00a829f00b9004600a829f002205dc05180bd0cd21b5434a81d304da09ac13081c706be41e400d80510f81006e176850102ae006c1c8802b09ce033200dcd0b1a2a0cec9928d18802f01ec0df4015805a004413680270cde180c00a82f7002e060c1318379022e2f0c18d8173049a054200ac25b002a19bc08c8173003609741758158804f00b401380bc805b0044136802d04a601641af827e805b0044130866905b2076c3598225030d009e33481db02ed004630180e7005a004414f82530c060a5416c86690d8e1acc26b81f30482009c161402d8022094c14f81d30c0600b401c86c3069a0a4201cc6030022074c14f8253005a00e41a684d68073074c339824103b603da016c4d904820232013c0e303b60b6414e81d1039a0de4097401782b20bdc11a401386c20a3c16d4011869e01740088123037d003e14f809f0106003c00980170086043446240178026003c0418197002e009c0898083001e004c00b8197004e078401c81e303d2027c09a802d038a0374032403983d20d64706402d813e004c09a800f03d2005c31f8083032e009c0f080390d1e078c34886430b2a05dc12b8103005900e6041854104ae05da013c64303d2027c09a80831c26231430f8b99031200e4349802705f2070201cc643026a1dbc01c814f011d00e60a48052804f027c09a80830d26070421f81770de203ec1af817d027d005e04f8013001e07a409a8083032e005c70988c50c3e009c01c808f01ba054c01f801f031100fe2ca82092cba10fc06d82fe8073020c009800f002e231404f8135032e085c0bb803905a6015c04240398026027c1ed813e804f04d41ac83270ed225c401340178106027c00981d3026a065c0d68143007205d2009c00f03d209ec00781e9013e04d435781f3069e020c00b800f03d2027c09a868d028e004c0f54017813e003c00b81e904f608f41714017869e003c0f4827b013e04d400781e9002e) (q (ReplayFast.packedGroup 6 0x2c0378201013a065c080801c8003000c14f8007000605fc07982d5002200dc00081230226005c0718e65015e26da001c003024600cc0898fd08007000c01c8007013e0004093860f01b6006406880c70f9a060c0bb80d501f61c0c08a81b7059e16042c7813b00ce08641c5821500420052001c00101ae00bc00880050005001e000802f0079001601f80048007000c00680350112004a001c001005e000c27081270079000e01b8001112a22dc003800f0006009c00f400381b6000c300801706a20a7c0bf813300ba01ec04540178246044c13e8017008d001e1b580370002225445b8027000d004e000817f000e0044084803a80130004017803d003603cc1a7400181fa00a414f8001004a002406b818302fe05dc07b80450056010c01180970746004c0e3402b805600a403280ef069e01a2015c05d0126022a004c02b0c260022015c0bd00521b24080805d01260072004c35f001100a6089812304fa005c0144025805a00c4015400184a20002004c025001100860cd8020807f0764010403ba86e002201bc5ef0011000e0018962806b000c51e403386520082018c0b3001100be0558008805b028c004402b8006370200fc003169d003e0018b46801b000c5aa40078006340a002c00317290006000800501fa0d7a002c0090156007c1af40038012001c00180ab01f9000e0018009004204840174003800600841c8802e8007000c003800501fa00840078051053e008407d805105ae003416e866902021acc06f86c9043200aa002c00301ba19a41728675001e0c3c1628383061a02940168005000600c411f400f8042014400740318042014412386b9053e0352016c021006e01443ed40038042001c028829f069e006c016800b0116000c037833704020412017c12f000d00b60ef800680570c2411f830f058a0b44053803700da490a003c007001100a611d8046804f026400440218042185406b808080430024003833a803f097c01e40098012016a00cc0c7005a015c06a40098032035c03e801f001204f408c8b3280130234010801f027a00243a780a102323fca010c0c90d12008417a808500b2015403e40218192002400f813d0722046424d401f816e04a430a80c906be007c1788391004e02d408e8020804f03240288001013e4e2c01780a1206d0086064808f00aa02ea00fc61506be03240018ff5067e021200dc0f303be05fc02e817102de0a82003c0070023035c0864007800e006c08b88b72562004200dc0070036028c1af85f716d6168c45a8107072617dc0008e05013e536c80c84b51da9001e003801f007200841828601029500862fb80a316d622dc151968e803f0bec003c051022e22d4967801f000e56a40688d16800f008400f801b00a2034403180071a85008600f801b06be00fc0318d17000f045c45b8885116a4b3c02880a30bee0a8c0819179032250b43ba82990b9605a43b1872701a612fc2618415006e198c05c87fb0fee231c3ff80070195007e02a801b81ae0b6c028800306be0a7c1b7401180360362001c00306be00260a7801100060ce417a908f25da007c010800900f9008602896dd01a1007e0a786150f7a02da00ec0bd026205da008c00306be053c30a8003211e0bd497680808007004400f8003003a044c13f8113004208840ac402190e6044c03b81a5232601440648027236e01041ad8289034e03341c68f7d060a026c01d401d853e007405e801f003a05dc002902a803b007c008801d004e19d430980dd02c63cf486891b11d4e029c0c9401d8022007c001801d0106008433a8613018603740b186b900a600a401591211d163c5c019882d23c6085484c402b8a020cb47a382ef21ae3abc053810b041e1fec3fb80d7025a1fc49138075049204f41b28012805307fc1968292804300740418021033e089c02e40218162020c8c98037003a00840f48227042a02b4852802500610086058818301e20aec07a8141214a02b40278071004a099a00ec21f2061000e00f80110daa0074151802703f6081c1458061013e000c0fa80b1004200dc05f81810f364362010d1970f360caa001c01d00221b5400f802703f60a2c04f820700c20a8c05880f3000602b43fd882510da0f641c39080803f004401086d5003a0a8c0148061062604dc14580bd013e007c3378229018a3244072815f271e030418580350152012a014c0210546007436a8011045e00ac33780c5247e492c0fa80e5005202c406080bf02f100ae01086d505460074043822f0056031c152817b019201f41c883a700bd008601090308083053c1a1402182021b2401080fe801f19cc06e800e80673c5c85a8f79220e029c29e922100650086114822f02ed0046008866b004208bc61486ae804300443358c290d5e08a408840118082094c3a780210de60084073835f022213b40ac80830021008600f874f0112423c9308c2901ce0104026802106be04442c99239042a056404e818300921c2403f82bf031900869308c2904be1c24010817e809b039c12c40498cf25354a31908e8083007c1a180890e9d00be1b5874e802301cc00880e903f20c4c0924025804a0d3c0c180bd010606643f2802f02363ccc8c9866f026e46541608485006a3da418384e1014a013424b402f804a02f404187e50332060c1a7802f1e86081c09b8f3d1e8e) (ReplayFast.packedGroup 0 0xa400085fd0296002414f834f00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38443 : (runProg 6 (evenMask 217) (s38443,get4 s38443 0) p38443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h78 h80 h87 h90 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z1001,(R Z4540 u120 120),Z1001,Z1001⟩,⟨Z1664,(R (R Z5346 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6278 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z176,Z3658,(R Z7473 u64 64),Z176⟩,⟨Z1115,(R Z4801 u8 8),Z1115,Z1115⟩,⟨Z1879,(R Z5479 u126 126),Z1879,Z1879⟩,⟨(R u49 Z2578 49),Z6819,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7667,(R u1 Z414 1)⟩,⟨Z1292,(R Z4962 u120 120),Z1292,Z1292⟩,⟨Z2049,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2049,Z2049⟩,⟨(R u87 Z2828 87),(R Z6965 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4252,Z7813,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1513,(R (R Z5235 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u107 Z2228 107),(R Z5766 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3078 u64 64),(R (R Z7293 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7386 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1026,Z4620,Z1026,Z1026⟩,⟨Z1742,Z5376,Z1742,Z1742⟩,⟨Z2482,Z6456,Z2482,Z2482⟩⟩,⟨⟨Z193,Z3715,Z7533,Z193⟩,⟨(R Z1147 u70 70),(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 Z1924 109),(R (R Z5592 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,Z6874,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z519 43),(R Z3982 u8 8),(R Z7687 u64 64),(R u43 Z519 43)⟩,⟨Z1389,Z4996,Z1389,Z1389⟩,⟨Z2084,(R Z5659 u120 120),Z2084,Z2084⟩,⟨(R Z2864 u64 64),(R Z7001 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z776,(R Z4360 u124 124),Z7838,Z776⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5254 u120 120),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2247 43),(R (R Z5812 u120 120) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3181 u64 64),(R (R Z7313 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,Z7411,(R u65 Z64 65)⟩,⟨Z1042,Z4708,Z1042,Z1042⟩,⟨Z1781,(R Z5404 u120 120),Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z6637,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3764,Z7601,(R (R Z273 u8 8) u14 14)⟩,⟨(R u87 Z1190 87),(R (R Z4873 u8 8) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1965,(R (R Z5608 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z579,(R (R Z4036 u8 8) u120 120),Z7759,Z579⟩,⟨Z1421,(R Z5034 u126 126),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5705 u124 124) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2958,(R Z7032 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4440 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1603 87),(R Z5281 u120 120),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2301 45),(R Z5845 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7430,(R u65 Z126 65)⟩,⟨Z1099,(R (R Z4749 u8 8) u126 126),Z1099,Z1099⟩,⟨Z1849,(R (R Z5438 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R (R Z6770 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3829,Z7645,(R u87 Z342 87)⟩,⟨(R Z1223 u23 23),(R (R Z4903 u8 8) u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1996,(R (R Z5624 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2754,(R Z6937 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R Z616 u80 80),(R Z4112 u124 124),Z7782,(R Z616 u80 80)⟩,⟨Z1466,(R Z5056 u126 126),Z1466,Z1466⟩,⟨Z2205,(R Z5739 u120 120),Z2205,Z2205⟩,⟨(R u43 Z3011 43),Z7086,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z980 87),(R (R (R Z4461 u26 26) u90 90) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1625,(R Z5305 u126 126),Z1625,Z1625⟩,⟨(R u109 Z2324 109),Z5972,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,(R (R Z7348 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7373 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z1005,Z4560,Z1005,Z1005⟩,⟨Z1673,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1673,Z1673⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6296,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z180,Z3675,Z7481,Z180⟩,⟨Z1125,(R (R Z4809 u8 8) u120 120),Z1125,Z1125⟩,⟨Z1885,(R Z5492 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6827,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3876,Z7673,Z459⟩,⟨(R Z1304 u90 90),(R (R Z4981 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2054,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨(R Z2834 u120 120),(R (R Z6970 u64 64) u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4280,(R Z7822 u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1517,(R (R Z5239 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2233 107),(R Z5776 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3113 45),(R (R Z7298 u16 16) u80 80),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7390 u16 16) u80 80),Z35⟩,⟨Z1030,(R Z4636 u120 120),Z1030,Z1030⟩,⟨Z1756,Z5384,Z1756,Z1756⟩,⟨(R Z2486 u80 80),Z6476,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,Z7567,(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),(R Z4840 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1936 109),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,Z6878,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z542 107),(R Z3988 u8 8),Z7723,(R u107 Z542 107)⟩,⟨Z1394,Z5005,Z1394,Z1394⟩,⟨Z2093,(R Z5677 u124 124),Z2093,Z2093⟩,⟨(R u49 Z2902 49),(R Z7005 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4423 u26 26) u90 90),Z7843,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,Z5263,Z1576,Z1576⟩,⟨(R u43 Z2251 43),(R Z5820 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3211,(R (R Z7317 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,Z7415,(R u65 Z71 65)⟩,⟨Z1067,(R Z4720 u120 120),Z1067,Z1067⟩,⟨(R u43 Z1802 43),(R (R Z5412 u120 120) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2517 113),Z6681,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3773,(R Z7611 u64 64),(R Z322 u8 8)⟩,⟨(R u87 Z1194 87),(R Z4878 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1972,(R (R Z5612 u26 26) u90 90),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z589,(R (R Z4044 u8 8) u126 126),Z7764,Z589⟩,⟨Z1431,Z5042,Z1431,Z1431⟩,⟨Z2175,Z5711,Z2175,Z2175⟩,⟨(R Z2972 u26 26),(R (R Z7036 u64 64) u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4446 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1607 87),Z5285,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2309 45),(R Z5851 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,(R (R Z7335 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7448,Z139⟩,⟨Z1103,(R Z4773 u8 8),Z1103,Z1103⟩,⟨Z1858,(R (R Z5442 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6779,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3843,Z7650,(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),(R Z4933 u120 120),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2018,(R (R (R Z5628 u26 26) u90 90) u120 120),Z2018,Z2018⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6941 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4196,Z7787,(R u45 Z633 45)⟩,⟨Z1471,Z5202,Z1471,Z1471⟩,⟨(R u43 Z2213 43),(R Z5744 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R Z7157 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z989,(R (R Z4466 u26 26) u90 90),Z989,Z989⟩,⟨Z1636,(R Z5309 u120 120),Z1636,Z1636⟩,⟨(R u109 Z2328 109),(R Z6052 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R (R Z7354 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R (R Z7377 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1009,(R Z4584 u126 126),Z1009,Z1009⟩,⟨(R Z1677 u80 80),Z5356,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6330,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z185,Z3683,(R Z7488 u64 64),Z185⟩,⟨Z1134,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1134,Z1134⟩,⟨Z1889,(R (R Z5503 u120 120) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3881,Z7678,(R u78 Z486 78)⟩,⟨Z1361,(R (R Z4985 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2061,(R (R (R (R Z5648 u26 26) u90 90) u120 120) u126 126),Z2061,Z2061⟩,⟨Z2846,(R Z6974 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R Z748 u16 16),(R Z4308 u126 126),Z7828,(R Z748 u16 16)⟩,⟨Z1523,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1523,Z1523⟩,⟨(R u107 Z2239 107),(R Z5799 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3145 109),(R (R Z7303 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z1034,(R Z4680 u120 120),Z1034,Z1034⟩,⟨Z1771,Z5391,Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6537,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z7574,(R u65 Z233 65)⟩,⟨(R u87 Z1182 87),(R Z4850 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1946,(R (R Z5600 u26 26) u90 90),Z1946,Z1946⟩,⟨(R Z2677 u120 120),(R Z6883 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4004 u8 8),Z7746,(R u107 Z551 107)⟩,⟨Z1409,(R Z5009 u124 124),Z1409,Z1409⟩,⟨(R Z2100 u120 120),Z5693,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u113 Z2934 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4430 u26 26) u90 90),(R Z7847 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5269,Z1584,Z1584⟩,⟨(R u107 Z2272 107),(R (R Z5832 u120 120) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3236 u64 64),(R (R Z7322 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7420,(R u1 Z92 1)⟩,⟨(R u87 Z1072 87),(R Z4732 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1819 107),(R Z5416 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6722 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3800,(R Z7626 u64 64),Z331⟩,⟨(R u87 Z1198 87),(R (R Z4890 u8 8) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1983,(R (R Z5616 u26 26) u90 90),Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z594,(R (R Z4070 u26 26) u90 90),Z7772,Z594⟩,⟨Z1445,Z5046,Z1445,Z1445⟩,⟨Z2196,(R Z5721 u120 120),Z2196,Z2196⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7062 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4450 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1611,Z5291,Z1611,Z1611⟩,⟨(R u109 Z2314 109),(R Z5859 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7339 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3639,Z7455,(R Z164 u8 8)⟩,⟨Z1107,(R (R Z4782 u8 8) u126 126),Z1107,Z1107⟩,⟨Z1864,(R Z5451 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z389,Z3858,Z7655,Z389⟩,⟨Z1238,Z4943,Z1238,Z1238⟩,⟨Z2029,(R (R Z5632 u26 26) u90 90),Z2029,Z2029⟩,⟨(R Z2785 u126 126),(R Z6950 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4224,Z7791,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1489,Z5207,Z1489,Z1489⟩,⟨(R u43 Z2218 43),(R Z5749 u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3047 u124 124),(R (R Z7176 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z993,Z4496,Z993,Z993⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5314 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6068 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R (R Z7358 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5368,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6384,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z189,Z3708,(R Z7511 u64 64),Z189⟩,⟨Z1143,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1143,Z1143⟩,⟨(R u45 Z1899 45),(R (R Z5588 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2639,(R Z6855 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z500,Z3885,Z7682,Z500⟩,⟨Z1383,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1383,Z1383⟩,⟨Z2077,(R (R (R Z5652 u26 26) u90 90) u126 126),Z2077,Z2077⟩,⟨Z2853,(R Z6992 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z772 u80 80),Z4326,Z7833,(R Z772 u80 80)⟩,⟨Z1547,Z5249,Z1547,Z1547⟩,⟨(R u43 Z2243 43),(R Z5804 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3153 u126 126),(R (R Z7307 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z7399,(R u1 Z43 1)⟩,⟨Z1038,(R Z4696 u120 120),Z1038,Z1038⟩,⟨Z1776,Z5396,Z1776,Z1776⟩,⟨(R u113 Z2509 113),Z6586,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3760,Z7593,(R (R Z268 u8 8) u14 14)⟩,⟨(R u87 Z1186 87),(R Z4868 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1956,(R (R (R Z5604 u26 26) u90 90) u120 120),Z1956,Z1956⟩,⟨Z2681,(R (R (R Z6901 u16 16) u70 70) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z558 107),(R Z4016 u8 8),Z7752,(R u107 Z558 107)⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5701,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2947,(R Z7027 u70 70),Z2947,Z2947⟩⟩,⟨⟨Z906,(R (R Z4435 u26 26) u90 90),(R Z7852 u64 64),Z906⟩,⟨Z1599,(R Z5275 u126 126),Z1599,Z1599⟩,⟨(R Z2294 u124 124),(R Z5837 u126 126),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3241,(R (R Z7326 u16 16) u80 80),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,Z7424,(R u65 Z116 65)⟩,⟨Z1095,(R Z4743 u8 8),Z1095,Z1095⟩,⟨Z1841,(R (R Z5434 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u49 Z2525 49),Z6733,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,Z3823,(R Z7632 u64 64),Z335⟩,⟨Z1214,(R (R Z4896 u8 8) u126 126),Z1214,Z1214⟩,⟨(R Z1992 u70 70),(R (R Z5620 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2742,(R Z6933 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z611,Z4092,Z7777,Z611⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5052 u120 120) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2201,(R Z5728 u120 120),Z2201,Z2201⟩,⟨(R u43 Z3002 43),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u87 Z969 87),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1615 87),(R Z5299 u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2319 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R (R Z7343 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z172,Z3652,(R Z7460 u64 64),Z172⟩,⟨Z1111,(R Z4789 u8 8),Z1111,Z1111⟩,⟨Z1875,(R Z5462 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6794,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3862,Z7662,(R Z402 u70 70)⟩,⟨(R Z1253 u120 120),(R (R Z4953 u26 26) u90 90),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2044,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2044,Z2044⟩,⟨Z2790,(R Z6960 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u109 Z660 109),(R Z4240 u120 120),Z7799,(R u109 Z660 109)⟩,⟨Z1500,Z5214,Z1500,Z1500⟩,⟨(R u43 Z2224 43),Z5755,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3073 u64 64),(R Z7237 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z997,Z4518,Z997,Z997⟩,⟨Z1655,(R (R Z5342 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u109 Z2356 109),(R (R Z6245 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,(R (R Z7363 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R (R Z7370 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z1002,(R Z4544 u124 124),Z1002,Z1002⟩,⟨Z1666,(R (R Z5347 u26 26) u90 90),Z1666,Z1666⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6285 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z177,Z3671,Z7475,Z177⟩,⟨Z1121,(R Z4802 u8 8),Z1121,Z1121⟩,⟨Z1880,(R Z5484 u120 120),Z1880,Z1880⟩,⟨(R u49 Z2579 49),Z6822,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7668,(R u65 Z434 65)⟩,⟨Z1293,(R Z4963 u124 124),Z1293,Z1293⟩,⟨Z2050,(R (R (R Z5641 u26 26) u90 90) u126 126),Z2050,Z2050⟩,⟨(R u87 Z2829 87),(R Z6966 u70 70),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4262 u26 26) u90 90),(R Z7814 u64 64),(R (R u78 Z720 78) u80 80)⟩,⟨Z1514,(R (R Z5236 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2229 107),(R Z5770 u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,(R (R Z7294 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z1027,Z4624,Z1027,Z1027⟩,⟨Z1749,(R Z5379 u124 124),Z1749,Z1749⟩,⟨(R Z2483 u80 80),Z6458,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z194,Z3716,Z7557,Z194⟩,⟨(R u87 Z1175 87),(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1925 109),(R (R Z5593 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,Z6875,Z2648,Z2648⟩⟩,⟨⟨(R u43 Z522 43),(R Z3984 u8 8),Z7701,(R u43 Z522 43)⟩,⟨Z1390,Z4997,Z1390,Z1390⟩,⟨Z2086,Z5662,Z2086,Z2086⟩,⟨(R Z2865 u64 64),(R Z7002 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4364 u126 126),(R Z7839 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,(R Z5255 u124 124),Z1572,Z1572⟩,⟨(R u43 Z2248 43),(R Z5813 u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3182 u64 64),(R (R Z7314 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,Z7412,(R u65 Z65 65)⟩,⟨(R Z1063 u23 23),(R (R Z4710 u120 120) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1782,(R Z5405 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6649 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3765,Z7602,Z300⟩,⟨(R u87 Z1191 87),(R (R Z4874 u8 8) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1967,(R (R Z5609 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4038 u8 8) u124 124),Z7760,(R Z586 u16 16)⟩,⟨Z1422,Z5035,Z1422,Z1422⟩,⟨Z2155,(R Z5706 u124 124),Z2155,Z2155⟩,⟨Z2960,(R (R Z7033 u64 64) u70 70),Z2960,Z2960⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4442 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1604,(R Z5282 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2306 45),(R (R Z5847 u120 120) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,(R (R Z7332 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7432,(R u65 Z127 65)⟩,⟨Z1100,(R Z4769 u8 8),Z1100,Z1100⟩,⟨Z1850,(R (R (R Z5439 u26 26) u90 90) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3830,Z7646,(R u87 Z343 87)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z4924 u26 26) u90 90),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2003,(R (R Z5625 u26 26) u90 90),Z2003,Z2003⟩,⟨Z2757,(R Z6938 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z617 u80 80),(R Z4114 u126 126),Z7783,(R Z617 u80 80)⟩,⟨Z1467,(R (R Z5195 u26 26) u90 90),Z1467,Z1467⟩,⟨Z2206,(R Z5740 u124 124),Z2206,Z2206⟩,⟨(R u43 Z3016 43),Z7112,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u87 Z981 87),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1626,Z5306,Z1626,Z1626⟩,⟨(R u109 Z2325 109),Z5976,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3326,(R (R Z7349 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7374 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1006,Z4568,Z1006,Z1006⟩,⟨(R Z1674 u80 80),(R (R Z5351 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6304,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z181,Z3677,Z7483,Z181⟩,⟨Z1128,(R (R Z4810 u8 8) u124 124),Z1128,Z1128⟩,⟨Z1886,(R Z5495 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z6828 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z463,Z3877,Z7674,Z463⟩,⟨(R Z1305 u90 90),(R (R Z4982 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2055,(R (R (R Z5645 u26 26) u90 90) u126 126),Z2055,Z2055⟩,⟨Z2841,(R Z6971 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z724,Z4296,Z7823,Z724⟩,⟨Z1518,(R (R Z5240 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2234 107),(R (R Z5783 u120 120) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),(R (R Z7300 u16 16) u80 80),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z1031,(R Z4640 u124 124),Z1031,Z1031⟩,⟨Z1768,Z5385,Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6478,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,Z7568,(R u1 Z213 1)⟩,⟨(R u87 Z1179 87),(R Z4842 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1939,(R (R Z5597 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2670,Z6879,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z545 107),(R Z3990 u8 8),(R Z7732 u64 64),(R u107 Z545 107)⟩,⟨Z1395,Z5006,Z1395,Z1395⟩,⟨(R Z2096 u120 120),Z5686,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2921 113),(R Z7006 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4424 u26 26) u90 90),Z7844,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R Z5264 u120 120),Z1578,Z1578⟩,⟨(R u43 Z2252 43),Z5822,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3232 u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3557,Z7417,(R Z87 u70 70)⟩,⟨(R Z1068 u23 23),(R (R Z4722 u124 124) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1807,(R (R Z5413 u120 120) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z6694,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3793,(R Z7617 u64 64),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1195 87),(R (R Z4879 u8 8) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1975,(R (R (R Z5613 u26 26) u90 90) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4048 u8 8),(R Z7765 u64 64),(R Z590 u16 16)⟩,⟨Z1432,(R Z5043 u120 120),Z1432,Z1432⟩,⟨Z2176,(R Z5713 u120 120),Z2176,Z2176⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z936,(R (R Z4447 u26 26) u90 90),Z936,Z936⟩,⟨Z1608,Z5286,Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R Z5854 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3300,(R (R Z7336 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7449,Z141⟩,⟨Z1104,(R Z4775 u8 8),Z1104,Z1104⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z348,Z3847,(R Z7651 u64 64),Z348⟩,⟨(R u87 Z1232 87),(R Z4934 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2020,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2020,Z2020⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6942 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4202 u26 26) u90 90),Z7788,(R u45 Z634 45)⟩,⟨Z1472,(R Z5204 u120 120),Z1472,Z1472⟩,⟨(R u43 Z2214 43),(R Z5745 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),Z7167,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z990,(R (R Z4468 u26 26) u90 90),Z990,Z990⟩,⟨(R Z1647 u64 64),(R (R Z5310 u124 124) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2329,(R Z6054 u70 70),Z2329,Z2329⟩,⟨Z3339,(R (R Z7355 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R Z7378 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z1016,Z4592,Z1016,Z1016⟩,⟨Z1678,Z5357,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z186,Z3684,Z7502,Z186⟩,⟨Z1136,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1136,Z1136⟩,⟨Z1890,(R Z5505 u120 120),Z1890,Z1890⟩,⟨Z2626,Z6849,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z492 78),Z3882,Z7679,(R u78 Z492 78)⟩,⟨Z1362,(R (R Z4986 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2063,(R (R (R Z5649 u26 26) u90 90) u120 120),Z2063,Z2063⟩,⟨Z2847,(R Z6978 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4318 u26 26) u90 90),(R Z7829 u64 64),(R Z749 u16 16)⟩,⟨Z1528,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1528,Z1528⟩,⟨(R u107 Z2240 107),(R Z5800 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3147 109),(R (R Z7304 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R (R Z7395 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1035,(R Z4684 u124 124),Z1035,Z1035⟩,⟨Z1772,(R Z5393 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6550,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7576,(R u65 Z237 65)⟩,⟨(R u87 Z1183 87),(R (R Z4855 u8 8) u120 120),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1949,(R (R Z5601 u26 26) u90 90),Z1949,Z1949⟩,⟨(R Z2678 u124 124),(R (R (R Z6885 u16 16) u70 70) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4006 u8 8),(R Z7747 u64 64),(R u107 Z554 107)⟩,⟨Z1410,Z5011,Z1410,Z1410⟩,⟨(R Z2101 u120 120),(R Z5694 u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u113 Z2937 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R (R Z4432 u26 26) u90 90),(R Z7848 u64 64),Z883⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u107 Z2273 107),(R Z5834 u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,(R (R Z7323 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,Z7421,(R u1 Z100 1)⟩,⟨(R u87 Z1082 87),(R Z4736 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1828 107),(R (R Z5431 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z6724 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z332 87),Z3816,Z7628,(R u87 Z332 87)⟩,⟨(R u87 Z1199 87),(R (R Z4892 u8 8) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1986,(R (R Z5617 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z599,(R (R Z4072 u26 26) u90 90),Z7774,Z599⟩,⟨Z1447,(R Z5048 u124 124),Z1447,Z1447⟩,⟨Z2197,(R Z5722 u124 124),Z2197,Z2197⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7064 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z960,(R (R Z4452 u26 26) u90 90),Z960,Z960⟩,⟨(R u87 Z1612 87),Z5292,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2315 109),(R (R Z5860 u124 124) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7340 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3641,Z7456,Z165⟩,⟨Z1108,(R Z4783 u8 8),Z1108,Z1108⟩,⟨Z1867,(R Z5452 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6789,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3859,Z7656,Z398⟩,⟨Z1239,Z4944,Z1239,Z1239⟩,⟨Z2032,(R (R Z5633 u26 26) u90 90),Z2032,Z2032⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6951 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4232,Z7792,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1490,(R (R Z5209 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u43 Z2221 43),(R (R Z5750 u124 124) u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3056,(R (R Z7182 u16 16) u80 80),Z3056,Z3056⟩⟩,⟨⟨Z994,(R Z4498 u120 120),Z994,Z994⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5324 u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6086 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R (R Z7360 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7383 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1021,(R Z4608 u120 120),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5369 u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6404,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3710,Z7526,Z190⟩,⟨(R Z1144 u70 70),(R (R (R Z4832 u8 8) u26 26) u90 90),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u45 Z1905 45),(R (R Z5589 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2642,(R Z6862 u64 64),Z2642,Z2642⟩⟩,⟨⟨(R u78 Z503 78),Z3886,Z7683,(R u78 Z503 78)⟩,⟨Z1384,(R (R Z4990 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2079,Z5655,Z2079,Z2079⟩,⟨Z2856,(R Z6996 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R Z773 u80 80),Z4340,Z7834,(R Z773 u80 80)⟩,⟨(R u78 Z1548 78),Z5250,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2244 43),(R Z5805 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3176,(R (R Z7308 u16 16) u80 80),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z7401,(R u1 Z44 1)⟩,⟨Z1039,(R Z4700 u124 124),Z1039,Z1039⟩,⟨Z1778,(R Z5399 u120 120),Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z6594,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3761,(R Z7596 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1187 87),(R Z4869 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1959,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,(R Z4020 u8 8),Z7754,Z559⟩,⟨Z1418,(R Z5026 u124 124),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5702 u120 120) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,(R Z7029 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4436 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1600 87),Z5277,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2298 45),(R Z5839 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R (R Z7327 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7425,(R u65 Z117 65)⟩,⟨Z1096,(R Z4745 u8 8),Z1096,Z1096⟩,⟨Z1843,(R (R Z5435 u26 26) u90 90),Z1843,Z1843⟩,⟨(R u49 Z2526 49),(R (R Z6765 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3826,Z7638,(R u87 Z336 87)⟩,⟨Z1216,(R (R (R Z4898 u8 8) u120 120) u124 124),Z1216,Z1216⟩,⟨(R Z1993 u70 70),(R (R (R Z5621 u26 26) u90 90) u120 120),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2748,(R Z6934 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z612 u80 80),Z4100,Z7778,(R Z612 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5053 u120 120),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2202,(R Z5735 u124 124),Z2202,Z2202⟩,⟨(R u43 Z3005 43),Z7068,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z970,(R (R (R Z4458 u26 26) u90 90) u124 124),Z970,Z970⟩,⟨(R u87 Z1616 87),(R Z5300 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2321 109),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R (R Z7344 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z173,Z3653,Z7464,Z173⟩,⟨Z1112,(R Z4792 u8 8),Z1112,Z1112⟩,⟨Z1876,Z5463,Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z6796,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3863,Z7663,(R (R Z403 u70 70) u80 80)⟩,⟨Z1254,Z4954,Z1254,Z1254⟩,⟨Z2046,(R (R Z5637 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2793,(R Z6961 u70 70),Z2793,Z2793⟩⟩,⟨⟨(R u78 Z703 78),(R Z4244 u124 124),Z7803,(R u78 Z703 78)⟩,⟨Z1501,Z5215,Z1501,Z1501⟩,⟨(R u43 Z2225 43),(R Z5758 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3074 u64 64),Z7283,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z998,Z4520,Z998,Z998⟩,⟨Z1658,(R (R Z5343 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u109 Z2357 109),(R (R Z6246 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R (R Z7364 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R (R Z7371 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z1003,(R Z4548 u126 126),Z1003,Z1003⟩,⟨Z1669,(R (R (R Z5348 u26 26) u90 90) u120 120),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z178,Z3672,Z7476,Z178⟩,⟨Z1122,(R Z4805 u8 8),Z1122,Z1122⟩,⟨Z1882,(R Z5485 u124 124),Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,Z7669,(R u65 Z437 65)⟩,⟨Z1296,(R (R Z4979 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2051,(R (R Z5642 u26 26) u90 90),Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R Z6967 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4264 u26 26) u90 90),(R Z7817 u64 64),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1515,(R (R Z5237 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u107 Z2230 107),(R Z5771 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3108 45),(R (R Z7295 u16 16) u80 80),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R (R Z7388 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1028,Z4628,Z1028,Z1028⟩,⟨Z1754,Z5382,Z1754,Z1754⟩,⟨(R Z2484 u80 80),Z6460,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R Z7563 u64 64),(R u1 Z195 1)⟩,⟨(R u87 Z1176 87),(R (R (R Z4837 u8 8) u26 26) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1930 109),(R (R (R Z5594 u26 26) u90 90) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,Z6876,Z2651,Z2651⟩⟩,⟨⟨(R u43 Z525 43),(R Z3985 u8 8),Z7708,(R u43 Z525 43)⟩,⟨Z1391,(R Z5000 u126 126),Z1391,Z1391⟩,⟨Z2088,Z5666,Z2088,Z2088⟩,⟨(R Z2866 u64 64),(R Z7003 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4421 u26 26) u90 90),(R Z7841 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,(R Z5256 u126 126),Z1573,Z1573⟩,⟨(R u43 Z2249 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3183,(R (R Z7315 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,Z7413,(R u65 Z69 65)⟩,⟨(R Z1064 u23 23),(R (R Z4712 u120 120) u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1784,(R Z5406 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z6673,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z315,Z3767,(R Z7604 u64 64),Z315⟩,⟨(R u87 Z1192 87),(R Z4875 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1969,(R (R Z5610 u26 26) u90 90),Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4040 u8 8) u124 124),Z7761,(R Z587 u16 16)⟩,⟨Z1423,Z5036,Z1423,Z1423⟩,⟨Z2171,(R Z5707 u126 126),Z2171,Z2171⟩,⟨(R Z2970 u26 26),(R Z7034 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z932,(R (R Z4444 u26 26) u90 90),Z932,Z932⟩,⟨Z1605,(R Z5283 u126 126),Z1605,Z1605⟩,⟨(R u45 Z2307 45),(R (R Z5848 u120 120) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3261,(R (R Z7333 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R Z7433 u64 64),(R u65 Z128 65)⟩,⟨Z1101,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1101,Z1101⟩,⟨Z1853,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z344,Z3831,Z7647,Z344⟩,⟨(R u87 Z1228 87),Z4928,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2006,(R (R Z5626 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2759,(R Z6939 u70 70),Z2759,Z2759⟩⟩,⟨⟨Z618,(R Z4116 u126 126),Z7784,Z618⟩,⟨Z1468,Z5198,Z1468,Z1468⟩,⟨(R u43 Z2210 43),(R Z5741 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3018 43),Z7114,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z982,(R (R (R Z4463 u26 26) u90 90) u126 126),Z982,Z982⟩,⟨Z1627,(R (R Z5307 u120 120) u124 124),Z1627,Z1627⟩,⟨(R u109 Z2326 109),Z5984,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R Z7375 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z1007,(R Z4576 u120 120),Z1007,Z1007⟩,⟨(R Z1675 u80 80),Z5354,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6312,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z182,Z3680,Z7484,Z182⟩,⟨Z1130,(R (R Z4811 u8 8) u126 126),Z1130,Z1130⟩,⟨Z1887,(R Z5497 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6843,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z474,Z3878,Z7675,Z474⟩,⟨Z1306,(R (R Z4983 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2057,(R (R Z5646 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2843,(R Z6972 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R Z746 u16 16),(R Z4300 u120 120),(R Z7826 u64 64),(R Z746 u16 16)⟩,⟨Z1519,(R (R Z5241 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u107 Z2237 107),(R (R Z5786 u124 124) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3121 45),(R (R Z7301 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7392 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1032,(R Z4644 u126 126),Z1032,Z1032⟩,⟨Z1769,(R Z5388 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6486,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,Z7569,(R u65 Z231 65)⟩,⟨(R u87 Z1180 87),(R (R Z4845 u8 8) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1943,(R (R Z5598 u26 26) u90 90),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6880 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z3998 u8 8) u26 26) u90 90),Z7733,(R u107 Z547 107)⟩,⟨Z1407,Z5007,Z1407,Z1407⟩,⟨(R Z2098 u120 120),(R Z5689 u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2924 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4426 u26 26) u90 90),(R Z7845 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,(R Z5265 u124 124),Z1579,Z1579⟩,⟨(R u107 Z2269 107),(R Z5825 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3234 u64 64),(R (R Z7320 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,Z7418,(R u1 Z89 1)⟩,⟨(R u87 Z1070 87),(R (R Z4724 u124 124) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1815 107),(R Z5414 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,Z3794,Z7623,Z328⟩,⟨(R u87 Z1196 87),(R (R Z4881 u8 8) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1980,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1980,Z1980⟩,⟨(R u113 Z2719 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4056,Z7766,(R Z591 u16 16)⟩,⟨Z1433,(R Z5044 u124 124),Z1433,Z1433⟩,⟨Z2177,(R Z5714 u124 124),Z2177,Z2177⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7056 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4448 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1609 87),(R Z5288 u120 120),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2311 45),(R (R Z5857 u120 120) u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z7337 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3635,(R Z7452 u64 64),Z161⟩,⟨Z1105,(R (R Z4780 u8 8) u120 120),Z1105,Z1105⟩,⟨Z1862,Z5445,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6783,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z385,Z3848,Z7652,Z385⟩,⟨(R u87 Z1233 87),(R Z4935 u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2021,(R (R (R Z5630 u26 26) u90 90) u126 126),Z2021,Z2021⟩,⟨(R Z2783 u120 120),(R Z6943 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4204 u26 26) u90 90),Z7789,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1473,(R Z5205 u124 124),Z1473,Z1473⟩,⟨(R u43 Z2216 43),Z5746,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R (R Z7174 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z991,Z4484,Z991,Z991⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5311 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6056 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R (R Z7356 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7379 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z1017,Z4596,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5362,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z6348 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z187,Z3686,Z7506,Z187⟩,⟨Z1139,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1139,Z1139⟩,⟨(R u45 Z1892 45),(R Z5508 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z6850,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z496 78),Z3883,Z7680,(R u78 Z496 78)⟩,⟨Z1365,(R (R (R Z4987 u26 26) u90 90) u120 120),Z1365,Z1365⟩,⟨Z2066,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z2066,Z2066⟩,⟨Z2850,(R Z6980 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z750,(R (R Z4320 u26 26) u90 90),(R Z7831 u64 64),Z750⟩,⟨Z1534,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1534,Z1534⟩,⟨(R u107 Z2241 107),Z5802,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3150 109),(R (R Z7305 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1036,(R Z4688 u126 126),Z1036,Z1036⟩,⟨Z1774,(R Z5394 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R Z7577 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1184 87),(R (R Z4856 u8 8) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1950,(R (R Z5602 u26 26) u90 90),Z1950,Z1950⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6886 u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4008 u8 8),Z7749,(R u107 Z556 107)⟩,⟨Z1411,Z5021,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5695 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,(R Z7023 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4433 u26 26) u90 90),(R Z7850 u64 64),(R Z904 u26 26)⟩,⟨Z1588,(R Z5273 u120 120),Z1588,Z1588⟩,⟨(R u107 Z2275 107),(R (R Z5835 u124 124) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3238,(R (R Z7324 u16 16) u80 80),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z7422 u64 64),(R u1 Z101 1)⟩,⟨(R u87 Z1083 87),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,(R (R Z5432 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6727 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z333,Z3817,(R Z7629 u64 64),Z333⟩,⟨Z1201,(R Z4893 u8 8),Z1201,Z1201⟩,⟨Z1990,(R (R Z5618 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2734,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z605,Z4076,(R Z7775 u64 64),Z605⟩,⟨Z1456,(R Z5049 u126 126),Z1456,Z1456⟩,⟨Z2199,(R Z5723 u126 126),Z2199,Z2199⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7065 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4454 u26 26) u90 90) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1613 87),(R Z5295 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2316 109),(R Z5861 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7341 u16 16) u80 80),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3642,Z7457,(R Z166 u8 8)⟩,⟨Z1109,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1109,Z1109⟩,⟨Z1870,(R Z5460 u120 120),Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6790,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3860,Z7657,(R (R Z400 u70 70) u80 80)⟩,⟨Z1241,Z4945,Z1241,Z1241⟩,⟨Z2038,(R (R (R Z5634 u26 26) u90 90) u120 120),Z2038,Z2038⟩,⟨Z2787,(R (R Z6958 u64 64) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),Z4236,(R Z7793 u64 64),(R u109 Z657 109)⟩,⟨Z1497,Z5210,Z1497,Z1497⟩,⟨(R u43 Z2222 43),(R Z5751 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3066,(R (R Z7184 u16 16) u80 80),Z3066,Z3066⟩⟩,⟨⟨Z995,(R Z4500 u120 120),Z995,Z995⟩,⟨Z1652,(R (R Z5340 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u45 Z2335 45),(R (R Z6100 u64 64) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7384 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1022,(R Z4612 u124 124),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5370 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6416,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3712,Z7527,Z191⟩,⟨(R Z1145 u70 70),(R (R (R Z4833 u8 8) u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u45 Z1910 45),(R (R Z5590 u26 26) u90 90),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2645,(R Z6868 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R Z509 u90 90),Z3926,(R Z7684 u64 64),(R Z509 u90 90)⟩,⟨Z1385,Z4993,Z1385,Z1385⟩,⟨Z2080,Z5657,Z2080,Z2080⟩,⟨Z2859,(R Z6997 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z774 u80 80),(R Z4356 u120 120),(R Z7836 u64 64),(R Z774 u80 80)⟩,⟨(R u78 Z1553 78),Z5252,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2245 43),Z5806,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3179 u64 64),(R (R Z7310 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z7406,(R u1 Z45 1)⟩,⟨Z1040,(R Z4702 u126 126),Z1040,Z1040⟩,⟨Z1779,Z5402,Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z6613,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3762,Z7599,(R (R Z271 u8 8) u14 14)⟩,⟨(R u87 Z1188 87),(R Z4871 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1962,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1962,Z1962⟩,⟨(R u49 Z2687 49),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z565,(R Z4032 u8 8),Z7755,Z565⟩,⟨Z1419,(R Z5027 u126 126),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5703 u120 120) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2952,(R (R Z7030 u64 64) u70 70),Z2952,Z2952⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4437 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1601,Z5278,Z1601,Z1601⟩,⟨(R u45 Z2299 45),(R Z5840 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3244,(R (R Z7328 u16 16) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7426,(R u65 Z118 65)⟩,⟨Z1097,(R Z4746 u8 8),Z1097,Z1097⟩,⟨Z1844,(R (R Z5436 u26 26) u90 90),Z1844,Z1844⟩,⟨(R u49 Z2527 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3827,Z7639,(R u87 Z340 87)⟩,⟨Z1219,(R (R (R Z4899 u8 8) u120 120) u126 126),Z1219,Z1219⟩,⟨(R Z1994 u70 70),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2749,(R Z6935 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R Z613 u80 80),Z4104,Z7780,(R Z613 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5054 u124 124) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2203,(R Z5736 u126 126),Z2203,Z2203⟩,⟨(R u43 Z3007 43),Z7075,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z971,(R (R (R Z4459 u26 26) u90 90) u124 124),Z971,Z971⟩,⟨Z1617,(R Z5301 u126 126),Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R (R Z5870 u120 120) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7345 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z174,Z3654,Z7469,Z174⟩,⟨Z1113,(R (R Z4795 u8 8) u120 120),Z1113,Z1113⟩,⟨Z1877,(R Z5477 u120 120),Z1877,Z1877⟩,⟨Z2574,Z6801,Z2574,Z2574⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3864,Z7665,(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1278 u26 26),Z4955,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2047,(R (R Z5638 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2795,(R Z6962 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z716 78),(R Z4246 u126 126),Z7804,(R u78 Z716 78)⟩,⟨Z1506,(R Z5218 u120 120),Z1506,Z1506⟩,⟨(R u107 Z2226 107),(R Z5764 u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3075 u64 64),(R Z7289 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z999,Z4524,Z999,Z999⟩,⟨Z1660,(R (R Z5344 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6262 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3378,(R (R Z7365 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3418,(R (R Z7372 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z1004,Z4556,Z1004,Z1004⟩,⟨(R Z1672 u80 80),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z179,Z3674,Z7479,Z179⟩,⟨Z1123,(R Z4807 u8 8),Z1123,Z1123⟩,⟨Z1884,(R Z5491 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7672 u64 64),(R u65 Z440 65)⟩,⟨(R Z1301 u90 90),(R (R Z4980 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2052,(R (R (R Z5643 u26 26) u90 90) u120 120),Z2052,Z2052⟩,⟨(R u87 Z2833 87),(R Z6968 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4268,Z7819,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1516,(R (R Z5238 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2232 107),(R Z5775 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3111 45),(R (R Z7297 u16 16) u80 80),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R (R Z7389 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1029,Z4632,Z1029,Z1029⟩,⟨Z1755,Z5383,Z1755,Z1755⟩,⟨(R Z2485 u80 80),Z6474,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3721,(R Z7566 u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1177 87),(R Z4838 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,(R Z6877 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u43 Z531 43),(R Z3987 u8 8),Z7718,(R u43 Z531 43)⟩,⟨Z1393,Z5004,Z1393,Z1393⟩,⟨Z2090,(R Z5676 u120 120),Z2090,Z2090⟩,⟨(R u49 Z2895 49),(R Z7004 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4422 u26 26) u90 90),(R Z7842 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,Z5258,Z1575,Z1575⟩,⟨(R u43 Z2250 43),(R Z5816 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3184 u64 64),(R (R Z7316 u16 16) u80 80),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,Z7414,(R u65 Z70 65)⟩,⟨(R Z1065 u23 23),(R (R Z4716 u120 120) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1789 43),Z5407,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z318,Z3769,Z7608,Z318⟩,⟨(R u87 Z1193 87),(R Z4876 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1970,(R (R Z5611 u26 26) u90 90),Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4042 u8 8) u126 126),(R Z7762 u64 64),(R Z588 u16 16)⟩,⟨Z1430,(R Z5040 u126 126),Z1430,Z1430⟩,⟨Z2174,Z5708,Z2174,Z2174⟩,⟨(R Z2971 u26 26),(R (R Z7035 u64 64) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4445 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1606 87),Z5284,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2308 45),(R (R Z5850 u124 124) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3262,(R (R Z7334 u16 16) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7440,(R u65 Z130 65)⟩,⟨Z1102,(R Z4772 u8 8),Z1102,Z1102⟩,⟨Z1856,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3842,Z7648,(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z4929,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2017,(R (R Z5627 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2779,(R Z6940 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u45 Z631 45),Z4194,(R Z7786 u64 64),(R u45 Z631 45)⟩,⟨Z1469,Z5199,Z1469,Z1469⟩,⟨(R u43 Z2212 43),Z5742,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7139,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z986,(R (R (R Z4464 u26 26) u90 90) u126 126),Z986,Z986⟩,⟨Z1630,(R (R Z5308 u120 120) u126 126),Z1630,Z1630⟩,⟨(R u109 Z2327 109),(R Z6042 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3335,(R (R Z7353 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z1008,(R Z4580 u124 124),Z1008,Z1008⟩,⟨(R Z1676 u80 80),Z5355,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6314,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z184,Z3682,(R Z7485 u64 64),Z184⟩,⟨Z1132,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1132,Z1132⟩,⟨Z1888,Z5498,Z1888,Z1888⟩,⟨(R u113 Z2616 113),Z6844,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3880,(R Z7677 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1360,(R (R Z4984 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2060,(R (R (R (R Z5647 u26 26) u90 90) u120 120) u124 124),Z2060,Z2060⟩,⟨Z2844,(R Z6973 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R Z747 u16 16),(R Z4304 u124 124),Z7827,(R Z747 u16 16)⟩,⟨Z1521,(R (R Z5242 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2238 107),(R Z5792 u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),(R (R Z7302 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R (R Z7393 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1033,Z4676,Z1033,Z1033⟩,⟨Z1770,Z5389,Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6492 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z7570,(R u65 Z232 65)⟩,⟨(R u87 Z1181 87),(R (R Z4847 u8 8) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1944,(R (R Z5599 u26 26) u90 90),Z1944,Z1944⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6882 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4000 u8 8) u26 26) u90 90),Z7744,(R u107 Z548 107)⟩,⟨Z1408,(R Z5008 u120 120),Z1408,Z1408⟩,⟨(R Z2099 u120 120),(R Z5690 u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2928 113),(R Z7012 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4428 u26 26) u90 90),Z7846,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R u107 Z2270 107),(R Z5830 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3235 u64 64),(R (R Z7321 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z7419,(R u1 Z91 1)⟩,⟨(R u87 Z1071 87),(R Z4728 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1818 107),(R (R Z5415 u124 124) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z6716 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3799,Z7625,(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),(R (R Z4885 u8 8) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1981,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z593,Z4062,(R Z7768 u64 64),Z593⟩,⟨Z1444,(R Z5045 u126 126),Z1444,Z1444⟩,⟨Z2178,Z5718,Z2178,Z2178⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7061 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4449 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1610,(R Z5290 u126 126),Z1610,Z1610⟩,⟨(R u45 Z2312 45),(R (R Z5858 u120 120) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z7338 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3637,Z7453,(R Z162 u8 8)⟩,⟨Z1106,(R (R Z4781 u8 8) u124 124),Z1106,Z1106⟩,⟨Z1863,(R Z5450 u120 120),Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6786,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3854,Z7654,Z386⟩,⟨(R u87 Z1235 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2026,(R (R Z5631 u26 26) u90 90),Z2026,Z2026⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6945 u64 64) u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R Z7790 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1477,(R Z5206 u126 126),Z1477,Z1477⟩,⟨(R u43 Z2217 43),(R (R Z5747 u120 120) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),(R (R Z7175 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z992,Z4492,Z992,Z992⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5312 u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6066 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R (R Z7357 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7381 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1018,Z4600,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5367,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2456 u64 64),Z6356,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z188,Z3707,Z7507,Z188⟩,⟨(R Z1142 u70 70),(R (R (R Z4830 u8 8) u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u45 Z1898 45),(R (R Z5587 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2633,Z6851,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z498 78),Z3884,(R Z7681 u64 64),(R u78 Z498 78)⟩,⟨Z1371,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1371,Z1371⟩,⟨Z2076,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2076,Z2076⟩,⟨Z2852,(R (R Z6981 u64 64) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z767,Z4324,(R Z7832 u64 64),Z767⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5246 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨Z2242,(R Z5803 u120 120),Z2242,Z2242⟩,⟨(R u109 Z3151 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z1037,Z4692,Z1037,Z1037⟩,⟨Z1775,(R Z5395 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6553,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3759,Z7584,(R Z244 u70 70)⟩,⟨(R u87 Z1185 87),(R (R Z4857 u8 8) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1955,(R (R Z5603 u26 26) u90 90),Z1955,Z1955⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6892 u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4012 u8 8),Z7750,(R u107 Z557 107)⟩,⟨Z1412,Z5022,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5696 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2946,(R (R Z7026 u64 64) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4434 u26 26) u90 90),(R Z7851 u64 64),(R Z905 u26 26)⟩,⟨Z1591,(R Z5274 u124 124),Z1591,Z1591⟩,⟨(R u107 Z2277 107),(R Z5836 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3239,(R (R Z7325 u16 16) u80 80),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3599,Z7423,(R u65 Z115 65)⟩,⟨Z1093,(R Z4742 u8 8),Z1093,Z1093⟩,⟨Z1837,(R (R Z5433 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3818,(R Z7631 u64 64),(R u87 Z334 87)⟩,⟨Z1212,(R (R Z4894 u8 8) u120 120),Z1212,Z1212⟩,⟨(R Z1991 u70 70),(R (R Z5619 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2736,(R Z6932 u70 70),Z2736,Z2736⟩⟩,⟨⟨Z607,Z4088,Z7776,Z607⟩,⟨(R Z1460 u90 90),Z5050,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2200,Z5724,Z2200,Z2200⟩,⟨Z2999,(R (R Z7066 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4456 u26 26) u90 90) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1614,(R Z5296 u126 126),Z1614,Z1614⟩,⟨(R u109 Z2317 109),(R Z5862 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3649,Z7458,(R Z167 u8 8)⟩,⟨Z1110,(R Z4788 u8 8),Z1110,Z1110⟩,⟨Z1873,(R Z5461 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z6792 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3861,(R Z7659 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨Z1244,Z4946,Z1244,Z1244⟩,⟨Z2043,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2043,Z2043⟩,⟨Z2789,(R Z6959 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R u109 Z659 109),(R Z4238 u120 120),(R Z7795 u64 64),(R u109 Z659 109)⟩,⟨Z1499,Z5211,Z1499,Z1499⟩,⟨(R u43 Z2223 43),Z5754,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,(R Z7226 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z996,(R Z4508 u126 126),Z996,Z996⟩,⟨Z1653,(R (R Z5341 u26 26) u90 90),Z1653,Z1653⟩,⟨(R u45 Z2337 45),(R (R Z6242 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3372,(R (R Z7362 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7385 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1023,(R Z4616 u126 126),Z1023,Z1023⟩,⟨Z1731,Z5372,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z192,Z3713,Z7532,Z192⟩,⟨(R Z1146 u70 70),(R (R (R (R Z4834 u8 8) u26 26) u90 90) u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1918 109),(R (R Z5591 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,(R Z6873 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z512,(R Z3976 u8 8),(R Z7686 u64 64),Z512⟩,⟨Z1388,Z4994,Z1388,Z1388⟩,⟨Z2082,Z5658,Z2082,Z2082⟩,⟨(R Z2861 u64 64),(R (R Z7000 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4358 u124 124),Z7837,(R Z775 u80 80)⟩,⟨(R u78 Z1559 78),Z5253,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2246 43),(R (R Z5811 u120 120) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3180 u64 64),(R (R Z7311 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R Z7410 u64 64),(R u65 Z63 65)⟩,⟨Z1041,(R Z4704 u126 126),Z1041,Z1041⟩,⟨Z1780,Z5403,Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z6625 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3763,Z7600,(R Z272 u14 14)⟩,⟨(R u87 Z1189 87),(R (R Z4872 u8 8) u120 120),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1964,(R (R Z5607 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z573,(R (R Z4034 u8 8) u120 120),(R Z7758 u64 64),Z573⟩,⟨Z1420,(R Z5033 u124 124),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5704 u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2957,(R Z7031 u70 70),Z2957,Z2957⟩⟩,⟨⟨Z921,(R (R Z4438 u26 26) u90 90),Z921,Z921⟩,⟨Z1602,Z5279,Z1602,Z1602⟩,⟨(R u45 Z2300 45),(R Z5841 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3246,(R (R Z7330 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7429,(R u65 Z125 65)⟩,⟨Z1098,(R (R Z4747 u8 8) u120 120),Z1098,Z1098⟩,⟨Z1847,(R (R Z5437 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z341,Z3828,Z7644,Z341⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R (R Z4901 u8 8) u124 124) u126 126),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R Z1995 u70 70),(R (R (R Z5623 u26 26) u90 90) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2750,(R Z6936 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z614 u80 80),(R Z4108 u120 120),(R Z7781 u64 64),(R Z614 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5055 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2204,Z5738,Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z7079,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u87 Z979 87),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1618 87),Z5302,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2323 109),(R (R Z5872 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,(R (R Z7347 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3656,Z7471,Z175⟩,⟨Z1114,(R (R (R Z4800 u8 8) u26 26) u90 90),Z1114,Z1114⟩,⟨Z1878,(R Z5478 u124 124),Z1878,Z1878⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3866,(R Z7666 u64 64),(R u1 Z411 1)⟩,⟨(R Z1279 u26 26),Z4959,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2048,(R (R (R Z5639 u26 26) u90 90) u120 120),Z2048,Z2048⟩,⟨(R Z2809 u23 23),(R Z6963 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4248 u126 126),Z7808,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨(R u107 Z2227 107),(R Z5765 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3077 u64 64),(R Z7291 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1000,Z4532,Z1000,Z1000⟩,⟨Z1662,(R (R Z5345 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u109 Z2360 109),(R (R Z6277 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3382,(R (R Z7366 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38443 ok38443)
