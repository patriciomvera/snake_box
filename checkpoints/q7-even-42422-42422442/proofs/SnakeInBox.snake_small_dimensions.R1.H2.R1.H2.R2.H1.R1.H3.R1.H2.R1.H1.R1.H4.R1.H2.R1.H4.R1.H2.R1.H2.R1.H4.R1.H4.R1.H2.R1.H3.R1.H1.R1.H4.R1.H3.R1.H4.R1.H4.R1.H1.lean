import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s39326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 1044925280483213348) (lf 57349)) (node (lf 10846928731713944436742) (lf 1080987066810892384) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172896167502018) (lf 9298086854736732602422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 140752455073840) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3293515) (lf 1153025970828460092) (lf 110512261111943)) (node (lf 103915460059277) (lf 8265060162915189489688) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556295) (lf 8855392030659290234956) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 6936606350433440595976) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 9298077834343338311710) (lf 16308953267) (lf 16308953267)) (node (lf 1630359) (lf 1004406080392364044) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 8707908112678497615880) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805797013) (lf 138551552737404) (lf 10805797013) (lf 10805797013)) (node (lf 1548461) (lf 900819992575541302) (lf 1548461) (lf 1548461)) (node (lf 2089183) (lf 1004396186398179364) (lf 2089183) (lf 2089183)) (node (lf 141304224768237) (lf 140748495519780) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1335435) (lf 3211559) (lf 140748628885542) (lf 1335435)) (node (lf 26940786663461) (lf 7526983234382605828120) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028805) (lf 9298059838636526469184) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 129757338239032) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033517067) (lf 3539297) (lf 5033517067) (lf 5033517067)) (node (lf 8707709974640019669132) (lf 9372026936926361485336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583932489) (lf 9298239990318203011150) (lf 7583932489) (lf 7583932489)) (node (lf 140203907735783) (lf 792721504474628104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 878301993499017246) (lf 14295441557) (lf 14295441557)) (node (lf 1098981675118133396) (lf 900814494748966952) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15101272217) (lf 1004396184921784334) (lf 15101272217) (lf 15101272217)) (node (lf 2007253) (lf 87970325921804) (lf 2007253) (lf 2007253))) (node (node (lf 990895282450497676) (lf 927848738507571264) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691372703) (lf 927851485944463432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 950362886608748582) (lf 1925349) (lf 1925349)) (node (lf 141304358985975) (lf 96767761121328) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 1153025969620500522) (lf 9463472261)) (node (lf 31339370061833) (lf 819749700382408728) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044953874296258696) (lf 9371900858127027437632) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846266603) (lf 140750105501756) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758472325) (lf 3342701) (lf 13758472325) (lf 13758472325)) (node (lf 16040583339) (lf 918828892587393054) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632900) (lf 122606285029384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 6494001586253917896712) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671546503) (lf 819747494782369827) (lf 10671546503) (lf 10671546503)) (node (lf 855784546461073558) (lf 9371765736944066543656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 1004393986301149204) (lf 2056415) (lf 2056415)) (node (lf 17249001717) (lf 1153025967607234572) (lf 17249001717) (lf 17249001717))) (node (node (lf 10805829785) (lf 1080973874818842696) (lf 10805829785) (lf 10805829785)) (node (lf 1441187619047702584) (lf 1008922876307046484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1004406082405629994) (lf 7315726437) (lf 7315726437)) (node (lf 17249067233) (lf 129753110380600) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 8781695110963702595632) (lf 11208302727)) (node (lf 1044931881915957412) (lf 9371765728147973521432) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7315496973) (lf 9298086864632337252424) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 1099005866588143720) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3288457229) (lf 3416479) (lf 3288457229) (lf 3288457229)) (node (lf 7583834161) (lf 7527136360068471586846) (lf 7583834161) (lf 7583834161)) (node (lf 778263) (lf 1099000913752653832) (lf 778263) (lf 778263)) (node (lf 141303419314353) (lf 1153019370268934152) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119307280490633) (lf 100067101401142) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094058539) (lf 8855355982071061905448) (lf 4094058539) (lf 4094058539)) (node (lf 15101305045) (lf 116009886548010) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 1153024868229808142) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1004400585250062384) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 140753327358060) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 8707709969688055742500) (lf 155659)) (node (lf 10847144912192639614982) (lf 1144037461594194016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 9298113876334496874550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040680) (lf 950367285460631602) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261243017) (lf 3490133) (lf 8707908141265799938108) (lf 110512261243017)) (node (lf 130304007577765) (lf 7822347312344609701912) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998050958) (lf 9298167931624653324364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298226494919463764140) (lf 6051171642093026263048) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243006692703223812) (lf 927848735823216664) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443220147) (lf 8265096195010743402526) (lf 16443220147) (lf 16443220147)) (node (lf 6510288981) (lf 1004410478438940684) (lf 6510288981) (lf 6510288981)) (node (lf 1675407238955302996) (lf 1153055654153191432) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 12684845205) (lf 918841538581725238) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 1080963977670688822) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 1004406082002976804) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445872513900345131228) (lf 1044926383753330726) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 1153025969352065062) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 8855148807692109463576) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527523827993837576) (lf 8265060184905422045248) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145129) (lf 17181696056) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 11879669903) (lf 7084306415907579953182) (lf 11879669903) (lf 11879669903)) (node (lf 925773) (lf 9298167936022699835476) (lf 925773) (lf 925773)) (node (lf 17114734831) (lf 855771899257929736) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408773) (lf 918841536971112478) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 1008900885806055464) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 122605076414478) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 140748226920460) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399830) (lf 1080969474624847936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 1135017068803883080) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 1044957720237375526) (lf 1925351) (lf 1925351)) (node (lf 141304358887615) (lf 1044931881311469616) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1044931877552980016) (lf 10000375941)) (node (lf 89464347790445215167578120) (lf 927836091439497240) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99740291179273090748661770) (lf 9298239982621621616704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 1004410481794383934) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 1080958479173025822) (lf 16040386703) (lf 16040386703)) (node (lf 134704470204565) (lf 1004396184519131144) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 8781397851398063046664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 918841537642201128) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 7822284270745919422504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 1004399483859370004) (lf 1728667) (lf 1728667)) (node (lf 17248985305) (lf 765699907113009166) (lf 17248985305) (lf 17248985305))) (node (node (lf 123705863954585) (lf 1144024269602144328) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 1080987067414872160) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 1004410480452206634) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 882808891795603516) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8707709977384637136946) (lf 13355835527)) (node (lf 1044931881915941000) (lf 7822284261949826400280) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306960629957) (lf 9298113886230101524552) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1099008065611399276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 401423) (lf 3359103) (lf 401423) (lf 401423)) (node (lf 16174686381) (lf 9298023791147809767454) (lf 16174686381) (lf 16174686381)) (node (lf 1777875) (lf 122606285062156) (lf 1777875) (lf 1777875)) (node (lf 1153054011731837104) (lf 1044909887320424456) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 972865490711134356) (lf 112161730093132) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11585104751533025017882) (lf 9298086847040151207976) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 14832804045) (lf 122607493185586) (lf 14832804045) (lf 14832804045)) (node (lf 17114816755) (lf 792721505279934484) (lf 17114816755) (lf 17114816755))) (node (node (lf 1315106069458231330) (lf 1008919579315667022) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630403) (lf 8855337975369133785142) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1004406082808283184) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178761) (lf 6936723459416915230756) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1153049058962374692) (lf 1204357)) (node (lf 100616656707719) (lf 1144046257687216240) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893181639) (lf 9298239977124063477814) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960214593576) (lf 140752455090226) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454317793297612932) (lf 3359067) (lf 9003074060844199149628) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 9371873814539030609944) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583948877) (lf 9372081008709192351820) (lf 7583948877) (lf 7583948877)) (node (lf 69826572574799) (lf 639585917635510280) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876947) (lf 1080953530968047640) (lf 10268876947) (lf 10268876947)) (node (lf 12684927125) (lf 8855446048566051340318) (lf 12684927125) (lf 12684927125)) (node (lf 6510288921) (lf 1098994316951322636) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576213) (lf 6272532573176966791180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832377997) (lf 1008906383028650038) (lf 14832377997) (lf 14832377997)) (node (lf 35738356211743) (lf 918839888643194944) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564941984) (lf 1062972118612672548) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 801734202898137130) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 792726996664057898) (lf 2483101701)) (node (lf 57728185999399) (lf 6715371531134182948888) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1004410481660166204) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 16040468647) (lf 7822176178857304195102) (lf 16040468647) (lf 16040468647)) (node (lf 925793) (lf 9372081013107238862932) (lf 925793) (lf 925793)) (node (lf 17114718439) (lf 140748226887688) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080563219) (lf 1008913529518686238) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123407855654) (lf 7084369471799921393704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007643) (lf 950367283044712462) (lf 1007643) (lf 1007643)) (node (lf 2089207) (lf 1153018271025725452) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 927851485340483656) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 1080976072298594380) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 140749300826160) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3227961) (lf 8560136023695180660784) (lf 13221666949)) (node (lf 97318121824393) (lf 1135001674298916888) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772278987) (lf 7822338331533634011208) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1099000917376532542) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 3228021) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071953479747289230) (lf 7379517371482252951582) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9002984002601856041108) (lf 122604673761288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 6936741458422261956616) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988180) (lf 1008913530189774888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 9371810772940340330536) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 1004410478975811604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999134952) (lf 846764700405825550) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 15101075617) (lf 954875276826345539) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 1144046258291196016) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852564517) (lf 1062972119015325738) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 1098981673909780540) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3195205) (lf 882808885621522488) (lf 1122313)) (node (lf 15772000427) (lf 9371810764144247308312) (lf 15772000427) (lf 15772000427)) (node (lf 990904631520952460) (lf 9371954905720602493000) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 140753864745076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 401417) (lf 3506559) (lf 401417) (lf 401417)) (node (lf 106114751766697) (lf 8265042151815214858270) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 1004396184787566604) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 140746615619592) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 116561320181844) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 9371900844932887904296) (lf 8389140541) (lf 8389140541)) (node (lf 1810637) (lf 122608164274236) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 8707709960891962720276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 95119098552453) (lf 1135020368882270286) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1004410480854859824) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 765702100364902436) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 8560081975002093977638) (lf 1204359)) (node (lf 15503515783) (lf 774706007527112728) (lf 15503515783) (lf 15503515783)) (node (lf 13893165191) (lf 7600959383852160712768) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 116011630624824) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 3408225) (lf 8781713156148537688168) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 8855446045267516456984) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096335) (lf 9371900865823608832078) (lf 7584096335) (lf 7584096335)) (node (lf 13503584177088541540430) (lf 666607515399782408) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10268876933) (lf 878294296917508126) (lf 10268876933) (lf 10268876933)) (node (lf 103366039732372) (lf 9372026940224896368670) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777877) (lf 122606285078542) (lf 1777877) (lf 1777877)) (node (lf 16980549845) (lf 7010402336126691033100) (lf 16980549845) (lf 16980549845))) (node (node (lf 846764701211852940) (lf 1135014320695902262) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341879) (lf 1080969475228827712) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 950352991003951142) (lf 876647) (lf 876647)) (node (lf 14093884496544902398014) (lf 1044928582776586282) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 1044928579018096682) (lf 4630618117)) (node (lf 57727649128485) (lf 7822176175558769311768) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874296258756) (lf 9371873836529263165504) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960523) (lf 1062972120223285308) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988683) (lf 3195245) (lf 11610988683) (lf 11610988683)) (node (lf 12819194023) (lf 9371702681051725103134) (lf 12819194023) (lf 12819194023)) (node (lf 1990867) (lf 9372081028500401651824) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 6936714436824497684488) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 1144003926154002462) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841239) (lf 7822239234749645635624) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810635) (lf 1071979316391034894) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1153024868095590412) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843104918) (lf 954873077803057219) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260913) (lf 1008919577772163150) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 950357389318963242) (lf 1990819) (lf 1990819)) (node (lf 17249067261) (lf 1071954578587369522) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 8707718983484380266544) (lf 2617368583)) (node (lf 128104984289445) (lf 7822239225953552613400) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996997) (lf 9371864833728054919240) (lf 5167996997) (lf 5167996997)) (node (lf 13429788193594314408036) (lf 1098994320709419076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 8855256897381701435422) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 1044957718224109576) (lf 729111) (lf 729111)) (node (lf 141303419363505) (lf 7010555456314998652936) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929301) (lf 1135014319756378152) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405154423445192728) (lf 9298059825442386935848) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389402717) (lf 1098994317488193556) (lf 8389402717) (lf 8389402717)) (node (lf 140753864818904) (lf 6936768483318561112078) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 352291) (lf 1080976073842098252) (lf 352291) (lf 352291)) (node (lf 9445602264933595480224) (lf 7600923349557583544374) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638241477) (lf 1099000916034355242) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1062977066146562152) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 140750642249784) (lf 40134926082057)) (node (lf 97318390292621) (lf 9298059816646293913624) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097415308) (lf 7822347340931912024140) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 6124949611188743929864) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 878294296514854936) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863656) (lf 7600977379558972555294) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1827015) (lf 1004400582834143244) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 1153024867827154952) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 131952939393136) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9298239969427482083368) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 134155385176180) (lf 1040479) (lf 1040479)) (node (lf 14020088513050138345532) (lf 792723705108496420) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611185285) (lf 1080980471888609364) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1071979318672736304) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 7010555471708161441828) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 1071946878650089508) (lf 90117)) (node (lf 10847144912192706764834) (lf 1080987068958376032) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7822338331541218279556) (lf 9371873831031705026614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 116010422566962) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325701) (lf 3375445) (lf 8560172059089269456956) (lf 92919001325701)) (node (lf 130303739125901) (lf 8855355973274968883224) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717199) (lf 9298113888429124780108) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167084) (lf 7010393326728413020168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 900809545872900120) (lf 1220629) (lf 1220629)) (node (lf 1089971177395601554) (lf 9371864810638310735902) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023575) (lf 950363984375562252) (lf 2023575) (lf 2023575)) (node (lf 68727329300565) (lf 8781695088973470040072) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10805797005) (lf 864791194952532022) (lf 10805797005) (lf 10805797005)) (node (lf 16980091053) (lf 927841590339813430) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 1004399484933111844) (lf 1826975) (lf 1826975)) (node (lf 141304224768189) (lf 792724804620124198) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597579) (lf 3227943) (lf 8560136018197622521894) (lf 1597579)) (node (lf 31338833174565) (lf 7600770210677578252312) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 9371846814931498893376) (lf 4899512329) (lf 4899512329)) (node (lf 15638241449) (lf 134154579509304) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 9372080980121890029592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 630857) (lf 9372026966613175435342) (lf 630857) (lf 630857)) (node (lf 132507192058063) (lf 801728703729385480) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220741) (lf 878307491057238046) (lf 1220741) (lf 1220741)) (node (lf 134153036398740) (lf 918828893258481704) (lf 134153036398740) (lf 134153036398740)) (node (lf 1777865) (lf 950356287928270862) (lf 1777865) (lf 1777865)) (node (lf 16980549861) (lf 846764700271607820) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282853150860) (lf 954870336271843392) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200686117047) (lf 954873083708735560) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 1004406082137194534) (lf 1990885) (lf 1990885)) (node (lf 141304358985967) (lf 846773497706807344) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 1153019372953288752) (lf 10000343173)) (node (lf 57728186064937) (lf 864785696656195608) (lf 57728186064937) (lf 57728186064937)) (node (lf 1044953874296242312) (lf 8855446067257749012544) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 140751649865788) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3162479) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040419471) (lf 927836091842150430) (lf 16040419471) (lf 16040419471)) (node (lf 102762089264516544363790356) (lf 1004392885984198664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 747672308692598792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 819747502097350696) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 7379562412976084877352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 950352989795991572) (lf 1826971) (lf 1826971)) (node (lf 16577896681) (lf 1153052355886694412) (lf 16577896681) (lf 16577896681))) (node (node (lf 12953329823) (lf 1135017068199903304) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047702576) (lf 1080980470345105492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 950363986388828202) (lf 7852597349) (lf 7852597349)) (node (lf 17249067201) (lf 130852622024760) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1153049059767681072) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 7379562404179991855128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 9371873840927309676616) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1099005867393450088) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 122893) (lf 3441021) (lf 122893) (lf 122893)) (node (lf 1369155863667154984) (lf 7600923336363444011038) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 974919) (lf 140752454746120) (lf 974919) (lf 974919)) (node (lf 1153054011731837160) (lf 846751500763332616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307817394313) (lf 107214598930486) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094058523) (lf 9298077839840896450600) (lf 4094058523) (lf 4094058523)) (node (lf 15101305037) (lf 122606956314666) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 8560145012202737745934) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 1008919572671741987) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9371810780636921724982) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 116010288349232) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 140753461575790) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 1153024869706203172) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 1144037463741677664) (lf 12282306727) (lf 12282306727)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1004410480989077554) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 756688309476966532) (lf 3539285) (lf 8781695117560772362300) (lf 756688309476966532)) (node (lf 103915728511117) (lf 8265069170114444247064) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978770998018190) (lf 9371954907919625748556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007367613317292) (lf 6124958618387998687240) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1243039678052057092) (lf 954870333587488792) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12013838485) (lf 8855392005370522796062) (lf 12013838485) (lf 12013838485)) (node (lf 5973385289) (lf 1044957718492545036) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 720654015100207116) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805747853) (lf 927848737836482614) (lf 10805747853) (lf 10805747853)) (node (lf 4362592311) (lf 1135007173199233078) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 1004407181514620964) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445872513900345131196) (lf 1062940782262845478) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3457321) (lf 8707908129171172032550) (lf 1089541)) (node (lf 26940786663433) (lf 9297870665461944008728) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 8855355995265201438784) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 950363987596787772) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 16040468651) (lf 7379454321087469649950) (lf 16040468651) (lf 16040468651)) (node (lf 7584096329) (lf 9371954912317672259668) (lf 7584096329) (lf 7584096329)) (node (lf 16175194319) (lf 882793497022201864) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 927848736225869854) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 1080958479844114472) (lf 34638441930791) (lf 34638441930791)) (node (lf 761883) (lf 950362884998135822) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 792710503989641228) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1144024268058640456) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1062965521677123622) (lf 1990887) (lf 1990887)) (node (lf 140204578824383) (lf 1062946279820984368) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 1062946276330897456) (lf 11074117765)) (node (lf 97318121824421) (lf 954857689203769368) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 9372026958916594040896) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 1044957721847988286) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080497675) (lf 3342703) (lf 2080497675) (lf 2080497675)) (node (lf 16040583311) (lf 1135001674701570078) (lf 16040583311) (lf 16040583311)) (node (lf 9003002018649834406084) (lf 950356287525617672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194609) (lf 1153012773199069192) (lf 7584194609) (lf 7584194609))) (node (node (lf 31337759285257) (lf 927848736896958504) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 8265006128515753967656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 122605479067668) (lf 2056395) (lf 2056395)) (node (lf 16443580633) (lf 792721504877281294) (lf 16443580633) (lf 16443580633))) (node (node (lf 123708011454623) (lf 927853686511222860) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 1135030262943416416) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 1044951123436044330) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 1044938478381236284) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 1153024870645727282) (lf 11208417415)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9371900862525073948744) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1099008066416705644) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288440841) (lf 3383707) (lf 3288440841) (lf 3288440841)) (node (lf 12953460905) (lf 9371810767442782191646) (lf 12953460905) (lf 12953460905)) (node (lf 1827033) (lf 1004392886252634124) (lf 1827033) (lf 1827033)) (node (lf 1153054011731804336) (lf 1062924286098341896) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 972861642219094152) (lf 112163273670732) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104751533024952346) (lf 9371873823335123632168) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 16980353237) (lf 14161281080) (lf 16980353237) (lf 16980353237)) (node (lf 17114816747) (lf 846764700808478740) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348921001831055364) (lf 1080977171206242382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 9298059833138968330294) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 950363986791481392) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 792724797640802342) (lf 1335429)) (node (lf 127005875314855) (lf 1144046259834699888) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 9372026953419035902006) (lf 15503794375) (lf 15503794375)) (node (lf 16175145191) (lf 116011093688376) (lf 16175145191) (lf 16175145191))) (node (node (lf 900812294652502150) (lf 3391835) (lf 1153051259596275772) (lf 900812294652502150)) (node (lf 130304812884133) (lf 8855392002071987912728) (lf 130304812884133) (lf 130304812884133)) (node (lf 647245) (lf 8265096221399022469198) (lf 647245) (lf 647245)) (node (lf 13503584177088541573222) (lf 6936615357632695353352) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117108257235091) (lf 1080971123154092056) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443220133) (lf 9298167906335885885470) (lf 16443220133) (lf 16443220133)) (node (lf 5973286937) (lf 1099000914021089292) (lf 5973286937) (lf 5973286937)) (node (lf 16980549875) (lf 6493893502061884063756) (lf 16980549875) (lf 16980549875))) (node (node (lf 14832607393) (lf 1008913531129298998) (lf 14832607393) (lf 14832607393)) (node (lf 69823350956087) (lf 927847087897952320) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 1071979317867429924) (lf 843877) (lf 843877)) (node (lf 9445872510601273245884) (lf 93469226237994) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 6936768498711723900970) (lf 4630585349)) (node (lf 57727112241161) (lf 7084306412609045069848) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8265069192104676802624) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1044951124644003900) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819243151) (lf 8264898036627138740254) (lf 12819243151) (lf 12819243151)) (node (lf 696403) (lf 9298240000213807661152) (lf 696403) (lf 696403)) (node (lf 16040911055) (lf 6125057697579801018376) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691241495) (lf 1080953531370700830) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 7379517376979811090472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1004410478573158414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023655) (lf 1153019370537369612) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282391) (lf 927851487487967304) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 1135019267827138636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925315) (lf 140752454991910) (lf 1925315) (lf 1925315)) (node (lf 9445881521099197104318) (lf 846774597218435122) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 8707709976285125509168) (lf 13221798021)) (node (lf 128104984289447) (lf 1144008873553674264) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893197963) (lf 8265060189303468556360) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 140752455188542) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706443) (lf 3277173) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369614) (lf 7527091324072197799966) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9003002017000365523092) (lf 950362884595482632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 6567833598545164107784) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252196339615170568) (lf 1080956277062172707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 7527172394363048755240) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 1044957719029415956) (lf 1810525) (lf 1810525)) (node (lf 140753999134936) (lf 140748226936846) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1008911880453079192) (lf 954875284275494988) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305052832) (lf 1144052855360962684) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778560549) (lf 1071972721200316458) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 140750106132540) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2751668233) (lf 3227973) (lf 1062952873400696888) (lf 2751668233)) (node (lf 15771984011) (lf 7600959361861928157208) (lf 15771984011) (lf 15771984011)) (node (lf 1062962225558880396) (lf 9298239987019668127816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 5239505895649074839560) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225005487863463944) (lf 3539327) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 132503030833321) (lf 8855337962174994251806) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728711) (lf 950356287794053132) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 7231970428395444469768) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080595979) (lf 123156846370912) (lf 2080595979) (lf 2080595979)) (node (lf 173731159212093) (lf 8855446054063609479208) (lf 173731159212093) (lf 173731159212093)) (node (lf 2072797) (lf 116011228725310) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 1153024868632461332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692598437) (lf 1144027568137027662) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1044957720908464176) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 6936741473815424745508) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1153018272770555942) (lf 1335431)) (node (lf 127005875298439) (lf 6715326495137909162008) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503777927) (lf 7822320312737077985344) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 122608700391480) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 3440993) (lf 1153052362060709992) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 9298167903037351002136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794703) (lf 8855446074954330406990) (lf 794703) (lf 794703)) (node (lf 140203907735787) (lf 738678308946083848) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253525) (lf 94568940027934) (lf 1253525) (lf 1253525)) (node (lf 134153036513444) (lf 9372080983420424912926) (lf 134153036513444) (lf 134153036513444)) (node (lf 14564368537) (lf 1004392886386851854) (lf 14564368537) (lf 14564368537)) (node (lf 2072821) (lf 1152999579327774732) (lf 2072821) (lf 2072821))) (node (node (lf 990879889287708812) (lf 1144021519950659638) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341855) (lf 1135012670757371968) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 1004396186532397094) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 1071950180540858410) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 8560136020396645777450) (lf 2483200005)) (node (lf 31338833158153) (lf 8264898033328603856920) (lf 31338833158153) (lf 31338833158153)) (node (lf 972888033719779464) (lf 8265096213702441074752) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960491) (lf 1071972722408276028) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758472331) (lf 3244397) (lf 13758472331) (lf 13758472331)) (node (lf 11476983951) (lf 819749700785061918) (lf 11476983951) (lf 11476983951)) (node (lf 1728659) (lf 1004379691844468744) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 8560027915313891016712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 1144021518340046878) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 8264961092519480180776) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1098994317085540366) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 8560145011103226118156) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356228145) (lf 1080977171810222158) (lf 35738356228145) (lf 35738356228145)) (node (lf 1597603) (lf 116009885696042) (lf 1597603) (lf 1597603)) (node (lf 141304359002353) (lf 103364830920760) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 1153025970023153712) (lf 4765048839)) (node (lf 128104447385737) (lf 8264961083723387158552) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 7822347338732888768584) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 1099000917779185732) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892837519) (lf 3219847) (lf 13892837519) (lf 13892837519)) (node (lf 4362477609) (lf 9297978755151535980574) (lf 4362477609) (lf 4362477609)) (node (lf 680007) (lf 1062972116733624328) (lf 680007) (lf 680007)) (node (lf 141303419347177) (lf 8560081958509419560968) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84122774184073) (lf 1144021519011135528) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937216536) (lf 7600977385056530694184) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6241820749) (lf 140752454844436) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 1153018271159943182) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 1153027620231053472) (lf 7822284278442500816950) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15638241445) (lf 140751649718314) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 1071984265401319528) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3342663) (lf 140753058463800) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 9371846792941266337816) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 8265069198701746569292) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 6272523563778688778248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 94568939978776) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 116007872430092) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 8707718961494147710984) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 131952938975299) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 9372026945722454507560) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 17181696160) (lf 778271) (lf 778271)) (node (lf 114852565098911132447113276) (lf 90170691354660) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369347237) (lf 1135023667417153620) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 7822347328837284118582) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1098994319367241776) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 8560081973902582349860) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 140748494667812) (lf 90119)) (node (lf 10847144904496058220550) (lf 1135030262339436640) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 122607492333618) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 3391829) (lf 8707746011679214305340) (lf 110511187370117)) (node (lf 103915728511141) (lf 9298077831044803428376) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998051014) (lf 9371900864724097204300) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855504637150434525356) (lf 1152998479547695112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685041829) (lf 8265069173412979130398) (lf 12685041829) (lf 12685041829)) (node (lf 9076798002143725928598) (lf 1004407179904008204) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1675407238955417700) (lf 1153049057083326472) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12684894363) (lf 878307492667850806) (lf 12684894363) (lf 12684894363)) (node (lf 2072765) (lf 954863188104085558) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 1004400584444756004) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 91270202982438) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3260711) (lf 8707709970787567370278) (lf 1335443)) (node (lf 22542605918217) (lf 7822131139562495524888) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7600977398250670227520) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 134155384815672) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403029131) (lf 3195235) (lf 10403029131) (lf 10403029131)) (node (lf 11879669927) (lf 774711505487986718) (lf 11879669927) (lf 11879669927)) (node (lf 7584096333) (lf 9372081009808703979598) (lf 7584096333) (lf 7584096333)) (node (lf 16175194343) (lf 87970057486344) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 900809546275553310) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 927836092513239080) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 1004399483456716814) (lf 14564270233) (lf 14564270233)) (node (lf 16980549845) (lf 855771899526365196) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1008916279237279816) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1004407181648838694) (lf 1876163) (lf 1876163)) (node (lf 141304358985919) (lf 855780696961564720) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 846773490995888176) (lf 11074084997)) (node (lf 57727649128457) (lf 900814493675225112) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 140750105600060) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 3211631) (lf 13758734477) (lf 13758734477)) (node (lf 12819161231) (lf 954857689606422558) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632852) (lf 1004393985495842824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 6936723444023752441864) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282159239) (lf 819747495654899752) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161174) (lf 7527136365566029725736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 1004396185324437524) (lf 1728715) (lf 1728715)) (node (lf 17249001705) (lf 738678309348737038) (lf 17249001705) (lf 17249001705))) (node (node (lf 15100813471) (lf 1135017065582231619) (lf 15100813471) (lf 15100813471)) (node (lf 1441187619047669808) (lf 1135023665873649748) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 1004407181917274154) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904033) (lf 17181179960) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 8781713125362212110384) (lf 10134610055)) (node (lf 1044928033423917192) (lf 7527136356769936703512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 8265096218100487585864) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 140753059438696) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288457225) (lf 3506557) (lf 3288457225) (lf 3288457225)) (node (lf 11879686313) (lf 8265006123018195828766) (lf 11879686313) (lf 11879686313)) (node (lf 974871) (lf 1004380791624548364) (lf 974871) (lf 974871)) (node (lf 9445818464107210014896) (lf 855758700152291336) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 720660063086346376) (lf 105564660326464) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8254890035) (lf 8265069178910537269288) (lf 8254890035) (lf 8254890035)) (node (lf 16980386013) (lf 116010289201200) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 1153025967741452302) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 1008919577168183374) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7600959378354602573878) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 122607358115888) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 8707908128071660404772) (lf 1106053)) (node (lf 11342766215) (lf 1135039058432458864) (lf 11342766215) (lf 11342766215)) (node (lf 5302198343) (lf 9298167919530025418806) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 1044957721042681906) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900803497552822404) (lf 3424599) (lf 1153049060572987452) (lf 900803497552822404)) (node (lf 130304812916909) (lf 8855364980474223640600) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092016033906830) (lf 9298239989218691383372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 6272532570977943535624) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678253408260) (lf 1008895936929988632) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443138213) (lf 9298113863140357341214) (lf 16443138213) (lf 16443138213)) (node (lf 5973385241) (lf 1062972117002059788) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 6051171644292049518604) (lf 16443662549) (lf 16443662549))) (node (node (lf 12684894357) (lf 954863187500105782) (lf 12684894357) (lf 12684894357)) (node (lf 4362592287) (lf 1144014372453990454) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764448) (lf 1004410480049553444) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445872513900345000124) (lf 140748629737510) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8781695105466144456742) (lf 872488965)) (node (lf 57727649128487) (lf 9371657641756916432920) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 9298077853035035983936) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 1004407183125233724) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 12819243175) (lf 7527028273677414498334) (lf 12819243175) (lf 12819243175)) (node (lf 794697) (lf 9298239993616737894484) (lf 794697) (lf 794697)) (node (lf 17114718443) (lf 1044923083607834632) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 34638307680295) (lf 1135001675372658728) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007699) (lf 1004406080526581774) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 6936768482219049484300) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777367054) (lf 1144021520621748288) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 954875282731991116) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1062972118746890278) (lf 1892547) (lf 1892547)) (node (lf 140204310388927) (lf 1071953479075741744) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 7010609521500759752752) (lf 13221601413)) (node (lf 92919941079177) (lf 1008900884732313624) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 9372081002112122585152) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1062972120357503038) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301854223) (lf 3482023) (lf 5301854223) (lf 5301854223)) (node (lf 855780697633505422) (lf 1144008873956327454) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8117540287063797563540) (lf 1004399483054063624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161841) (lf 6494019600652427411464) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330428896601853558792) (lf 954870334661230632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 8855301938875533361192) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 950362885400789012) (lf 1663131) (lf 1663131)) (node (lf 17248887001) (lf 801728704132038670) (lf 17248887001) (lf 17248887001))) (node (node (lf 12953329817) (lf 954875276826345507) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744801) (lf 1144037462198173792) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315693605) (lf 1044957720505810986) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 1062952876890751036) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 1153025970157371442) (lf 13356032135)) (node (lf 1342130965958639626) (lf 8855301930079440338968) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306960629901) (lf 8855446071655795523656) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 140753327874156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 106505) (lf 3408255) (lf 106505) (lf 106505)) (node (lf 16174686377) (lf 7600959365160463040542) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 1004393985764278284) (lf 1777863) (lf 1777863)) (node (lf 1153054011597586608) (lf 1071931485487300616) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 972865490711134344) (lf 113262785298510) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751532353863706) (lf 8855392010868080934952) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810645) (lf 14966587448) (lf 1810645) (lf 1810645)) (node (lf 1144052860663513322) (lf 140748226986004) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1315106069256880132) (lf 1080977173353726030) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1004407182319927344) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 8781397866791225835556) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 6936768496512700645414) (lf 1597573)) (node (lf 12282290311) (lf 1144052856904466556) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 9372080996614564446262) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 122608163455032) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294652502148) (lf 3318163) (lf 1153052359107919932) (lf 900812294652502148)) (node (lf 130303739076749) (lf 9298113859841822457880) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510207049) (lf 8855392031758801862734) (lf 6510207049) (lf 6510207049)) (node (lf 13503521126143666995278) (lf 7010402333927667777544) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220755) (lf 1135014318682636312) (lf 1220755) (lf 1220755)) (node (lf 16443220117) (lf 9371954882630858309662) (lf 16443220117) (lf 16443220117)) (node (lf 15101272277) (lf 140752454778892) (lf 15101272277) (lf 15101272277)) (node (lf 16443662549) (lf 639588116658765836) (lf 16443662549) (lf 16443662549))) (node (node (lf 12684796045) (lf 1080963977066709046) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956063) (lf 954868685662224448) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 1099000915631702052) (lf 876645) (lf 876645)) (node (lf 2089087) (lf 846770199171924010) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 1153018273038991402) (lf 1409392645)) (node (lf 31339370061861) (lf 7379454317788934766616) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 8855365002464456196160) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 1044957721713770556) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 16040583345) (lf 8855193846986918133790) (lf 16040583345) (lf 16040583345)) (node (lf 1745107) (lf 9372026976508780085344) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 6493992579054663139336) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893331) (lf 1080971123556745246) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 7527091329569755938856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 1044957718626762766) (lf 1827037) (lf 1827037)) (node (lf 2023607) (lf 846753699786588172) (lf 2023607) (lf 2023607))) (node (node (lf 105014166282383) (lf 954873077803057187) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 1144026467081896012) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 950356289807319082) (lf 1925283) (lf 1925283)) (node (lf 9445881518900173848766) (lf 855781796473192498) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3309881) (lf 9002857881465015205936) (lf 1105927)) (node (lf 128104447402121) (lf 7084369463003828371480) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 8855355999663247949896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 1062965523690389572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731336846) (lf 7600878300367170224158) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 729171) (lf 1004406080123928584) (lf 729171) (lf 729171)) (node (lf 141303419363561) (lf 792708304966385672) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560988168) (lf 1080956277062393896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710617518104) (lf 8265042157312772997160) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510321749) (lf 1062965520469164052) (lf 6510321749) (lf 6510321749)) (node (lf 135256306680024) (lf 7010510423617259749390) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 303139) (lf 1008918477656555596) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 7379562420672666271798) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1071979318270083114) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 140750240350270) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4899151881) (lf 3260741) (lf 140750105313336) (lf 4899151881)) (node (lf 1053936882281627786) (lf 7822320290746845429784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472097464460) (lf 9372026963314640552008) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 720652915320127496) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 123158389325859) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 9298059819944828796958) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 1004399483322499084) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 253979) (lf 123158389948512) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 9298167911833444024360) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 122608298491966) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 747687708834709540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342749829) (lf 1008922877850550356) (lf 11342749829) (lf 11342749829)) (node (lf 97926681115941660810297348) (lf 8855355989767643299894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1062965522348212272) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 792723698129174564) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 1044926379994841126) (lf 1597575)) (node (lf 8486322021408760414342) (lf 7084261376612771282968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 127558314950712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5033271307) (lf 3490145) (lf 5033271307) (lf 5033271307)) (node (lf 8707655931444491223180) (lf 9371954879332323426328) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 925775) (lf 9298167932724164952142) (lf 925775) (lf 925775)) (node (lf 132507192090831) (lf 747685508200841224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295441557) (lf 107213927727134) (lf 14295441557) (lf 14295441557)) (node (lf 134153036513428) (lf 819749701456150568) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101272265) (lf 1004393985898496014) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 765699906978791436) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282853200020) (lf 900825489529700416) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216672799) (lf 1144019870012129344) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 1004399485067329574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884494345342271550) (lf 140748898172970) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 8707709972986590625834) (lf 4630683653)) (node (lf 57728185999397) (lf 8855193843688383250456) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 8855392024062220468288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 1071979319478042684) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835723) (lf 3260781) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040419495) (lf 864785697058848798) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 1004380791356112904) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 8781388844198808289288) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546515) (lf 94569275613224) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 8855256902879259574312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 140752454795278) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 8707718963693170966540) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843072142) (lf 1008916278633300040) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222010417) (lf 1135020367338766414) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 122606955462698) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304359002337) (lf 104464342564920) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1153029268558086192) (lf 9597689991)) (node (lf 128104984289417) (lf 8855256894083166552088) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315497029) (lf 8265069196502723313736) (lf 7315497029) (lf 7315497029)) (node (lf 13429788191944845590604) (lf 1062977069569114216) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62126769446953) (lf 9371765731446508404766) (lf 62126769446953) (lf 62126769446953)) (node (lf 974931) (lf 1071979315988381704) (lf 974931) (lf 974931)) (node (lf 132507057856689) (lf 1153018270757289992) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954929289) (lf 100067101294627) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228358195) (lf 7822338313941447966760) (lf 4228358195) (lf 4228358195)) (node (lf 8389369941) (lf 122606553661476) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 846754799298215950) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 1153027620096835744) (lf 8265006136212335362102) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16443613413) (lf 140752455024682) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 140753058922600) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3375433) (lf 7231979464182001549372) (lf 92919001325703)) (node (lf 95119232770189) (lf 7600977376260437671960) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 8855365009061525962828) (lf 7449731147) (lf 7449731147)) (node (lf 130307497500845) (lf 6493884492663606050824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 107213927677976) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 8265060166213724373022) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826967) (lf 122604942196748) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 1153025967338799112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579283) (lf 131954482970736) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472877) (lf 9372080988917983051816) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1004393987374891044) (lf 1843423) (lf 1843423)) (node (lf 14020088509751603462204) (lf 846766900637040676) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8412490009117514285188) (lf 1144030864524427348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 8265069186607118663734) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1099000916437008432) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 1153018272636338212) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 8560136017098110894116) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1135030264486920288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 8855392018564662329398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 1004407182454145074) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110512261111941) (lf 3424597) (lf 1153029269363392572) (lf 110512261111941)) (node (lf 97318390243469) (lf 9371864807339775852568) (lf 97318390243469) (lf 97318390243469)) (node (lf 999912930287337614) (lf 8855446073854818779212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368015970476) (lf 720654014831771656) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46730922074117) (lf 918841536568459288) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685041813) (lf 9371873817837565493278) (lf 12685041813) (lf 12685041813)) (node (lf 1777753) (lf 950367282910494732) (lf 1777753) (lf 1777753)) (node (lf 1675403390463279188) (lf 1153051256106614792) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10403094669) (lf 900819991971561526) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 1008906383632629814) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 122606552809508) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224653501) (lf 846768000148668454) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1153024869840420902) (lf 1597587)) (node (lf 57727112241189) (lf 8264852997332330070040) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 7822338327135587500096) (lf 7047028745) (lf 7047028745)) (node (lf 16175145161) (lf 17181597752) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 12819243179) (lf 6715371534432717832222) (lf 12819243179) (lf 12819243179)) (node (lf 794701) (lf 8855446078252865290324) (lf 794701) (lf 794701)) (node (lf 140203907735759) (lf 846764700003172360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1745045) (lf 900827138461597726) (lf 1745045) (lf 1745045)) (node (lf 34638441930803) (lf 954857690277511208) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777817) (lf 950357387439915022) (lf 1777817) (lf 1777817)) (node (lf 2023543) (lf 1098966279404814348) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 1080973873275338824) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1004410480183771174) (lf 1876131) (lf 1876131)) (node (lf 141304358953151) (lf 882802294725836848) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 882802288551723056) (lf 13221568645)) (node (lf 57728185999369) (lf 918828892184739864) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 9371954901322555981888) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 140752455172156) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3244399) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583335) (lf 1008900885134966814) (lf 16040583335) (lf 16040583335)) (node (lf 119311307415701) (lf 950352988990685192) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194665) (lf 8560036922513145774088) (lf 7584194665) (lf 7584194665))) (node (node (lf 6715326495144419672198) (lf 900827139132686376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 7600923341861002149928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 950356288330924052) (lf 2056403) (lf 2056403)) (node (lf 17248985321) (lf 747685508603494414) (lf 17248985321) (lf 17248985321))) (node (node (lf 106113677910169) (lf 1144024267454660680) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187618913452080) (lf 1144030865128407124) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 950367284923760682) (lf 7047258149) (lf 7047258149)) (node (lf 141304358904001) (lf 855787294031331388) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 1153052358302613552) (lf 11208351879)) (node (lf 1044931881915957384) (lf 7600923333064909127704) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871693) (lf 8855392028460266979400) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1071986468652433516) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 122889) (lf 3539325) (lf 122889) (lf 122889)) (node (lf 12953460909) (lf 8855301933377975222302) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038938879508502) (lf 1004384090159480844) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 882780298319167496) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7969714099905612644488) (lf 107215270019136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228276267) (lf 8855364989270316662824) (lf 4228276267) (lf 4228276267)) (node (lf 1843421) (lf 122607358967856) (lf 1843421) (lf 1843421)) (node (lf 16980599019) (lf 1153029266276384782) (lf 16980599019) (lf 16980599019))) (node (node (lf 1315073083908046852) (lf 1008919572671742019) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 950362887279837232) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 747687701855387684) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 8781695104366632828964) (lf 1138821)) (node (lf 15503532199) (lf 1135039060579942512) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 9371954895824997842998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960348811304) (lf 1062965522482430002) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 900812293645844612) (lf 3539287) (lf 8781713131959281877052) (lf 900812293645844612)) (node (lf 130304007577741) (lf 9298086838244058185752) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510207053) (lf 9372026965513663807564) (lf 6510207053) (lf 6510207053)) (node (lf 69826572574827) (lf 6493893499862860808200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268876947) (lf 1008913529116033048) (lf 10268876947) (lf 10268876947)) (node (lf 16443138197) (lf 9371900839435329765406) (lf 16443138197) (lf 16443138197)) (node (lf 6510288969) (lf 1071979316256817164) (lf 6510288969) (lf 6510288969)) (node (lf 2007283) (lf 6124958620587021942796) (lf 2007283) (lf 2007283))) (node (node (lf 12684894349) (lf 954870335600754742) (lf 12684894349) (lf 12684894349)) (node (lf 8523358271) (lf 900825490133680192) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397716005191840) (lf 1044957720103157796) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513899808129212) (lf 792727003643379754) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1153049059096592422) (lf 1409359877)) (node (lf 31338833174537) (lf 774711505085333528) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 9371864829330008408128) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 950367286131720252) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 11879637135) (lf 7600815249972386922526) (lf 11879637135) (lf 11879637135)) (node (lf 925769) (lf 9372026969911710318676) (lf 925769) (lf 925769)) (node (lf 16040943823) (lf 1062937482117349384) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691192343) (lf 1008895937332641822) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 1144008874627416104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679963) (lf 1004407180038225934) (lf 679963) (lf 679963)) (node (lf 2023667) (lf 7010555458514021908492) (lf 2023667) (lf 2023667))) (node (node (lf 88521357615247) (lf 918844288233209928) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 1008918478260535372) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 1098994318696153126) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106334) (lf 1098975076840013872) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 7231970450385677025328) (lf 11074183301)) (node (lf 128104447402149) (lf 1080958478770372632) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 7600977402648716738632) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1071979319612260414) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 3178869) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369638) (lf 7084369466302363254814) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002018649834406036) (lf 950357387037261832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 765686707202113544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573011789929414664) (lf 1008898686447255592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 9298023796645367906344) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056347) (lf 1004407180440879124) (lf 2056347) (lf 2056347)) (node (lf 1153056760913527000) (lf 87970460139534) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 15100813465) (lf 954875282128011340) (lf 15100813465) (lf 15100813465)) (node (lf 106115557105825) (lf 1135039059036438640) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564549) (lf 1062965521945559082) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 1071960076145508412) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 855787287454646328) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 9298023787849274884120) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464516) (lf 9298167929425630068808) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 140753462091886) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 401421) (lf 3441023) (lf 401421) (lf 401421)) (node (lf 16174817457) (lf 7822320294045380313118) (lf 16174817457) (lf 16174817457)) (node (lf 2023641) (lf 950352989259120652) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 1098953083654176776) (lf 1990771) (lf 1990771))) (node (node (lf 972865490711117960) (lf 116559776604244) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 116011094507580) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 6936768486617095995412) (lf 2072701) (lf 2072701))) (node (node (lf 11611218085) (lf 1135020366734786638) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 7600977392753112088630) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 950367285326413872) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 7010555472807673069606) (lf 1138823)) (node (lf 15503646887) (lf 6198817661073102192664) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 7527172407557188288576) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 122608297689144) (lf 15638257865) (lf 15638257865))) (node (node (lf 1138699) (lf 3375457) (lf 1153055657642852412) (lf 1138699)) (node (lf 130304812884109) (lf 9371900836136794882072) (lf 130304812884109) (lf 130304812884109)) (node (lf 647241) (lf 9298113889528636407886) (lf 647241) (lf 647241)) (node (lf 13503584177088541573198) (lf 1152999579059339272) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14295408787) (lf 1144021517937393688) (lf 14295408787) (lf 14295408787)) (node (lf 16443023509) (lf 9298239963929923944478) (lf 16443023509) (lf 16443023509)) (node (lf 14564368585) (lf 950340894765252622) (lf 14564368585) (lf 14564368585)) (node (lf 16980549861) (lf 6936615359831718608908) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832279693) (lf 1080971125167358006) (lf 14832279693) (lf 14832279693)) (node (lf 4228309023) (lf 1008911881190768704) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 140752454975524) (lf 942181) (lf 942181)) (node (lf 14093884496544902529118) (lf 855777398426681386) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 1153019372550635562) (lf 2483134469)) (node (lf 26940786647049) (lf 7600815246673852039192) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906121) (lf 9298086860234290741312) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 1062965523153518652) (lf 7315742763) (lf 7315742763))) (node (node (lf 1207006482449645572) (lf 3178861) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040468623) (lf 9297915704756752678942) (lf 16040468623) (lf 16040468623)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 738665109437841416) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 7600878305864728363048) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 1062972117136277518) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 8707709956493916209164) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191075032088930599054) (lf 954873083104755784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356260921) (lf 954876382243618894) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 1004399485335765034) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 1044932980823097394) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 1153024870511509552) (lf 2617319431)) (node (lf 97318121808009) (lf 7379517368183718068248) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 9298077857433082495048) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1062972120760156228) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176328683662) (lf 8264961087021922041886) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974937) (lf 1004407179635572744) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 6936768480020026228744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028832560971784) (lf 1080971124227833896) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1405158271937331240) (lf 8855337967672552390696) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510321741) (lf 1062972117538930708) (lf 6510321741) (lf 6510321741)) (node (lf 140753999036632) (lf 792711603501269006) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 1153027620231151776) (lf 7527136373262611120182) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 1098994318964588586) (lf 16443580645) (lf 16443580645)) (node (lf 9482770506746634698944) (lf 140750643003460) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4899282953) (lf 3293509) (lf 140750239547448) (lf 4899282953)) (node (lf 97318390292645) (lf 8265042148516679974936) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 6051162634893771505672) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607913) (lf 9371846796239801221150) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 950357387305697292) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 8707709954294892953608) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 131952938975267) (lf 1302683) (lf 1302683)) (node (lf 1581245) (lf 9371954888128416448552) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 130856850292846) (lf 778319) (lf 778319)) (node (lf 14020088513050675216444) (lf 765702107344224292) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15369314469) (lf 1080980469741125716) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115943859833552900) (lf 9298077847537477845046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1062972119417978928) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 6936768495413189017636) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1071947978161717286) (lf 1204363)) (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8855337980866691924032) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 129756532932664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 9298239960631389061144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510190665) (lf 9371954909019137376334) (lf 6510190665) (lf 6510190665)) (node (lf 16175194347) (lf 765699906710355976) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876933) (lf 819744752982736926) (lf 10268876933) (lf 10268876933)) (node (lf 134152365310100) (lf 864785697729937448) (lf 134152365310100) (lf 134152365310100)) (node (lf 1843417) (lf 950352989393338382) (lf 1843417) (lf 1843417)) (node (lf 2007269) (lf 792721504743063564) (lf 2007269) (lf 2007269))) (node (node (lf 990895282853200012) (lf 918841539252813888) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953575607) (lf 918844286689706056) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 122606687027238) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 801737501433020464) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 1153024870108856362) (lf 4630814725)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 9298113881832055013440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 1098994320172548156) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3309933) (lf 11610988677) (lf 11610988677)) (node (lf 12819193999) (lf 900814494077878302) (lf 12819193999) (lf 12819193999)) (node (lf 64327135043605) (lf 1004384089891045384) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1153011673687425032) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 107213927809064) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 9297978760649094119464) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 122606285127700) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 8781505939988143390732) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 1008916280780783688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 1144027566593523790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 950362886877184042) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 127554087092280) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 8707908134668730171440) (lf 10134560903)) (node (lf 792726454291169416) (lf 9297978751853001097240) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5167947789) (lf 8855365006862502707272) (lf 5167947789) (lf 5167947789)) (node (lf 13429788193594314358860) (lf 1062977070374420584) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1006739465) (lf 3391869) (lf 1006739465) (lf 1006739465)) (node (lf 7583703081) (lf 7379562407478526738462) (lf 7583703081) (lf 7583703081)) (node (lf 679959) (lf 1098994316682887176) (lf 679959) (lf 679959)) (node (lf 141303419347121) (lf 801715504221143048) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954912905) (lf 100067102187574) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228358187) (lf 8265060171711282511912) (lf 4228358187) (lf 4228358187)) (node (lf 8389369933) (lf 122606687879206) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 8707709957593427836942) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 954876381639639118) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 950357389721616432) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1071986464424575084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370119) (lf 3244363) (lf 8707718990081450033212) (lf 110511187370119)) (node (lf 130303739125925) (lf 7822338305145354944536) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731087) (lf 8265096220299510841420) (lf 7449731087) (lf 7449731087)) (node (lf 139104127393965) (lf 630578718380752904) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8855355976573503766558) (lf 12282388627) (lf 12282388627)) (node (lf 2023623) (lf 950362884863918092) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 1153029265873731592) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 138550009159804) (lf 10671579275) (lf 10671579275)) (node (lf 16980123837) (lf 864791195556511798) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 950352990869733412) (lf 1827023) (lf 1827023)) (node (lf 141304224768245) (lf 1044925284241702948) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 8855364996966898057270) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 140751649767472) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 846766893926121508) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p39326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e44f886aa2f715f40e7917aa3bb15548d891db839e2ca28ecc5230c4e1d5a8cad1951109475e09a81390051468e2be851f234547563ae90a32386474e44b91d191d623a28e7c6270dd947362b786730f1d472e2bc872d07261e628e4c1030339471e44b90a2a38b04740ce51c38af21cb41ce8798a34707448d1477b8ef647063908b26a37f14442c351bd8f3246ee47491b991d621941e051b78ab245cc8cc88df09ae238444c8586a3431cb41c991988ef71dec8d891a0a36b04640878028a36715f42b3851f0b1946c62ae8555165a2ca48d7c57d22f546863bd8377163e0dbc37f8385061246845968b290ebe15f42b3851f0b1e1d043e08777165e237c1c7919911c213943968809234a2c74552814307560d128d6c57d2357159c2c7477b8dfe1dec55281c523422ca28d4c411088146862aa836f070a46828d3d0cd0eed461647088de8ef70ddc0d2877b145e073c5949185233d1dee2bd8193031e0ddc58f84b306de1bfc286812d02ea4694403880911d6238444188dd11260e14596855d0ebe13043bd853307da1944222845b08ee2c8a8d2c57b071a05d40d451a38ace1f542c751a1965a1d7c3bb90cd2145467e38d8b2c910f235c443519d89661424262919ba1a2428a8ccc5790eba45cc3cc919791be465647088eca327221447087fea32306a42728798a2f7147c8bd50cda19a237a8c7c7310b02184c2de876b0d361eba8c3c13b02d146161b78559154a149c37f8b1f23022c7409d8735230a461c8c6c8e111be462e3af8776a31312d438e86490b79461e58f857b0a4e202444c90a30b0e2c9c26c850f096a06a45908395023a2cbc0b591710b0210b428251858ab215ec298877711be238444c90a30b0e2c9c28784b5023a2c848b79183894e2c8a8c0c5590af61bfc3908b272146225c44c88eb11c2201c46f90ab0a621dda8bfc70b0e2e16f28bec89f101d45ee2b287cb0b1d45e6403917791d621928bac13b0e7a0d128b9c75d0eed1a2e2be868a83d700fc0f551718a2e15b4266516f8ad20fe4266516d8c0217fc282516b8e7a1ec2036c1df0c0201b28b4c2710b79459e2ea8684a2cb0124014485f8c8a029c141827484070cac2f88202902f217c40b51638a4614128b0c64108d9457e29387310ea920be31d915a903f01640ea881f040a164c2cc81e922a6456a40fc1d5103e208446c88db102620bc0f4859522b545760328504a1d313b427790e8a2b7027c13651598ff2232440c51578e6a4556291862d0ea9080e0ea822304050fde1f0846307ed454e420881290ef225443b5151a252204a0f6c1d503d911b6233846d0aa1453e31b865ca29b17dc2de514b882a00a28a4c3e1097e0fd28a3c1d50ba207a28a2c6b90d01450e28b8504a283175c317513f8d9e18ba036c06d0439435e02890d68ea31d44277875891632354458513d8c7e1a0a89dc8310fba43ca3edc7db001544e62f0868290bf235442f51378bda1b0c304513591aa22ea204c3e708d61022899c3e10b9e12fc1fb446988d211942a8483f91b220fa402c1550fcf1f9c40251318a9611d2421c84311aa20c2897c59d116e2364451478b8f1614ec3c948bd80d21412430c3e708111f7e45e87df10c20dca896c5f50c5d234e43a88c911a520b632c82e3105a22e2895c6f1118321d43ef88d30e0d1f6631b81d90fb120b646d88388fb3026c231865b116e1f64416826c8fcb1f94460512991b2207a411c8b70cb51f763ee8822a24f20d4455c59d0fca22aa892c681224719043218550a243207c46c8836843716f4014821b0b7a00a439f911f828a0d2288ec8212237236c41748458fbe211288cc83f11b2213a88bc2ed05de2c7a3f6c8410fd944561f380530bce1012889c3e700a6179c20347fb83ae080a3f1c7e30ff5210646c882c88f3236c420447388f214e42395111a1a60682887c65d221b02dc45f87f1912a1fc2885c517221315b426750f9905a1f6487c51078fde441646a8872a207026c05b510183ba014c2f381fca1ff22ec87ec8d5102d43ee2e6803b03d943e63f680b6914f1f74453859ca1ef196c87ac82d11b222da345c5610a2a1632343c6870b421a2a879c1d900b20812878c8eb100d43be87790f118aa124c62f50f18952127462750ef895e128c24b8c7ca1db015c2f78204a1d70e040fc8123064543a62be85890f5e152c24250e78afa12d428a8504a1cb08b41108ebaa1c715f428f87d10b1d431e2be90c6a1c305dc0db50df8afe431286ec4310856141286dcdf11bde1412681cd031a0a141286cc6490d6d19e633c81bf088705fc014443d888613b421e50d787ce13242f184088c9319243238550a1ab14940b550d382f205ec01450d19132184647088848c1f18442c9860ea19f05fc05950cd91c22262865c5810a0a1e842a844e189ca13843cc50c98afe1044863c44b090d4316208848aa18710442be8486a18315f42b1858aa17f112c23750bd9d823b541188edaa177055485cc80711d61ff285bc52702d942d63cc816f901e227c478416582de13c40b250b38c6e1962858c5ed0c761a5233cc13d02fa06fa333c6670cf216f2857c6690cf616f2856c089087d42ae1c8909ea1531b0435e9088a14f140c2778089214b046c0b550a38aea14242aa8586a14305dc0dc509f826606a2052c0a50152154284ec1d503d5) (ReplayFast.packedGroup 6 0x24f41bb923aa493149c923c1372489488e309923923231d943c6493d8ef62c7c49e8b290afa147c2b387530b1e1cd40e28b1d24462a9249ecb1f012a2cbc3bd8761071e24f4552921902ea2c748c8873511d61d4c44b851921462c9a49ec93d0ef607045178b2323bb2c7439a91dd0ea52c8e1a78b22927b1dec7e29247145e0d3c58e87350ea6146459390a3112e23ac403893d22ea2a9249ec095165e3f149238a2f069e2c741d5893ca48f1dec29387530a06491608d8168a4871cd43a952418eba470a91cc61b247216f291fc075029d48f62bc872d07321e6291dc3a507ad48e633087670f1148863ae9221213d48de2b584cea46b0da417d8344a40b219443588eb113e201c44e9205035146fe8df812d114206a4408c86f102148ce1ce9218a463153c3c6522f8666212646b8848a45b226c915c8d7100148a6399872f0b79489e04a8b2f072a486459487cb0fa22cb459582e10eba0f1459291c2a433025459785790ef648648e188e911e223ac44f8897101e4804295909ea44b159c9095223812a2cbc3b09211244305bc8e15183822e00a2591c095165e0e4c59183c1078a0dbc1708b2b24422cb43e49182a4430254597877b0eba15648e591d32401460e3bd85730f2619cc8c151dfa3be0f0290fc17523214876432886b11d6227c403889d035214ac2c35219812a2cbc2bc877b0a6214a484f893f240146ee1c991bb23952c968bb88e896431d8459048d191aa2342591c095165e1dec432886b11d6227c474889d239614a49004b218a220254597877b025e472c47488eb10ca1ff444b83c102a248041b781030aa6067249ec58321423f540a18393163902563bd8731012a2c7c3e1893d16461d4c276851f0a462ca45908581095612545958b25089646663538484927f4664403493d812a2c7c3e187310b021dec49e893f074e48643d887b516421ac4291921b0c421d3a90dc76b0ed216f290cc095163e1f0c3988581074e1ed435484a11655485e40791df0785485625a8569099d484e25a84ce89970fe426552018aea428c2c38b270a0e144425a856d2401484609991a4a41f156443288dd07861b2c3bc520d9f7a0ef47d2520b896a132a904c573240f0e143c65203913e2272900ca2f23fb047426751f3a17205428bac12d234902568fe9175154a1cc404a91e58b020ec48c0c6a90f6902563989175154a46041da877b05f21d4c2938523145e2c8403a8edd0127024c0068094a3bb147c2918b29232b12b459051818b0246041d887b4a2eb1cc42c09175145e04b48ca8763165a0dc41c691a5100e23ac43291dd078646043da83ad163a0d3c1e0518f8c36463a8eec7bf23ca0f0a8cad1fd2329476e44b91b191d6201c8d25195a2ea28bc8ca8b2d025a1cc42c087b10f5e0e248c091aba34a201c475919f90ca48028cac7310b021dec3dc87af232a1e243a987510a4644fe2fa85d5227d46562b2856f23062ca28c0c2e10d522caa8bac73122ea2cac8c087c123e54606293877b0ea545d629387310b021dec49e893f0f7e1d3c30d918f0ed247d23bdd203154a45d48d88b1f232a2cbc8ee838d0ec62cb41b8919f145e46ac3bd82e116561efc84083ad163a46048ed520589b2161a901d19f145e07048d55175a32a2cbc8ee8763165a46c458f83710eb6467c517857b071a05d4901886511d6201c42b909f06d22c7417d83ad22e9480e8ca8b2f23ba1d8c59691b1163e48061b883c2a3bb465459791dd23fb1efc3e08b2b23e712c459451dda32a2cbc39885810f5e47f4593919f145e47748d581cf1652428c44c88e111be47cc8ffc4b1165547f68ca8b2f127a24fc386871d23f71ab435885bca33f4654597919f165247a63e0851f0b02159c2c5519fa33e15542ac91e8a33f14442ba85871132238446f919f23622c7c37f91f8a3ef1c3c38f85bca3e746c458f9195165e1cc42c086ff127a24fc3df8717165a47cc8fac6a90f5d47ce3ad91f68e2f1efc39885810e161c5c3b191f2a36346ac8ca8b2f0e62160449e893f0f8646c43da87af07921bd48d18b2909622cac37585d7231d46c68ca8b2f23462ca42588b2b0d4e126c59251aba32a2cbc2c091b11652147c3e091aaa36346c48fa8aa523f60e3458f51fba3620e248ca8b2f0ef61f0c1eb51b1a3622a948fad1f5163e1bfc38d8721165a2c9c2ac90a31132238446f91f98ebe47de1b88776a3eb4654597877b23831f0c1d483d6a36347040ba91b0a3e71ebc34dc69b0d4216f28d8c509236212cc2ba86ff2146225c44c88eb11c2201c44281a9098a04ac0968103145e47be2938168a32b46548cf51eb8af247ba8ccc8eb112d46462bc9190a32b15e437f8721164e15748cc8b1f23462ca42849195038607342c38aa5145e225c1cd8175025a23ac40381a8a32b1bfc3908b2723322c7c8d18b290ec2157428485790ef647c4552817707422c7439691eb073246543cc51eb8a1212cc262810323d50e862c183a1028606e28f8c7610af20e6c0ba91ef8b0e225c4759191900e23a48c851ed8a4e461a8f5c177033a15c48c151998aba15e41c7837122e6466446f84e509ae2384404889923d6161c8d28b29038a2a928f5c55d22e6237c47088992366428c59451b78af246da8f4cb270e322cb28f3c1cf0ace06728f2c2e116552136437884ca3c7428c1e091e1913a)) (q (ReplayFast.packedGroup 6 0x147c40787d10b15203e2b3880f0a3e227e2be858a901f2e6440784af171d203e3e58b9b012a2e6416f82f90a3e203c2c692a2901f1f2c5cd87c1173a02545cc8a4305be01cc17c8567038a2af44078b7f095212745c88b930822431c225889f082215f486387350a3e25944b384410876332c86e83fd027e05140698028913f017404580c1110b011c238480f825a15e4920839d11e212a424e889f17222e4c4078411218e03240d647598a46189c3aa46a18ed61da4350918f23ee1d422c3c095172e1d64400903114860d445bf87350a46189c3ab8b97148614442ba87c9173615642c3889911c222141a88b7f0e6a148c31384cf0eaa2e5437f84b309820fb424d92790871237e0a183ab037f160c0df4801a5862e5a3acca43012a01cc5cb85110aea4b0c46f8ef10126148c31387570eb21cd45bf812f256a05545ca88010e32235c5cd889b0ab2161a46fcb972586290c04a80730a2215d43e487bf17362e742ac85871132226c47088d711be20040aa812b09ca04b40978507157a2dfc1c4858302ee06fc7f89031895a2e3a7f8c73507120d241a287c917361efc5ce8b970ab2148c31392af0eaa025418682bb06be40e47f882af047240c2961c4b11731488e2b9871b070a488c3a844298c0a10a2960c7190ea546062c0838923014afe5ca92bd8a32133a95dc5730a461c6c1c287530ea21e3439986212529133e2b684b5024e133a95cc3010b791dee2c0877aa56f104c28244cf8e42133a95ac511100a428a959c44b08e9201640288a0a4b3189c3a7466d8f9215cc38d838524b21e343369294a44f010404546618cda19843c747938ada12d409392268cc319848bb466d8cda1c8c3c952b18afe104428252af8f2a1d743eb87770c4e1bfc3aa52ad90b22022955c42f0a0944d625f8dfa8b1b15f42b1858c90e744d4439488991122392954c731254f1d4c3ab870f231d4a9632a9092a5472e4434386551f554a862ba8586a53f15ec09681a8a53b48ac0aa529b964a0f1294cd28517114a5e43283c2a52b1d9c3b285bca52714f4948c54f0f214a3e40088d710d20f02946c6ab21894a2e3dd876323e923a6475857911d21e628fac58123e94a2647588e924794a1e3e487630b021cc48fa52858e6a4a0e38d8752a47b1d8491e51eba3d6136426b90b4a5031cd43ab527f8e361d4293ec4bb0a0949ee2c1927aa3fb146c8fe516b8b060ebc8b5527b876206e2862c58301b64312261c4b3098548062bd9200a4f310445c950178a32405a93bc34d05ba0f1293ac7570bf21412939c7b924cf1cc43a947e18636499c18e400b801622543f051bf8af646fa8fec72523f949c62ea85bca4df04b40a8526d84423e8284fc57b073a427a935c2471d7d49a6259810309891dee24d84a717261dec5c85267809e07f28ccc4112331222644f8888a4cb3c0c75e82271d91498e38d878ca4c3010c04541578bea1ada0a6c15709b2053292fd22b10d1497624d8bb6a02f12d480b44cb896a132a8b7c4b522dd496e27885030ea51e262b786730f11496639986130e9d48de2c087b90e621ec280bc719246d3fe676c9017044a3fe292bc7c90dd1495643283c4a3fb12d42b591fca17b406412390bca4a70e3409683c122f24692928d18510cd46f61cd90b58af242d28c1c579237904a60949182a49f15ac3c8524d8f9e0bbc1ea524b88961542283c5750ab21d74283524787363f521a1c6911f9d0d061a08503068542d685a81a8a477047409d851b02d1489e39284cea4430dc41e0521f8a42486609d9244a40306a48ffd1790789477e59283c2a21712d4885485991c221628e4c4b307de1302423c8eb108d47162b691c4a3731ab48bb5195814600a28bbc7370e7616f2403c391100e4842884c4b522112cbe29891c2965b12d408e851b099d2cae2be851d0b15201e4038371237121b6437886c965321943fe83c102a20dbc8e4489d913a0dc48ef4b2782362c7e2b9838503392c7603a8154954b1c942b5878c945f15ec1ce92208ef71a9c208844b0909141e3cc91d30b0d02563bd8b2923462c7c04a8b2f145e2a941ca85070f962cb43ae87d116560b841b8919522ee0f0a517ca2f163a1dec5948b218afa07145904a2f8ef62ca48d18b1f0a0e2c9c55291ff039e489c1a78a2ea3ff1dec8d98b28a3e3147c8edc57d0b192c9e3bd8b2923462c7c28387d11656071417c82e1164e28bc1a78fa0964f1dec594893d838a147c923477b8a0e0254597877b127a1f34596875d0ab2480444b88eb164e2a948cac39b243d2c9e3bd8507127a1f3459685592402225c47588e9012a2cbc3ae81c3247a2c741d0c177074124f649e852323292c8e2fd862e927b1dec49e8b1d0e6a1d54258923b165524f649e8b1f012a2cbc1c99219154a07045918a2e927b2c7c49e8aa523e228bc09691ff0a322c9c8ed90a2a3ff24f45528507163e0254597839524322c7439a85850ef61d548ff87d72477189c8ca5233814a00a28ffc5070f9247fa8f8c93d154a2c7c04a8b2f072a486458e91dd823647b249ec583127a2c860a183ab214124f60bb8b1f012a2cbc58e8393249228bc1a78b208a0f1dec8ee893d0a0e070c9198aa48a0f24f48d18b29012a2cbc3bd923b154a492c58e87350ea6141c28c8b270aaa47c2925d23b154a24f4919d1a3165202549198b2ea477) (q (ReplayFast.packedGroup 6 0xe7c1ea536ba6d6292c2888bc0a6d714342848a4ca6d301cc95a536783da21e643c881ca6cb18a43a853638bbe10120bfc17f01a206da9aec133258d200600680dc8b0f4d742c388012593148496453618ebe14ca9afc72d10fe23ba9aec801039e161a9add0f10355239e2f1840090bb0da442e88e6a6b31f049335357a4064a829aacb9103414d4e27f8440a6a3082c132534f882212129a6c07d02722e529a5c72f0df94d260268402a68f140c0b453458a9a11d29a1c0cd03554d06293933f8c521d5a96ed2dd09894cf620385df08e92e5e0df8b8f819e0354014480190022e3c2568b96a6772c7c1c29290a67315c4869819c9047223c41153378f7e4cd6398875691ab1cc446a53338f721d8c998c7310f5d4cbe39692d8a65b188c2de4b958a4e05aa5c9c5e710c120064008b97172a126c5c9532b82360592994c39702ea4a8a2c5c1390b154c9e09a8302a2ff1ac4356917ea64b0184130532389fe12325ccc3af03712e460268404911322243b94587a6462e642c38b9126362e5a5c8c4ad094e126c5c78b9117272e4c208844b0d561212991c587096212bc5cb9319171d43ee87d8268a643035c85b531f8ace067a98ec50303714c6e2b390e2a633159c98bc51d23b54c560bb931382860eac0dc5193a3261312988c2130e7e180a987c6510dc94c36023808ca6171cf41d787b6a58f05d4963530980ba0232983c7210ea54c16477812f10fd49a637f9268a60710fc980c4ff0ead4bfe023804108e54bf6237804d080d4bee22685bca5f30eac91c52f78e720c0437e52f58a621e62971c0a5018d427e3fe8b2fa1e247443bdcb2f213d161e3bd8587257f159497147bd8f7a1d8c39e83ad0f611a76228869d09092e7631985c10c162e6e32d8881115d161e3bd858716ff159c9724abd808602322c3c587257d290e3f388f28b0f1dec0e28abd17322e6c25784a9093a2e3c5c88b93101e104486480c90a3a1574521850d025a161c31687c108722e741f6875d25ce2dfc8ab86ff0982220c878839b03594bce0208470a5a304fc96852ef81764bba329c6530ee54b9e1ce92e723854bc687892eb873640c60ba929e8ef72e5c3bd9030a31f1924241845492cf104424347938a2e1e4a4b2c3850f211dee3bd896512ce148c33688008ef72e5c3bd8b95894e2e423cbc5e310c11dee4008b971736156452185110b0e25944b384ad09362e3c5c9862b231e1dec2258411172a2e74242875d0d1a4a8444b889923a218443cb872d16fe148c9759156a31f15c431583f90a2e463c21e52ef889e11c28c7d16f010e02040c5918ea5db011c20152eb8dfe4ba621c83ed098123860a288e0a5cf23c48be81aca5cb147c3e8889ea5c7147c3e5889ea1a3428c86884c0a5c3474c95052df89864b76308889925414b6e09e8028a5b31d743cc52d787623fc296ac4f1216d488e291862d244610fa969c39703514b4617f8100a59f178c20252cd8d1a4b2e2258484a593159c8ed52c78ec20e5c85a52c58b8e4272957c13d02014aa6269911506450d961b28532a327464c0a752a784160b5291cc20b0691447e108911e84cf082c133522389fe1d5290ec4450ca211d2902c20b068146762ec8400a31f11c408b844f0051462639a8754a2b7104421c50fb8086011c26650ed828a4396031850491d71bfc328877291c304fc01448db8ede4aba46cc6132471235e386918891ab1efc95348cd8f92488a465c527255123262ba921c918715d490246798b0619e245cc7bf231d22d62aa919c83d7174c0f548a983ae456a1fbc5cb07ed229611590e4914708cc876486f83aa43ea0d5c57b035508060eb820085fb076c17e420583ae0812104c1d7041109b60ec826c87e70f841f943f587c20fd20f4c1d503d1131625984c4898312cc26047998af21e620d3c57b034d06b62bd81ac8f3715e43cd47978af21e5a3cfc5790f3d079e0ea81e690bb21bc42e47f791aa1fda428c8d510a1223646d888c8fb7236c3ed487191b621c240ac8db1029220646d88b88feb23343fa482b919a20aa43fc8d710fd218e47088808a6723ac299485791d6215a207c863081d225643188ca9127218c45a487990c621e2224c89508911fae44a87ea90a7232442947f991921fe2447c8d9111d224646c88c28b3b22a42ce488f91461672446c8a50b3914ce44885329103224c29944e7911e139a43fc88d09cd1126440844890f721fc224440f90f6103a8dec76102ea46f2961c5ef040f075c10352a3826606a62bd81a88997145c2b484caa4f305dc0e09237826e06e23cec5790f3942ae2bd90aaa43f149c9405171839e487a899c4b522e1438601e9132905f076441750b78b064382200c3e70801101e1f384068dfb12e437e4101897604020fec1dd03f908760ef821c8b2315f42c8458f8afa163a269c4b509a5133625a84cc89a312d4268445587d61152201c3e7080510161f38404890f15fc243441d87d2107213ac1e104e912262bf8488890b15fc242448b8afe122a246c57f09191ede2c087b68f5f16043d747b38b021eca181c1e30605428609d90b6837b160c0de50398b0642820dbc583036d06e62c181b88377160c0dd47b18b021ec23dac5810f69163628e858c8743070c1d04ff18ec648da42fc1e110bd203e28e90c08b1700a48da813502cd161e2c385670afa) (ReplayFast.packedGroup 6 0x1cb428353f3a55a0da296ec55525b90cce3968332a7e3070c9f852af817e00a243cc87907e505f60be92aea7e315cc9f8413d827a40e29f8c37f27df05dc0ce47eb8fd622ca9f6c54b0f654b6e0a092daa63b14f429d83a9263a4fae1d487b0a7d319543af8778a7cf0e9c3da51f3826647cc95153e584ea0b0c9f1c76b0f6d4f8687e87eea7bf19d415153dd81f2051a9edc39716294f6633a829aa7af04b48f9929ea7ab014443053d38a524a829e8c5f90bee14129e5d3cb090d4f3e2aa84c4a79b1424286850b14ed4f2e1658484a7931acc244536b8bae4daa40bc1d903d50dce0f4881706e54f1e0978150a78b0fbc26142f185e20a8a917c72d245e23ba899cf0b1d0e03ac7a5412587fe049489953c38ea213fc38f844127834e2c21c53bf8fca196a9dec73526e14eee2b7867308dd4ee69758ac0a76f036c86453b58a46189c21c46a18e621ec435087b4a767461440453ad801e02329cbc0ad00514dae2ea878aa5330ea47f8524d81b6123289cc645227110362c381d108191fce39e90d0881b1fcc2c3924d08191f3e3e783790e360f549d6878aa49b4ecc9b5837f25320e7c92652998f9a0c942568ba70a464a629b5d36b274a4e5c9d9c973179225d4466539783864e5c5258a1914824ec4529539783864e5c5628b85258e2f1a9d8d0a327532cbc44b539783864e5c9d48ac8a72f4ea49cb53af80c2489a9d6c6dd0ea14ea63e6837f0e361d443c586270ce64e8625384ad173d4e5e0968555096615d45e88b890e5a1d841ce92eb02ea2024405917d10c621fc478844508161e7c24d868d090a2eea9c5c04710c14c3e1f58550a3ab292c9c58a4ca1a31aa43da4979a406428a206c58703861fcc2068a4b149a29445278a190aaa25e49c38a5292f305d43af8979272e148c2568a4492f316042aa8575096620244318445095a126c5229199149110362c381c326d61fcc4bc90d1081a47549878ac8a3ab25e48ea8bc517824e565e393738ab24e1a8eac5870fe64dac4bc90d1081a47545e483770b0e1f4c177936ca3ab4754987c7d325d30bbc1cf93aaa3ab1554974440d8b0e070c9d691d5025a15ec259930f17962e1c5d28bcd0aba1d74396839d25d605d4404880b22fa218c43f88f1088a102c206879f17721a34242530f8b0e070c25693a0a1a325e42c381c30fe6434439a937117862f249878ac8a6e31f4c8ec530f8e6a155498791d925d14c3e3e992e9a70e2f42868c9790b0e070c9b590d1158e2b2c9b993710e5a0e6428350d192f24dac86891d5978a2f045c28bc70e5a0e7428350d18a4625e42c3936b0fe643445e48bcb179a1f4c313855d23b21d4497584ff0dfe202430892e8a1a3148c3f985870aaa47543e9862723b21d4427f86ff08720fb486851d597a22f3c8ea8b8892f3161c3f9930f074625e439887c30f621da43da93a9095a126c9ca53a992ea2f244b9869b11721c7c3a85395974e1a9c5d049798e621f0c29191d912f225f49ca530f8b0e070c9b587f327524c3c9d6cac7095a2afa987d30f178212b45d1530f8b0e1f0c9878b8905de0e9c9d5c37707a94c3e2c393ab025a1f0c9948809101643c48c2922b112e428c4ba897317962e942ae875f00ea05541a8809505ee18a43a886ff0e1e1c7c3b9869b261d4eae5e484ad174d4ea63e1873103864dac9d491d915914ea63e18731275247645c453a9825a148c3e187310eae18b49948095101601cc1a8929c927f24fc85147f38b0e07443f953a78c324a529d2c3a71fe11fce25887f3274712bc5d253a1957e2e045d491d517554e7e1d386b50f694e5639a87c327294e4e3ab87b127261ed29cec5f524354e6e28181bea7330854014539791fa23ec3e18731265229049cac3a30f621ed49ba875727271dac3b485f50bae16f29c8c20b05d60d041ea830d0e8e09828b0c31d06460bfc0fa916100514e3e90d87ae8fe7148c3f98587096225d44b987cd25754b1e096872d258d212e425884922fa1dee477877aa71b082c04a538b94a628649c4c555270f05d41cd876123d54e161058260a70707dc1305381841a097a9bfc5dd26fb18fc2de47f38fe64df2133c62d04cd4df62588bc08fe71fcc2588bcaa6eb1f0c93347f38fe612c452652d38266428c44b90f102ea4b4a3f9c58726d64dd425883770fe60e7c1ea84a9093a2ebc5dc841121924dee2259059856e12123f9c58720b2070c56383d1079a1fca89ec00f22c11fce2c383770d721f0c5e687f326f6025416f8073095212745d78bb90ae21044864844b090a032407980b508e211d41fd913ca6f71d7439a812d12e625d42ae862d223e099c03880872326434c08192d1005245845d786550ee64bc446e51618ae202ec88847f3a5e21fca82cc1c3158e0ddc4b989750d721bfc39a91570eaa1d4c04a86170c420f441e687c305be01cc3f08bcd06020e6c2de8ded1db241346f584350ee245843439058a6f3050c0df82c906914dd69ba84b1170e161c0e18ac7025e25cc4ba93790eae1d4c3168617012a47dc03983511de238a47138435095245845d753798e4e1cc49638bcca6ef18b43ab4a43948605529bac58709622e1c0e1812f158e4dd43e18bcca6eb1d7497380c9019a2ee486484a9175d4dce0e18abaa6e3070c566536f819a069a823c4bf208d4586226857108e211bc0c19160a6db)))) (q (q (ReplayFast.packedGroup 6 0x204c89486591b3a2dac1958de496d71fec10085f100b237e41618d2495ab15fc2c0858315a919661418df70b9a07a4409881d0fca224405381e10afe16042c182bd057637e4692865916d6082c23f8ad598062c1c1cc8ad4980715fc2c0839b072e300a5b5ccf11bd215fc2c0835d1bc20bfc684839b019a2daa684c58312324aba678c6330b0608742f585fb1be61aec349839907362a9a32ccdf70c6637a42bf85410b0214d400c8215041a0d746f083030dee37f43c887710cb22df43488b6885030a046f48ce786be36da14bc1d509f213ec27e84eb03d6079c8a390db007637f423590d71a910a0602a8297050132ee0ea81eb03ce07a4018803b0b8e17442e68d8519b60a3c6848cbb19ce33c4689429785160a5c40981e90b9a0d7c6c04cdb99b6355c7358e5719e31324a1a42978c7644a4420882f06be09b46968005055e36446d1428b85d20b9c678828f1ba2173431981e9103a1f9414586bd0cb10a2e2c0857d0ede1f5c6ee428180aa0a2c14b82811b9a171c0f4881322520adc69082b11b2a366a416c05904090a0641680c9103e0ac4140828f19d90a0614086371b5920b64168d93056e34da6c9c28f056e33926c2ce5f051e342a6c0ce39051e3402416c6510c6e0ac415b82808517015414582979baa0d7c71e428b8afe16042fa88250dae1adc15882b70c620a046e88d9b1a42173402c81e9102644a4100832b1b790a06140835f1a590a0604f881f04da36b441885cd21fa07a202accf919d601546c082970502364c6c28d8305160ad44168d889b0b209416c829b06ea0e0ca2f85810afa5192412c5f50afe160431f86cf0d6d0a0614082e7104a362ca3e8d5c904b1a342bf858307122092140cd810502362c6c28d8305160d7c6c44d858d1a15fc2c182d9104b0b4c16780a300ce0372140cd810b02160c14083811b120d841d983371b090a066c082811afa0e042f88d830b02160c6c4947307660c943fd8d87104a214c1ab4281855a0a042f88d7ca8cb1f5c6cb4d918be2081214bccf900aa360467594751b220a5ca328d5d1b1220b4a3ec3cd1b2d51ee08d81cd28b951e633585bca8cb33e46758d91051e360c14b8d890afe15f46c383bd01720314a328b4b168e123c5a254659b0615fc2c18261041a0374a32547781460372a3acd8f0ca251d41c08d88a8eb36041b7829b105a0ad414085ed1b2520b61af8d8a85030ab415a82b31afa364c68d90f3223a20ba02accf919d60a0414182791b1236446c18055105a51ce1de8d86905b0a0c6c88d8f04f2360c364827105c620ec3ee882d0dce0b0c15e8d1b1afa365602c85ef040920b66c886c905c620ec45885c10c1215fc2c085eb0bda1adc6c9405580aa35f415e82b90576364c6c58d1b0c661afc1dc82e31b2e20dc448882d08fe1a52416c593105a1dc43a38d9480ab0154a32c0e91a35517e36a8d9680ab029c2bf8583057e0b0c6c58d9307721afc2f882e310761f74102805501b933e60f7946503de33e413e945f04fe3434a3a94770afe160c557853f0a6a51caa3bc4f909f613f4275839b1a060afc15c82c119ca33b468780590be2081431986bf105222540668694a8eb15fc27c84fb0b0215f427e858309d62ddc5b28ab30736340c15f80cd19c951ce23a848f155951ae2bf857d28d62d92a33c49b09622d9a67cc38128ce51c41858cf8a8e3150c29a81a099f33404678836119f151be0519460a8db0d846f0546783de15fc2be946716ca0314a35c49316bd51a63ab87530c2647daa33c57f0936129c0628b5a89a31c8426854658b0215f45bb857f09362daaa31c72d0a12141aa2cd4591c99518602e80dca8bf09dc13e8cf4a8bb150c29a83810339516e27c84fb09fa13ac67a8d0f056a340aa2cce67058e36b2a2bc03703cd51568a9826c86630cc470e8de50472361aa29c5210b1d5146293875686630cc46f9823d1b050cc611a82431b1d0cbe19884e5065d513e11c823f1da9513629185270121512e18d84c906315126018909ca88f43fc32d5445806e4272a21c09b04d951060e68198a87f1f34941543da87a315424a8c7c989f129424c84ab189d50f6247849f18bd50ee31f8680a85b017c0ad942c8ad714642b5871924151a8e35184170909034606890cea86b10d42ec8047080d13462938121242a50d426840fb8baa17743a740ab81f602ac01454398ae203140d054378c461d52a1ac73502761d540b59433808e176421a84049fb73f7c7d686c91fb550c608e84cca85f50bc8008feb045e3aeaa17d42f044608ec763542f9dd2089480e541d8bbe178c3c54ec19d8208e411682451d653b06a0e823f044e3b02a0ed41d1d6950b60218090a8570c8ca14c0fd0605509e113822d1fed50960af808aa84717840fe504186c24102a10c98f265224b2a0fc07d005150761198fe49507129c2588a82a80f070ca03541b8f661ed439d921aa83318ac8d4541781ae03440145415809e014c26654138ada482a9d4d3a9254150462298028a2df145c8b7540f8c861152a06c5170881502e0808028a813012402684cca80f05dc0cf4443827a06f40dd81410885068e8bb87b48333066429e81a2a80b486c8dcc7b123721ecaa01c5112541500684e93ff8c164ff6449881ca7f705dc2b8819ca7f33e7c7d183611f1d4fde2788501087d24fe49f92a2a7eb) (q (ReplayFast.packedGroup 6 0x339410d83611bba0f346b1421b99ca0b9c1c0800904de20e410d81ef16e1086e41c826f19ca0b9c1c0800904362dc65b88d831bda3424a2b4b719c162dc47034e0b8afe160c0708d2f01d6037402e8cd696e30afc1e68b709c0f0f4c6ae82bf05720b04a2b8d191abe36146bb421b907209bc138838119ca0b9c00481f903f609fc10d82bf1c0e0f346b380e11a31381e7008b7181c234f210dc0b50a8614d410d8b71061606825b8c0b509f616042be84fd068a381c5b88e0b16ee4b4c5a04e0b9c9a38b42a185410afa14d40d083170f2239443b8938916e92dc659c8d9b16e1381e05a8dc98a8614d409381a09b371cb49ae421b9c2e07842bf85810afa160c5598aaf1572246410d8aa7247a23c490190a3156234e470383291b4a0aec15e8d2f08fe393a69cc53509d60c2c1869212843713ec27e821a907309bc138838119ca0b9c00480b51072366c69c82a29b370e2441c827103c213ec2c084fd0b0613ac6e48ab912320e646cd8aa69b930e2441c827103c213ec2c084fd09d60e5c1cd895b1682366e1a283490602085c2de8d938bba17543aa4d3983c207e40fd8cbd871213ec2c084fd0b0632f455c89190732086c5534cbd871213ec2c084fd072e0e6c4ad8b4104370d1417f8301043520e61c4826f19ca0b9c00481ef197a20e46c180e11a3532f62bf85830576518412f48398012515c40a88390702339417381ef016a0bc41da8d93057a32f40718d251a6a34e436182e2997b09546cd8d2501d632f26cdc0e101be33326c9c261104a0b526c2d15119e100ae0158de9076e37926c0c3b71ad9354e69b8d7486cb083c130436386c60d926a8c50f183533961c08009016a34dc6724d45871e16042c1838b071a2b7269bc5430a6a33e40d04d339c520ef47004d138b0215f43c287d699f315f42c1811b03a533b62c085830765339600483810a6a150c05a819e99c335c46b383bd1ad9337600e85bc997f16042c18cbf19b72aa41cd8b50997f16042c18cbb871a0e3c55c4c0389f6160427e858307660b141a3483780ae364214bc3b3055a0d1a140c32b0ff500261c08008813f027c1364009850203c4004428b80ae081a02ac5410b0215f429a87d70e361e42004c00905020b6402a8cf905160a6c14c829719ba16540748d388b2b15fc2c1946e852f15fc2c18825052e373466c859528de34d22cac8251c6a207c6d482c706be392a14bc5c703d2205441c8297199233542ca8cbd103e33141af82c719ad165636682e307720b2c66b42978afe160ca3785c703d2205441c88370d9a0b8a145c00900aa0a2c1418d0f104a342c2e381e9102644a414b82bd19d90a5e2f7820500b20b0c672428b80120a0402a8297102a20e414582e3052e204c89485950d96399a2cac6b90afe160432582bd0d6e0b0c2f585f50b2a1b2469b882d1b5916566d4882d1a690a2e01583b50b02160c1458297077a204c65f8e1722520afc1d982c11a720c94601428b9c7a0b047164009850201542bf85830516165400480a701e21b141718cbb01ba0afc02e8cd70772335265dc05505020a2c2ca8009050603c436282e3197600ac36282e319b60ef465f4cdb9b460ae47164cbb9976454414b4cbf9c2e0ae46cf4cbb8d1a0b642c0858303fe17c467887fb05aa34dc19286bf07660ed4171429783aa07ac0f381e9228e00ec2e385cd052d20de41b80e91a5920de1de80e91a51042e0c5831880570ee41dd8e1480130154140828b05b233e414d802b1026206c894884110ee002408544c98c7609b2085c10b007e174c264883707e61b1441b857f0afa125c2568c9b0cee31ea41bc57f0afa129c24984a318b91326085841f07e6115c36284f909d610e42bf857d094e124ca35862b1935042e264863b1b910026015804d08d6177c202841f01e232ec004402b83ce00ac0f440098bbe01342358405021618ec2048813103221043fc826d000600240938836821703c40854cbb8b8e1b0c2f693ff03d120ee36185ed0c1513266e48e31105e09b41af8d33000a39246c882c51b4d0026026846b0812101425e80090217332421a8dcc801309b4004810a805717442e385d30b7e00ac018803b099220ec7188d511cb60c3c1b08e0a907711ac202883721ae398ca198ce0906f32fc21a8d528b2b075441d883721fa21040f581e703d2000c018803b0b7e16542e385d10b9a0a5c141826d099337246a28dd908d613249ea429799b6397a145c28100aa340414581e9102a20e414b83bd19f90a5e36282e28517171c2e88d0b1a261d1c68a428189f213ec27e84eb05020a5c1458279054e340a145c055052e32ec409884105020a2c6c28d81103e364c69782b71c9d364e15a82b31a7136066c08d569b0b371415a8dd49b03027c136863728b60a3ca2c428b9976204c4209129051618ec417826d000a36446abcd5705660ab468e4d579a5e0abc6d242978502015467c8cf51bda355c14d8db7052e204c89488411b0237e416382cb1b3a207c6924d818c7620bc1368d25000a0b146c88d9c9aaf0a046f68cf500aa0a0c6fb85cd03d234264099129057e0ae41608d251b3a37e4678c0591b212dae03080288cb30f346b3428180aa0a0432c82791976204c8948b6b054a0aa46768ce5180701641004b6b84f20a94676832b19f91966140805519ea0a0c6fb85cd03d2) (ReplayFast.packedGroup 6 0x35046de824306be373232cc0610a8614fc27e839f079a0ae4162821d23de517c9d780b284371c1432c8009043e248c10d839f0bf6087403082b9070235046c184fb09d633641e68753061a338c6de47058cb2002410f892304360e7c2fd821d00c2007416282c705720e046a08d8303f607746668db71bf23494417883111a21c1414a80df19e91c162a0853f1bee193c8fb85bd1bfa1bbc3b885c90e09196641289230436196470088258012248c6e8821b9b06248c27d84eb287e0e0400484fd07aa1d1c4d183491a822094684821b1b4e385c1148da49a1337b46fe8e051bed209613f8825059d33166628de5199a08bc6ce49a38702248c1ea87471b0607ec0ee84fb09d650fc2a08009043e17ec6848d391a82087400c801d00ce352c18586fd0b7a09c416988251c1a268c6d34e0d9bda385c1208cd69a970e0449183d50fa6360c2a1857f0b0214d418e83030b621adc6a582d29c0b1dc46d34d399a12002410f892307020f543e98d8303f617ec31781f903ba150c27d84fd0a6a08541a282ff1a720c2c0d084f909d610ec1f38861017a00a2684c009043e248c6c181f900c234226c1c9230702002410f83311cc6330c2fd8061043a0e7c1ea83d30e8e0c8c668c15f24c1330e6688cc31b0608ec6664cc3848208d46614cd19bca361c11b8cd09bb338a41218e6499c709046714cc5998a08a41158cd0998b367c1208cc49ba336c41e68e29045236ca66ccd6d1b6209040308cc08437336410d8771045238826d3c5810b06369c60a83971635369e1cd839915b5350610f8de91c2a090c12082291c6a335471e8da29a3b165416949a386be37643b88dd09247160c2c09425134637b41d983810012248c1988e63066e0c6c3a38e009347369c00494251a82268c68e82b9066e0e046b88d6906c2358a6d3d425134635d26a0c5810b060ecc6a0946492470e044d18ce1284a34744918d749a3b268c6d88008924707ec0ee854109f614d42758217042a0ae416282c71a3a1d4c97b8da707ce482c4914da78a8214fc2c0857d0b7a193c33290af0fad34760fc81dd0a86150429f83170e424b4449191f70052193c14a80b2935b385c11a8d8a9347347441c49238b0215f42c189ad134e248c9c489a29a3b002468e82db001250941c08e051a8234746d3815f1a6637c470d8e4d1bd238346f64e4d870200242a185351cc6352c1684e4984fa0b426f8c8250daa01526d3c4fd09d6429268ecd1d0b0615fc571857d09362b926a0c21f0b02160c1d98d411bd934760048381284a381410f85810b0637c468e83b31a83385c11482411c99347600484fb09fa369c0f182ff1a3a385c1a48235048208546c58cd703f234e4186830b1a8250d44d18e511a9e12fc7244da789fa13ac85284fd09f60d1c10a81df0702150c2c0857d0a6a13ac0af831925a207e46a089ad134e4e1c1f38555099a268a6a0c381005202e469b4d1d8702002427e84eb066e395c69c830d061633640b58d41286a369c25f946d1a3a386e2ca8d369b4f386c1148da6a8db15fc0668c309a3b34741148d289be300241c094251c0a15fc2c084fd0b0613ac6f48ded076651b419b8e631a720c341858dfd02d63524a1a8df1097e30c469b8595019a3492a36c5830b0237b41d984fb09fa38341a34e058b02160c7028de91bda37946f983b304623674706c2b9066e51b46db4e058b02160ca3283b328d60ae419b8e05048638d470683611b99381670a8dbd9b7a0d84702546ba8d6367c1168e1ca8d708a41218da8a8cb385c1218e4a9b6336c46b3545f8b5a0864014545d80c2022aa2dc5fb04395166030805d05a134ce6998e46a84b0e040158d4507120e042a184fb09fa14d49ae8349068a077c10a82ff28b2516c0d080bf2849516e1858123031600a41378298a8b30e042a1853528ba067c0919425817200a29ccc26f27314d762c08583135a0e6c49150dba1b64d7411a845f19e94d7622f8cfca1b7117c6754d8d89f213ec27e84eb1b1a436c11a8e1a9a8b16042c18d4526ba0e649ffc39715d54d766a285810b062b3c1cd8be2a55f20c42f880590fba08228a9c82f106243f44375147866e0c7a2cbc59705f9399e417915303d9398e72b8de51b06088c6ce4e579cae35f411a8d9e9caf08a41108d868fb3172c3ec484390860bf2726cda519ae38f62fd8e3180c20872712c63704d9352e13e81a09a83352c1148d409c2300dc0f64e0ba1ea20ba703ce4707a235c21e5c3c9079635ea6d8cd5f045235b26d6c4fb09fa0d2266cce25045236c25b8cdad16e233626d6c24504823872673cce71b3a33341128d8299cf339c110822b1985339e66282371af9339672983d11ae93326319865a997b11fc8584b718486091466848398afa160c0e9421b9b5a1dc46d8400999ca0b9c10d883916e200246738dec801320e41c08009016a3394173821b053207bc0fd81f903ba0a7c2a1853f01c233240598d2f05a618fc65e4cc9870233941738839001202d42a1821b053207bc1e980eb03f214d47038cc900ba50940d04e07801203ac5b88839070202d467282e704360a640f781f906be335c02e8d09a8f6022a5b8c3810012339417380ef1bd120e61c08ce510722dc41e68d7096e320e41c08e469073002405a838119ca0b9c10d82991072150c29a819f03420f341858e109073))) (q (ReplayFast.packedGroup 6 0xbfc0f18195062a002405382a704ea33842d98315076a15f427e858309d633e40e9816b0082507a14bc009052e0252382c557270d16fe27d84eb0f0a1d5214bc3b50056065427d84eb0e0a338414b82ad107216fc1868754907300ac1da81950e0a338414b8389062a002466b89a28e0b160c2c083b500560ecc0ca831500121c1441c833711a2335c67c831891a30cc402581fd0bca341241cc5830b020ed401583b3001213ec27e83471cc6331468087f7861a3412382c583076a00ac0ca8315001215f427e84eb052e0ab40e98cf905f205ac02087050dba508c2df4705876a002438287f71a0235023fbce291b6608c473247058dc22dc418685bf8b7e1c146c782231b511c16118823d1af916fe6cf8e1d044e361a015c195001216fc3fb88d100561c1410f8315076a002427e84eb1c2e35d441c8cf905f205ac37080411a0a392c11e8ccd0bca07f2491c04b28451fde0ca800911a238b22dfc195076a13ec27e85bf1c5a351491c8cbe8b7f16fc6c08d748b7f06541da84fb0afa13f42c184eb0056074c67c814902d616fc6a28cbf04a20d222dfc1950056002427d84fd012a094412e83491c96095c6a78d8b06460c6401d86f70606171c07a909d22b20422015c02b1a11065618a85bf032a248a2dfc7f7062a0ed42c085830a6a13ac66e8ce3060a0c241839213031e35d41d98337064a34fc6ae8d5f007616fc84e88132252080402b80591982165468c45bf8b7e174c2e885cd1cb639ac026840899c71fdc18a818f1aea13f466e83b5001213ec2c0858307664e341a349ad935a37b266ec315031e35b41a992bd001216042be858323a9335e2ed8c03809607f24d1c5810b0635d46ae8d6d0766088c19b8d5e8fef0c541da84fb09fa0e246a28349068a082c1838cbf12461fdc1a9818f1ad9248e27e84eb031e05a23fbc38d0b02160c1c78a2c862b0c5467587f71a3233a46ba82b319c2248c1628db0924735b415f82cb058a358c6bb8d5f0c7617c4a21883121fa1f74a2b87fb1aba0ca41828d688fef33ac18a83b509f213ec2be84fd0b0613ac4d1892303a633e415982a9056e355c0a48e171a06353c6e28e4f0be200d404d863b04da20c43ee87f70212001c6c8834d0411248e4d18cdd19d60c541da8d2f1a7a0e146718922934733746758315076a00246018d2f1a52349469e8cd71a1634041c28d1b1a1e268a66bcd251a52002469a8d3904860252601ccd71bda33d41c282bf1b6e026c6014cd78afe13e427d84fd0b0613ac66b805d01ba0e1404b80ad180603bc6814c03876a002416582c518060c14731809504c2343c6ee8d971a2a39bc01b81e70c76515266bc3b519ae00242c085830766300c19b83051cc6097c04a4cd789f213ec27e84eb1a0603ac66b4d099c5a37b41de8e1699d70024468c5810b060e3c1c68acc862b0c540048ceb1a12343404a8d331a1223441da84fb0b0213f42c183b304160d1c1838325060a0c2419b8d151ab639c46cb8db3006a174484e805922a20802686c31519d6342446883b50b02160c68683b3052e0cdc1538d971bba207c6d94d0d9a1a51c418582969a130ed469b88d1076a342468682ad1a8338a46cb82231b65343618282969a130ed42be85831a12074c46881491a1a398c6618cfd058e0ae40c6833705b633d46f08d491bf236dc01a80f7105e04243fb88309a1b002427e84eb062234040b54d099bb23802675c3b5062a23446758d091a1a34e400484fb09d61d541898331012934e627d85810b0613ac3aa8313270a0eca686cd09076a34341c28d0f8b0215f431487d69a1b0c5446885830b020ed46848ceb1a1606340048d0107661d1c8a38e63012934062ed8d009a1713f42758839031a05aa684ccdd0629340612d8d009a0b13ec27587549a0301140fe4cfd84aa38f2675c3b519d60e1469b4ceb876a23444918cdd19c70c2414bc4fb0b0213f42c1829699bb0ed469b48d1876a038c6828cfd07760edc67a8d151a020e1467e85810afa1f5c46889230d721b643708d0d0626343c6858ceb0bda18cc23f85c7047a182434a889111591c163828e5299b316a43424ccd9b160edc6c34b718a8214d43c88922862b0ed4004854309f616042be853509d6067c0cd838506220c546ae8d6d1af61f5c49187551ace18a44d1c2350129248e27d85810afa13ac3eb86e10ea923462c0857d0dbe1f5a412c6dd05f1002600482e907020b9c4688055051e34dc41282b31a320024174838105ce234402a828f1a6e209415a82a71ac635dc417800907020b9c17488d100aa0a3c69b82890afa16043eb871b106243f46748d791aba174470848d18012209415a82a705660b9c1c08d7b1a6e33e4143828f1cda377469e8e6f1b2e454c6ad4825904a394c412800905ce0ba41c08055051e354a412c38100120b9c17484fb0b0215f427e8d4506920d14180821703be209402a87d7051e42bc69b935d1ada0edc6b8482589fa13ec00482e7070235141a481df042a0d1417f8d7b1a6e02fc05c802926ba1c1671483b71c8d1966138826f28be337410e421b8bfa0872004c5430702248c004821f09f613f42758d8303ba07e410d87550eae0c3418b81010e0a37a46f28df31bc208c41238d9d199a19641ae8dec8e0b13f42a1810109d613ec3ab821f28d62dc4030865928ca0d1410e945f04de) (q (ReplayFast.packedGroup 6 0x47ce2d185b10d0147ae17383d29b9b15ec6e64e1d873a38728eac0a7018d474e36882ce9caf15b48858e568ef7202c3bd51c3883212328ccc0d90051463e2a68486a2a7454c13447378e6e43428b2c1f90545456633285bca2a74c94046514782f24b428a1c3a721a1436e1cf83d2a0ab0b549cc82d2a05b07bc9c247f387461f1c3f9500f85de0f62727c3851c9d3ef61bb819c9b4f05dc81c81bb0146369a781c1a701921232760c3810b0d39c60e6932a9cdb14947364e6f8bbe4f52736c04107a60d24735c2511ccb01840474e5b85ce0f5272bd11509a5394e0ee83189ca32c2c37f8db78a3636da727c573024e1c949544e4da45a500a725c12d237938369a48e0d080538f61b892529c5b49441e14e298a3a46a2710c2db0129223644688c49c3b04bc0a891f30ffa14c48e891c29c3705d41c692009af3159c28a8d789c2f3ef47dd835f1f25385635483ad05a9384605f83811c1b048c0cc4e0782f602e40cf4e0583de097a700c3e9096e14126fec2b1055a1eda2c5c4f10b1537e615382a5069137de09a81009be713a427b81689be313bc9a34d8f9b1e08726f6c17b08a602ca6f2c1e303be0d1a3c1c5730a9e1e0c0cf4de1a09e415425f8f6e9b4b0e346d24ddd888210ec6ecc5d910c1375602e8041011d2116259855b10c51676422859c9ba31aac9a74dcd82ea4d826e4c3ad0e7a04ec91c4dc586460c6437b830292430b7404a491f923e24840144dbd827201fc0b34db7823a44226d9c385163e04548b2819e9b63049c0ce4dad8ace145409392129b53156c9e24da7828203e40144da587160e3c56e4d9f8abe4fa26cec0ad27c9365e09992e691971efc4654d8f83be517a627cc4f2879363611e944e8893146498343e587ca112243dc3e510f5103e1f1840e9aef16046bb4d6386f2358a6c5c75d2395034622980d09b0f15c49774d838a3e4d625ccc143173107ae2c0919883ab07540f543f780720fda27dc1cf09f534963ae839523d5216e1b4885b10b245f44768d248f67485c0d5473b8916122420c94108e6f1cec39b921b0d361eca6c0c4b5228514ce878857b0ebe46940ba84df0a6535f62a880af231d1076031842d083935ee1f3856d1af3049c2664d77896e0fa429387310a0935c61b893e89ad348341db83b91f41358e3e68d5f8e361e2a6aeca0b1b36264a6adc5110a1a27d26abc7d307b9354e2b9819e9a9f1464a094d4b92ea275c6a4c571018a11da685c56d1a1535061ba83dc9a07340c9328233047e3fb269fc7310f86514269ec76d0aa134e629393749a6f15cc0938725267534d608d81989a67095c0fe4d2f8f1a153c0ce4d039e0640b4112900e914b3b0468188a51fd608dc7634d2985ce4db2692c1751a430e6c68dc7991a3313940d442f785ee0f7268ac581096e0fa4671c73d19c5344e1cd93429a1f33e468689af935e123c24f89b2935f272c24a89ae9a1b0f9c1f593ba9a17146ca184d098ec616041f584b70ae605dc2a84d0587ce0fac2b7867308ed340e7608edb1ff6089480c4cf987ce0fa49da4cf58a4e4a123f0c2590fc133ae12c8cd699d314642b684cc99cb149c25b83e90e6a338e09d850499c3050c1a44cdd8e36149c9394ccd83de0c6a662c7bf26612b56a1d86810c821eba444c55d1112131241cc6192659191e2fa86470b791df628f87c10e624e4c9ac47758eea14a43be44fb8ace514a1e5d1d324790cc62df83cb066220e41e9433180120cc404a85bf09fa13ac66283cd09f605b40448ad4998b16fc1e583dd1073073441c802b001237242064ad58afe15f456a8bb9092e2e9256ac49b095a2e8241cc5bf15aa20e427e84eb198a0f349224cc5879616fc56a81cd07b92b5641c85bf09f72b54004857f0afa331427d8ccd149a2ee45e5812d019a1d74973839f170d333624d9373177913ee27d84eb287d33162bf85810afa2f34660c49b177d32fe2948531237d2b5600484fb0b0215f42c184eb159a2864563851115aa50fc5654b718ec21e6256ac3890a0e1cb41cf8aba935b2044479879a907316fc1e583d303160c8c1e585bf07a6002401581cd0e421032198c3cb1cc60f2c6618061043e16fc1e580090b02160c1988cfd073e0f4c1ea8ad516e220e4a198d8d21b62ed4560839b135920e629f853508ee20e4023808e96e317ec2ea86db0f9a18bc41c868695ab16fc02081cd0115268e0068017018d102602685df0811234661488a38946307234fc6a50d3e16f23fbc20b068d0f2e3fb83cb0b7d20e629f8535086a11c23fbc0090056161c672802b0012161c41c87f711460a946b183d11bb9228e1c48dad09362b5241cc7f7071215fc2c0857d0b0620e458a93db193e303c0668dad055e0a94690483985de0e242bf857d0b060e6c5888b0507321a4456b8dad05620a946ea47f786be381c2dfc02b0012161a18ac11500510a5e32785bc832b075c4514055a7fa1822015c5830b020ed401583b3032a15f414b821f04160c543fb82b305da20e46bd80550fae16fc12c8d191abe358c40f8d5c9073087c1da857d09fa160c2758cf903a605ac12b8323107236cc69e8ddd103e365a41ccd1300a91fde18a84fd09f6160c2c083b500560ecc14b820b068e06542be84eb1a66338467c81d302d6386c1688df10fee4e1218ac5830b020ed401583b309fa13ec14b820b068e) (ReplayFast.packedGroup 6 0x12c4478879b0d1a42fc64a8ca109971c6426549b78d4606942c281d3136e12c42568c74936f366c9c385590aaa12b44fe8a7514ae29e428c89b693fb12b49c385550ab204b425891bd18ce31cc39385190f9a4b024dbc7cd0e32490a351c1a50b0a074c3e992e9112e428c4db8cf926024ef435184d909ae14448de8a968d47428ca49849b131a366c4fe95070d4632624c6cc09131a1a8c5fd49b7a5d2225c25690a3034a16140e987d3257a29d44db89bb0a22524c24d8c690d46316a974c1a50b0a074c8788d2127564ca43e992e914c14eae3e9903107120bbc9d553018a321f4c31383f9260210e2690c17523a243c43b08d20aa4b04cca92553faa7e527c64b5545a57a32b2aa1c67708ed5506a1a8047080e178c3aa553f895a3182a9ec50f0a12316aa9dc4ad0936318a474c8e910c954e687891d10f361e742988d18a7a70e54432886b1192474490193d309c154de916814eaa6b0fac1f38476aa671d743bc5531882e4b2aa97c6ff22e554b61a683c4aa57480ca4953a98ffa48ac878889b275154a622591c2aa3f01cca8f5527a40645f49d4d4030a564a7a65fc511025a0e7439693a9197e14ac85a55258e5a42d246dd1d90a46236aa91c51924295486313843caa3f0d440aa41ad825a06b2a8ec5112925546e3e983d4a8471d8ca29917f0d62508a83dc123034141e683c842520f54fde044862b27ed261625d83028c3b4ca44c246158c3a1852a8cd32917c5545e025947aa7ef14949fb816aaa2b037c77e46158c2a16f2a89c13902d554460298406aa1f113c059550d8cfe0a82333c6670e2616f43918666a61f12dc987550b9b92388231ec63d2a130f94419826caa0f524c8518cb0aa0b126c60c4c3f987e12b468583f91841540e25684b1183d540624d8c30a9ff04ec3fb407d80fa51ca729c1e31ca553f603f90d4a15b149485654fb87021c9494850cd8ebe1564a4990cd0ef153e6a75943890eb1fe443a54f78aaa1302a7ac4bb09720c0aa79c2e117112ffe258849b17fd53c604490d4a9df112c244524b8afe492aa73c44b29cd53b62338484a333034c8cc54eb8ae253aa948c5710cfe4a44a1c54eb8a9a060c23b54e990e222baa0ec8e10691451e08a9146a39b15c4062867d0546179c23b50bf88964d3a6cecd9d059d1a8e2b98673089642fc3518475031e4734a0e9294a9cf15c41fc916f031611c20f5c44b03d513162b884c4954b0e1455244c5898213141f68103104f209c23854e5875a37f41a4523389ee04e491954e386c23e62a70c39717b5537e2ef8860a9bb0e6c1cb8be2a9b700c4a6cc5cd2139535e9378fc4a9ab230c1e1526f9f620ef47e94e4da7ae49bc2958e4ca9a722544145213899a4b3c90954d1a6ae21aa333d2f70cce1e428f0d1e12145533e0f181df069553360fc8298a9970edc1dd8fa2a99304a488554c79ad23f1a927c725249d1e263dd87630f114dbe0938725070a4dbc69b54c580ce0872a61c5df0bba482aa60c5df0d0552fe1cb91bea97b046c1bb9440910b15c42a6888521a552ee2a6819ea2bb01a48ae51bf8ab246faa5cc6df0d0d4ab6956836aa96f0174014533da67a11c2a5ac88f119d475602091d49c2b082c70a54b382ea216aa58c3711fa552be32a8bd0a95b366c5f854aba76647e2a54c2e10785344e0ba8d12a94f174c0f654a5819a0b840ba838d06e21eca90bc0a508a91ebe17083c48353485c0d445918b221a9c29c853b090a13fc3d754a3a3f6514aa50c20b0e7a0eb41a4549f87f2342aa4ec2db078d526e2ae91f89c5b0dc43af8e2d0eed526617080cd0f65525e8f09492a92b15c4062819ea9271564950535ba6b62192445c86d1115524635a9452a91f04b40d3548d871a522e1d68fc6a9130b741e3548783de09a2330c7630cc1521635486b51935520e1c29354a9033cc476e80df1eb550660449418a8ff1cfc95b547d85b62dcaa3dc27d23a951d62ef8400a8e704ec0b554718416098a8ffc175071a47fc0d5546f8c9a1152912c5152449452e1f4914a881f08142078828a8db3774026843aa8d707bc2c353c1882214749e08e28a8cb177c2ea8438a8bf0b84639545590d20f12a29c73d075a1edaa27c73d075a4342a21c0b911c1507e35586e6a05b0b9481650e985ca507a2c8c7c50d4e1644874889ea87f0b948169433283d50f64318808a8631cf41d687b4908b111c422542b8da20b42a12c2e1179119861c285730cc1508e3c892f7215d507e1058e04a7cb14ec9f2528b8ec619863dd86612515209e2a681a08017002c41354138836180aa08c17b0aa14fa61c6839b188d4f962a781a0a7b745b410e52ef8b3e4bba69ec5b70b660fac69e53d582f6152409d8de51c0243b48da53c584ae4b429ddc2b904c12e4e0298b92a76b100c2009115008e176413453af81263ac288fd11f01194e660bc8302a727040c9aac1ef06454836a15831a89a715b4269910b241a4d529b7c56d09a6442c0cc920d17214d860c38550a6bb07740f08298a6b30e6c1cb8c0ea68f07bc14c534382ea1d7c1b642f183de0bc299dc5df0c861a02996c2eb07a54c9601f85d307ea21dc40d909ca60f191434052ef8b521a0286dc2e721b54b9e02e808aa5a317941438c02a55309e48ea52738bc649960268860a4c304b49b75251851e1a1a275c4eb0aa148362ee85df09a5))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9e9b383f2ab4f140c9e955a5a8a2175c69c55a38a4e4dda88cc35922321bc21fac02f0b86109425f83f529d21832ad0c5cd2889567e32a8bc2ab3b072c2b39590ab371444283559982760d12acbd52b11c9403e1d2900eab2b147c3ea856506f2358c38d94cb2ae5369e09183a51b4d564e1d48377038605dc98e9591833a501cac7c1231b4d56361d281c307a5562e3b081750736216aac4c7cd05ce0f72ac3c6750f92136aa5ad4d107854d5e26b93568e0f52d43834521823604ec293831902d60d1c0f781f91cc90c7e37f831e839307bc41c8260837b0a7c188829c8157072429080ab0379561628f87cb0b1d560e28f858f8ace07142c7558191721da466240ab815606e2aa3c5590a225344aa3477d875a1df28ebc1cd297a4f4c70880b923ad21763af885d0eed55fe994875f06e243c4907557d875a3fc2abdc7c109f555e61d89278a7a7046c8f752f590ca4f4c46191d109ae4bd2abbc51f2aeb1f2c942553f875654faab9c78d0ea21d4c2fb9294aae30e9493c556f869e46eaab6cb25247955ae33f84daaad3050ca50539ba7361eda337c66f0b79532e38f85d50ea1531e05e80c3005135a6a638d6929963eea89dd13b1151559e39887b4852f12dc25c85450a8e0a5a469c5cf11a555962ec8406813f18dc04f556388ba108c1f948d3897e45244698708918312fc4609148aac33e5c7e3835d06ce3e52932c5d924c93e5e1ae83611f2d557e2fd955d80da08740358504a1ff43fc0f64d859b0a4272aadc28d1049556660e84971865003e00b800f011d555e13f8d00aaab038c78f5553802e003c045555184ea0b42aa7c6bf1991553635e8cc8aa974b9c02e927901b91bc637882fc85170ca4145554984464272414c829106a0016102800504d9551e1a789dea78f0d3c9e34b1d8a262c729d7c075275d491628084ed248954fe0a180db2a7705dc0df4e0d88ae12f41f78e0d1d5554a609180bf034154660ba81a8aa130eac93c55078522335aa80c225046e406aa7bcef9084a421aa73c413087d4f3e0118015018d45ae0108013018d357e2f18b90994b32946af428ba25220fc145859b05f902ae0b6816900ba010c05543db874a0f6a831c6c50d82418a3ddc7630f7645aa6d3c18b1b4d4eae2e085ef084e1b1c305534190e220827dec1c302ee15b40938fbca61f160c0bb930ea6031394474416f872a1d743cd816f253d48ee0e6923aa4431a9c3b18cc4a38f147c2b3889e9e07149c3a94d939fea40041168fe69abf3de47bd82431efd34560bb81ba994b329411c82351f7d32967d4823d1f410cd6396833499330ba434f86e489b70e0c6af448189b612044314c958e7a1eda0dec137039206f2620c1c5207130fe21283f29803540c60e84af1885277e1c59220910b147c3e0858e8d471cc43df93408c3b05d41c681aa89ab135430e86a3039a12b485189df270e366c2ac8c0123fa2f6c60d813b0e6a2212600d0a3187d277e611949f1881187630e84d513be26363b187b90d6a4cc230ec4d5112e43c44ef8731260207349948c010c3a04ec44285271a2a04ec398844b0ae21ad46e483ad28a632541a487690ed6046c10b816b0b7a023c02080471b2611da30ec4d5112e43c40ba89df0e624ca498081cd113246142258be10d6a156485f8587192a32640629329180215c430e86ff1319326609585011e05187630e811b070243ac8884c9581b254a24c6c75f0a4e1dcc328811b257a26342394c01930627be09d89eb8e6a37924efc89721e24c040e684d51a42546409d8735110a12b4611498daa8205aa442d0c9217e0b2416583488f1315c433f83870f2118f63e18731273d13564f5849b095a12c44ef888508ae428c4c684d50f1254fa26ac38d02ea15ec2ac875f06e2524c26c84d5234a202442c886306d6028431e498d910a428c4f5849b095a12c44ef817513de54fc8fe89e11932325462d8d9b0f92189c90f898c93df428c24d8d252a76527c64c488593d6126c25684b113be0e3444b90f1234a04ac9948457279e22844368899230a329466e888493bf073460c8c35293e189ca8091c70a4e4cdc9d54789a3fa27844ef8789192922166bb87310a4e27bc6008bbd075a3724062834916d2046c10a82db02d60f0c1b7888528714f3e0ba838d112e43c40d580cb113246149e754a3a436528a3c4c7170f1153063108617243532968788d2102ea06ac0658457177e4f3c652838702361c6c94853cf82ea215c2ac875f06e214cc3bc836b0c6a54229d5cd2118714e46293866ca6770e6c1c68c38a6470524980c6a30b0a06940e987c30e624e7c4f552e98a124f3a8c9c50929ed1196232933a9b53142c6d44dbd8a4a36f28b0ce5322c119660ef8658a2870e7c9c848d98f922362692c5591a491a863df86a09ae314348c94a598abe35c24f5c6a3034a16140e9857114b2450c24d85230e621f0c1d387b50f62152c3b484b113da27ac8fd83fb01f611ba8a1ca590936450a960d2bd0819450e25884ad18bd2feea60847094b306942c281d30d4627f639887c3228526de99187b48d471a8c4db89fd14b212c45504a598d4626dc4fe8175025a4af42588caf2146225c87881a7019203348648ca293fb148c0d2858503a6366c9c38761073615642aa849b13fa2fec54a8a590f9a4a125fdd4e707f215ac54749fdaa4e) (ReplayFast.packedGroup 6 0x5122afac371237557ce0a1873525f14f0e28f8b2b0c4e47642b093c2a47f144c91f55f183be077413044e78966139aaf7c5e327154fde9fb8ba4a6ff1ccc39786ed26fe1baaaf6cb1d174957ae76a8ec304423ada1edc2ef07b51f863f0831aa73b175c9ce4c3f806630faaf4c01d004e051c70055e78e62148ca608756abcb407411c9012abc71c7c387921b0d364cc2af0c11b06ee394a9cec7312ace4e743d855dfa2ea4ca452055dd812a2944565838d2176576e95e8bc4abb3040c6b855d780a2100aaeac5112a3f04bca8f55d3948204cc50c55d1839a161a9add35b077d48b691693c6ab9b175436786828d0b18fc3698684a1b315443b190d8ab3b17645c8553991221a52a96c3290ff522ce459860ca29300f48a4428b81ee0a2a467d129119d548e159954a9647094c59151678bb2442e026840522162182895c6dd22cd0fde25f912b07ed34ce0228d32a973011c9b1549d89fe1d3a3c3c78729711fae30687eb00f521d643a810c8ecf107c04640a58d0e1a142b9876701494b2616d952c954b05dc5524679971e19e291cc735247142d61ca953889bf073c96444dd89be137485a549791da20243b084e123494c0e2919302a90f148c39a9376a8ab3e0c7bc82251d414fb61ca953924a94ede26b8154a727145c0494abd957a0234020819aa6eb4b6c282519f872a34848cf525f823a146c0b552498ec21e6a8f5c371292e0f0a8bfcde70ee237ea8bcc1c1026e036c85b4c138eca4bda608c5190e424dd2605d25f029926de9f689b6980f1c84a914bff86ea47aa5fac56308e12fa631695cc8397147c0e587d523592e26098911889b742bc26d4ad98d1a1e6a041c08302d529769e8862e932f45fc999458b8b161cc40854995877e45e48ba410b9826265456c949d1816162c0858c110e4e45ec7258a5c932b162c281810b182226544cb81771712302c0e290b7163e048c08a8b8e97bf0e3c3cc4b89895a129c5ff8be9276e2fd2552c1c1164d162e5528ad90b162cf60e092488b175154605810b1822162c5ef8a5d070a4af438d8c072b3a225c44d88a123a248ac436948706a62cf48aa8be900ea573c6098511071e1d842708b892726053a9d3c71b070a1e2c90494cb274e1d42ae7c71b0ec61ee4904559da8aa428c6055487a8aa302c95e8c07021630442c58bdf14ba56743dc8c132146225c8e8838f0ec20f142708b8905b20b6c95a84ad167a01c45f4862d290d56760858c110e360e142c58bdf132a265c3c592090ec61d943b38c13071e0f145c482d905b642bc59e820f03912a960858c112b9e5744603959d18261d8c55255d1ab9e515460585550216304438d92090ec64e1c60955cf82163044ace87b918255676a2a8c0b293b4af49c48c06a8ab042c608871b021630443e5851f0ea534562ee86808eef48aca2a410b8b162f7c1b88d1502160e3c1c68c1315b255e40e28a5d1816156428892a1114221b43bb8b3d06a652723bbcd150b162f7c085838d15b20714605855906e21d7c1c78c132af2297428892a1113246143bb86ff0e6245542568be8821734542c58bdf06e21d7c08581c50382302c52e85590a224a8444c88a1230a21b43bb877907820f0c37f865106a60b64a798b3d070207bc191818b0545042e0858ad8a17704b442ec3532175042e0ba8d150b162f7c1b8810b14ba073c08d8c0b0ab2230c1e182db29e62cf41c081ef06320c8c17d86ff10b9042e0ba8d150b162f7c1b8875f22ea04b471e880903520d4c42c82d929e62cf41b58369070207bc13582fb02160a62923c175071a46fa68ac58b17be34546058567110a304c1c783712b3a0ecc9238fc6ab3b34546058567132a265c0bb8b891c220e040ce8e07022a4b6c5c790b69a2b4af4603855d0b162f7c1b8876f132a265c2c285092542225c45090f110da567452e917515b2573c1c48d15027a57445c755cf8b162f7c1e194f307023f4c7e383b10fad56762c58bdf27a604ac09b91a515b1491e1c08b888b17573c2c584a717ea12b45f48bff217e0b2c86447b582ea46fa2c5c58b18261cc43e187b50d6a574a2c5d59d15b2162c52e924703a2302c99195d4a48f573cace8ad9248e4dcc60855d58e0a2fd2923d59d15b21f3492355d3a3462ffc605559d932e26541d281c32072567496d95d19c222e22acec3a506ee070c68a959d0146501c2b895d1181556760bb8995132e0ddc1d2959caba3129c5fa458b8b162fd425395ce8b1707344ca8997297a0ddc9e9811b018204e499c416d8b1605b2ae7d1a3181557362918440815704dc05555cb83c6077c1a04c3f8b8a30fa002c5f10c760012ae4d129108243cc2cc88a8ab8f13e4276850109e64f4412e842f0c5d57160e090b6ab8717543405581ab021b8aae0c3b101b61edc2a5854f091a14040df51ef826a04448f74e15841638543548d9cab7f1c6c9b24e6d839a39b2a8cc38d2a3156f601b95bb8c6e026c05b95b98fda09b25ccc177173156de3d482d0ab6b38842c355b39e3e037c7505107a20e02da671c58119c556c609c90e4ab5f485c2a855ad83be07841685233826a48ca2fbc5f727a243748b1c519080d42a6317873522c5422e854908b0d8e423a736c13b243239c4a5e84ef1cd9054e1a8807302a556ae83a900b0446409a85dc0730a1a42ec81855a9823652f473893c50631)) (q (ReplayFast.packedGroup 6 0x143425985771a1205dc50392b50aaa428c8f18071112e226c450836f108e48ac43687c5278e0f1408182d92872276c2238363065e07fc1158e0512b1253628f87c10b1d1f864a695830fc225b468489fa92db27d43989547131e1a642918495137525363f087b90f7e1f044fd89f913ea356c1b895472926263c450886d2be62534495c35329111f8628c8d7a8fab1f844f989af0f82147c3988d3902561f544d083e70b1e24ac8d295cf101227c48c28d7913c2499c4a5c6ff29351f864d787e113e21f2c28f894b1256366c942898a929726bc3f0958513e1242639a8d388fc326bc3f089090faa26844a5896d11ba47446c5898b0e6a147c34c8e3d125525b63ea89a106e233e44f0855d2a6626bc28f87e112120f9c00a801d0ace25b44f687d1165643044d9808d139601d46bbc3ef1dfd25b64d785670ca219544b689cb018a54d267cc3e71af226ba4a5c9af07ce252c6bc89e092971f8448487d5134226bc28f834f13161cd434c892b06a6252c52889ed0aba2f4e1b88d21233e05d446e816f13d31afca9949af8fc224243ea89a10b6616dc4f4851119f227cc5e989f12926225c8e88d8b131635dc49587350d321db4291930f0ae226ba6bbccf913e62f4c9f189f097a71f544d087e1121227a467c89f317a627842aa938712561d841c790a3112e47443cc8727247a262c34c85231366138444d922b1aee0d4ca034d778fc22c744844cf993d21cc43f089090faa26846bb892b276227c4aa3898b19f21a62a03d5f312954ec66bb8d09125535de3f089090faa26840ba838d237e573c4f847e18fc2262c9d8892b1aee366c4f947e18fc245c44f453b18fc224f44f44d778fc255ec4f447e187ce342c4f087d5134212dc1f485270fc227cc6bb8ce3026e262c49592dd872226023f0c7e113e21f544d092dd131600ae0158ce4a5bb0f9c68589e10a121f544d0839327e90bc61ba82f09a7315f428f8e008fc3343c25889ec8fab4af44f085b7004e16ec8d1837713d21f544f8871b0ae6573c4f98d3913160c0c90693b11256070ca0392dd050e1f8269cc7d513e21f348d189e9250a33e629184ad13651f563b791a313d20ddc25b87d51256160c0e18177238234f42b889cb135e129467c89ec8fab468c4f483770b6e009c0ba87d526e627cca27898b06060e5ca728d39039a56a41ee54e5a37e2422a27d1a313d24dcc4f987d506ee0e8c1ea82e712d91f563e187d513e64f8e9b989e8a6931cd434cc5830286380234bc20b05f1166634b85990d3145663389158a67f225441a531b857e0f52988c2771a654c0e2b8819ea0970b7c1a8904aa5bb1f341bc83dc9ceb038473a51819d3e3a8c1b08ea698274d24aeb819a97a70f9c2b54bcfa926135c96c48ab87124fd20ebc1d70be222aa3f0c7cd0e36358c1bc875129961f841ee497992f223c25e2c12f17892f2e09982e11c352f1603a8513069e1dde3bb8154977b4afc2244bb3839e28625d4c12d165e0d3c5de4b8ba346161a565c22320911c4e3898c1294a31cd4afe497f8e6a4cfa224c44926362f2a3e3c54d08dd11263e38587230229442248b8a8f8f25fc5e98acb0f8e2e2e2588bce95971f145c5873d273e578a3d8c3a30e7a1f0caf387b092ff1f145c583a126222b2a3e2c7c515964c6c5e5897f257a2f144c0c175127d25fe3e2839715951f168c08a51025e26044bf931b1796144495e8bc52146226444d86112456575404a8ba90a4618b43e286ff0e3e1c3c96e919302060fb45d98587069e11240aa8071087e539c98184ff0b7a1f5c1d891fb27c52ece5e581c306ee4fec2538bb297534c6c5e584ad17511f165e58bc52146225c8e891550e6248f45e945918f8a16428c0d44f1716576c98d8bcb214646041e58bd2a3034604abc8acaa89f4604565927923020eac5655181abb64c6c5e590a3112e43c48c0944f2bb64c6c5e590a3112e43c42aa938717a60eb439e86b50f6e152ca7285870c3a54460648488a9cb4c6c5e595db0aaa4e1cae28bd2a89f4c6caf18bcaa3034ca45c550798e7a53925dec7fd1639212e0908c068d3704cc425833488934c6c5e58bbd0e621efc8c084492146576a224c8a110da226c9158bbd0f7e1cc434d931b179614441e282d9251a2e2c097815520f2112404a5079a63657545e5444980e218a49b2844904d2476438f951120f22ea2946c7bf289d2ef65e9931b179657745c58cbf15964c6c5e5849b177a4a3435580db175253bc24f8bb2abbb2f4c98d8bcb2bba2b2ca9f95e389362ef234dc34f06a62e2c04a869b2be62b2a34dc97f13020d3c5c58353012a1a6c5e995dda6362f2c988d2bd27122f1234dc6290f7e23549b284ed0e1e1c7caf1869b26214c6e2b3931b25ca2f3a98dd31b2346161c0e781c52bba468c2c382e12bfe4c6c0e78a51038a2b2c8d185870e6a1cc45c58bd324ab0e4c597834f24a957fe98d91a30b0e071456581cf14a2147caff87570f822f4c1c7849d177a45d43b0881111e61e6c34684af09522ea485f8bb2abff18b42578ba8abfb147c3e8933ea52f348494b5151a2a220da98dd5fd26362f3aafec4af173d57ee0818198a35b147c8d655f98a324422ae2c3a31cdb0ddc7365319826e57125cfd319173e4c6c5d34b9fa63212a45cf91f18ac647c2afbc69128931d741b8838f23bf477c3cd5151a2a2) (q (ReplayFast.packedGroup 6 0x12744d54193a346267a085c0751d2d00ae085802b0a3e0efc0c9832f122a55d447f432f83260efc015857d19ca45ec4cc4193877e00ac19781930216111cabd917b1b362852223c3250a3e15f4af487311b36245a1dfc02b065e064c08587d5077e0dc40ba838d0926241c426949912250efe015832f03261f541df837102ea0e342be8ce509f61f44a4c858a877f00ac197819302ea1f5427d94a5145e0efa1efc7ed1c490efe3e087d1142500ae3ea84930216062448788f5065e064c0ba838d0faa0f9c1ef89d71a1627d40158a03019a06ac404881110b2461447983bf1416111c5038d05018a25d2223c76106e21574a9992d906d645cc2e486370cb61cac394912e877f149c0ba838d096e0fa4351928719c625445038993069a0b6c1b8935a80570624085890f065e064c01589931aba04cc0ba838d19ba281c1b882e103510d0e1a682db077d0cbe0c4810b167a243c28f8583096e159c0bb858f2b0a1f0469e4193831224c408584df11ed062624d87d482170cbc3ea810b03261a641c783710ebe55bc3f0873503120d0c1a9844702ea216c690816f237e0bec46e869112a2082c1a38a03257a13c431489f512961d52223c34306a61d7c1b8956f0fc20e3c4988919236e1bfc8ab849486870e3c1b8875f1c7a0f048c1893110d6135ca954189896e042c3b7832f0afa1f542b38d3d02e2064c34c83710ebe05242bb8015003a0624223855f09220d0c49a87d114a2438c48c808b030a01cc77c4343871e525c26e8862831312dc085876f065e15f43ea85671a7a05c428f81930d320dc41f385b30b5a1dd442e8929125a213426686b7126a06040c4834290bb38f40b783530d22217495e89f890bb294442689488fc300540138023003a1f8448f87271c951dd62ae890902561dd44948e3d17a60d4c4ec8a5112911dd61c7884d0eea42ec16d95f71269213628f87d121811dd63ba89350fcf1a4417094488eeb1d7c2ae838f06e246ac690949717a60b6446e885912fa255ca99836b070207bc328826b05351a6649d812d071a05d471e91ab237e0d3c1a98a0b1336256c52882e11425064e2db832f0b66042c3b7876d0faa4c3c2b385710326282c24789dc83271f5419785b70b66042c3b7876d261e15b42b3857106e21d7c1f3838f0d3227d44eb956f13264d2429189bf07de0eac98a819320f91a661c785b70b661dbc3b6930f0ada159c6ad857106e2524caa38699091e262234cc8a110da0f041a995f309262522085c7d5065e16cc2db8699021624dc3b6930f0ace15c4503848f13b5042e3ba838f0d321f541f3856b021624b43f389312146225c8e889591a1e24d224ac495124d1f9e24e89352b0e2ef2085c775071e1f54ac2810b11e6228491e89590fce21344c989bf0a464d22426c3e70ad6428c42e47e7892e1f52085c7d507ce15ac3ba838f02161f9c42689bb2146225c8e889591a1e2702426c4950fa91f9e3ba810b0faa56143ecc497137d1266097935f2479042e42687e710da0f9c2b595851ab60e3c2db80270a464d24181810b132604bc1a793c707820f140aa833502060dbc115871b064225d40f7895082170f9c2b5838f0faa0cbc687810b11e2480c851849913f1042e91e895902151dd634c832f127628543ec95851416428c450886d0eea343c5094775865e561450587750716266c9a48523095a27223bac32f05c20f141a78353133657cc4ad46998faa0cbc1c6917521e2204444b88f3257a1a643ba89591416428c4ff49598ec21a443cd4775a2ea43c444b92bd0d321dd485189fb10bb343c4fc4775940e280cac389748d330e340d287d5065e0ed4011801d0a3e1a6450a87cb01ba4a1406683b31ec91a6628f857d257a45d440888f3071a06940a487611b361e6c3ba86912bd21a64aba838d025a283c528885d12b11a664fd89f90f921a623ecc3e713fe15ac50a47758e4e1cd45ef899a8d334a144fd432f865e1f542bb83e707d61a643af837112da04b41c6917502ea46ac40491bf10b246141b58775257a27d4259855d10c61de422386511a951dd61b887d507ce008c00e87c10ace22146c180dd0dfe1dd41b880cd05c23d9c7b087d9031e3c6a4b6c32f0d3225b48f4893092db0dc43af83e707d614442ac9493113246148fc87790dfe19444b6925b0f7e24d452c89291a9224724b6c7310fc20f9c2ac8511292622648c291f90dfe353c496889b2456160400a801d1c02148c49394a1123251341a980791dce12fc0a647e1829200540138023003a051c69c87e1123e551c49847e186e20e340ba9253237e0d3c4c94699865e1cc42c08149004e007434c81472bd234e428c87e10716573c49b8a07130227ea3f0d5cf13311a66abe832f0faa008c00e8937025a0e348d290f1112e4af44fd90a3140e1f0406e80cd075a3d92197c7d5129a0cbc684849b140d0d8e1d78ff0865f0dc4197894d06c60dc43ea87e10aba1d7c8518899230a1de4328832f0e621f1442386990a46313c1f383eb0ae211ba423c4b10b151f1639887c486c71cc40a48015003a264c4ba86990702148c04689bf2be601d44a883531dc50cbe3ea87e1069e2534197954702ee0dc428689df10ce21a48c2922b29364f1c25f810306c625d23e2c7bf23c90d8e1f383812872421c4eb87bf1b3e280a197c38b069e04bc4a687d50fc2) (ReplayFast.packedGroup 6 0x12346e984f51bfa12e425d828d0606082c14e8aa915c62bac11e86911b96376c3708ae6853b033499d428d9a7a370a100cd61031e0a346638cef0402001c6cc82af01be347a146c201000e36640ef85490a8e151425b84b5097613d427b853709d20184146823d1b960abca1a8cfd0166371c83c82ad0052370c0df834500860c246a18dd7097e0a743a984710f0d0a766e38cef0a8a12d429b8dcf08ee118c642839b15f50a3610080071b3209441588cef03be151425a85371ac20f3c0c68d43051a372c2fd94352ab60a5c6e384771b9e175c231829d16b90a360038d9904020ac46e98251006e171c96285ed103a224c14685931b9d0a3614682f90dbe376a2c9c6bb0c1108066b0818f04010a7625f8dd6840336d411a80071b3233bc10085930bf633bc0ef81e5097212dc25a8255286a02546e3829d0baa4564317841f08be21e24c2cdb519de164e0758cc68403372c6da8cef0b8e00dc11a81e7103a224c0038d9901c2347c16491371ba5001e00383291b7212e41928984800f164c4099129000e088c1004d4981e2331a100c7fb040217c402c8dd30596347a69fc771089120fe06f80eb1a3e0acc6da45938b26088c25a8d3e800f088c25a80071042205441f8d3f8ba617346e38dcf0812515c677483f800e208440a8593aa9200ec01b8d4319de0bf60c58d60800f370c1958223096a001c41f881305fa4b0c1038dcb0b26552401f80311b8e166ea1a8cc685fb088c25a800100ae55249628cc70ba6372ca1a8dc6800f370c19582230ff6370c19582230b3634fc6dc82fd000e080269fc4f509ee07fc1a494f49a7b0d746dc4d1387a2376a687c041096e12ec05194b689d713a42754d058ae211d267cc5f119e2534c34a428b85161fa2675d0a31619338e2308e5498ab12b42588c548a17142c8e44c4f8ae24cf25efc4a90962314a3d6c4ff0f5a12125e9c251068d2c961e28b250f352b2e2518c1e941f18ec5074a158c76026c507c837223a09b24ffc7d70e8e1e424fdc739229927e6210887893eb1b7492849f3872a4bd2469c03d11a521e601f887893e31f449e149ed8b96558a4f0c7312b490bde3e982f693bb1e4c727499b8046266a4edc27f2271272e31f95cc8f0f0a343c349c98b9e45224ddc1cd248926de1438cea92470a5449140b1816251ba46dd37111b5199e2b78666936756b482a49af8706508a4d5c54327a926862b98db2933f1444726499b804244f24ccc12729f5263e1c3929093173ec47e282291f1926263e991ce92fb0e348d5496d839a0f4a4adc1750ab20dc4a6a4957842e0d224a4c5c70076500203dc14b00f5251e2b8856d10c121e62e9887903a924de026840908d650349b1492da00208cc7f34929a8aa24b44948f74925b08ac11495ea925308d47c248c18b9e2302493c927125242f412182411d8d24a64938ec32026091480e4927924e24a4115822d1dd124a64938ed504664122493c229046208bc76d491f924e247c6c9822904623fea493c9272bca08d411e9018924f3f9c7f282431fd5247e1108227159524667788225200924265418a9909522a0247fcfdb11fe1afc3618fd891ff3eac35d8fa891f30b8c89087fa91eb3f8c35e8fe090bb1ad4ae047a187621ad406d89b72b821e849cd485b848608f475a47e18a4610fa3ecc2f52a351f5603a8eaa8f3f0e7c73647758386403a34cc3772659139e3b0838f092b1a448ef4447a32e54ca085c10b11f10cb60a1953a860f0eb439e82ed1c29064e2b883e707d60314aa140098faa126c004410b80ea01cc4a3402b8a464dda004c10b0e6200240c9802b0faa00542db8027003a269c48787c3060e0ea49f595670a9e4de418184470a460cb49bb808a865b148c4c983e707d216b400e843f0c5a254410e80731d963bf41968ee0888f064c3ec87d4860f1cc42c08447092e26fc9de8306888f57a429187d8831319fc6b1410b83121f540158193134e042c5038d63092612744eb86731405042e0c984e70b6e16cc3b7876d0056269c3ea849506ee042c98781c30ae2275c1d283d70fa6124450143bf9f8e3e5c7da410b8012064c487802b134e1f5400a8023003a037449880cd1a26111c408899311e60efc24e8a03277a023408589be89cf157426ed2bd13e9125624d8a0a890305d493044478e5a04b41cd81750ec215dc9758809102223cc3cf8481257a356c27389f4877f0e6c3e9938712b2280a198c3a71cb50cbe39887c327cd00261978377065e0024198811b039a009c2db8325060651040b28319063a34049e287471a810cc619780270b6e002419283030a4e00542d980230b5a169400e8d3f06621adc1df8503026e1d5406e8e7102360ddca5e83192b52111c10e8e4903f9111e2d9802303de0934aa843bf865e07349e94331839a1f4cad39450865f064c015832f0fa900260c9802b0faa0024197c49b134d00260c983310012064c3ea832f027648e2004c527002a007400487d3077e111c09d8735277a490c1a2808f061e05aa223c1930312264a1dfc19306631f541cf832f8936264a183c49d140500263ea83bf00120cba13ac7c32acd002629380150b6612dc1f480230b5a169400e813b19c6339439a9349068a1adc06e800904ea07f41698331079e0c1c8f643bf8faa0e7c197c49d0b15064e3ea849300561f540c9884d2346)))) (q (q (ReplayFast.packedGroup 6 0x2a262b7847494d3176486e91630a09261628c8504919f176c12c862e8ed70024a0286b683471da43b591fb034521562f7913a90a355847d94367a1020d9c835483f83be0784167436786ce40fa3c3c7871d891feea6186808e3b07742f3911328fe16f22ebc5190bae1c743a747eb82ea52fa2ebc5d90bae482a3f4c3ad21011f8e398851f1b06175c3ab47878f0e408a3c7cbfb0d0d1e1e11f8fe88e13112c97e92b281570eac05546e19a324b6232fc2e1159118363b0838f0782460c9ab886a8b872f0c5db8691178d166e2e690ff0cb5164e2e6944710dd0fde6aa8e69097e3952188c1e1097212dc18843f586e21d7c1c794b286b71dc473043558a8a12d429b85928623191493842fd896a13cc27494df28ea011c220429d88be338a149c5f10ff50a46114952c851713d42748754850b02f46f3407b80f638da0e3c77119a502f61b08dde80f70d84707402f90823892003c4b5000e35fc03d802f017a3404a1a829105260c4c18883051b8e33bc6e78dd71a8636e42e783f6805f00bc6dd410da9d2182a017c02f017b001c6bf807b09d213d41898754805f331c05e8cef005e03ac6da40bd800e35fc663807b09ea13dc27482912a0e0c4412783051a8605ac6cc83471b72052c1948a4080f701ec17e829c80f736fc03d8371021a001c6bf946b00f604340038d7f053a012c6df802f1b6a077425b84bb1246373c3b885871bae0c3414280b9005201846a4407b821a0a746df802f1b6a001c6bf85470a6e071c6dd83bd0b0e07bc14587910f1e0c3414287471b96090c05e807b198e109c5a140bd800e35fc02581dd096e12d425d84f309d20184014808f017a49cc21c428b805e36d40038d7f03ba2d3c120835a838f0a740038d7f124604346df802f1b6a13d427b8dbb077a071c1868db906aa09346cc834706520a2c5f043559a86071c0868dbf005e36d46dd83bd09ee13a4663816b029629bc145c7851bb5071e6df802f1b6a36ec1de829d096a10246e380071afe248c14a810d1a8613dc2748dd707ea12fc2e78a690b3605aa086cd43000e35fc14e84b509ee13a41da8dbb05160c346eb810d07ea0d546e384bf0b9e071c14a89230b3605ac525459b843e0a740038d7f03ba343c680824d1a3e372c6cc8d95119e1c220e3cd43000e35fc145830d1bae0ed46dd810d07ea0d546e384bf053a00bc6da81dd0a8e151425c84b7096a13cc27b853709d21e4454a844902d637cc0e381ef03f6343c5868b6f1a3e033416f8c97195a1a7c2464355800e35fc1868dd7053a00bc6da84b9096a12ec5c9840908ae373c2e486cb0cbe22ec4288303064a0d5412182410b36372a1facdbb005e36d40038d7f03ba0a740a5835b998e343c0748d1e821b375c6dd83b5053a36fc0038d7f096a1dc46e78295021a05242068d60821b0a740038d7f1b7e1dc46e784b50812371c25f803d1246087c08687e310aa0d6a145cdbf1b720d741454327a5ce5174168429d864e001c6bf829d008a33bc0178db5040235840af92e701c2347a193c29d000e35fc2a4853704b606840038d7f09ea13a418b8754853b00bc4c2428b9ac20c9c6e142859b7636e40178db509ea13dc6cc8347040f08a41948b3080f713cc2748440805f001c6bf802f050a36fc1438cef0dc2331c03d830b1b720d7441f8dc280f7001c6bf8aeb005f001c6bf85490a6e0a7418b802f06264b440d0402f8dc2331c0038d7f053a0c5c6a1802f043e092c12c8d991b76372c02b85ef0516371c212807b0fd244a41038329061a36e2145c057000e35fc18b8d43005e12d4889841f061a01ec1458db8853b1b840038d7f096a13cc2748dd7053a0fd410f824b04b236646dd8dcb0b86183422091128c1b372c2f78cc700ae001c6bf8dc7084a18344569129040e0ca41858db887eb001c6bf804f09ea13a40fe85db0ea90a766dd86e1198e350c01780071afe12d427b84e9029605ac14e821f049609646cc8dcb00ae17bc2e183f51b8e444c20f87ea853b1b84663814b000e35fc0ee85470a8a12d427984f52202371c25f8a39045e091c6cc8dcb0bb60abc2fd82b11bfa0a746e9848d152e2a4c3488a888dc3001c6bf84f509d2344c3c380071afe33440ee8d0f0a9214dc3704cd1800e35fc3c3805d04ae33446b04787800e35fc2a385370f0e0c5c6eb8d3d1a660c442f08dbf0f2234fc6e74d3d800e35fc3c383171bae01140ee85490a8e151425b84b5097614dc1438285051202cc6df87911b9e00a43b880610b2636646e78cef1b76001c6bf854509ea13dc29b8dc708ee118c18583471b720ca45fb4787800e35fc2a485370f0e001c6bf84f509d2344e6998d010bcb17943aa4aeb8a9214dc3c3c2870dc30a140d0459388ea2e4a003c0071b750f3e02394de876f171c11385ef0c150be620f8092853b1b7436b8296851b17d41db42018a9214dc0d0400783ca001c6cc8201051a36d411a829d1032214c17c43b7897212dc2ea937c864f0f346ed42f99ac236d40748d1f058a36fc6da83bd03be12e425d8dc305f205241aa8325064e0c0c6dc42f99b7e36d41de84b5081a0a64687818b198e350c0a5835a853b0a346da823503ce07a414e85cd1b9d0a7625a803f006e371c2048cee851b0a346898d60851b08046df80071b320ab46e183b70a92151c27b82af037e347c27985450562) (q (ReplayFast.packedGroup 6 0xd2417f82150cf13ad691e8aba9b5336a45784383870607e41914ccd870633320e5c34f03953aae70a847308ea0fec97d47098ac61c22743d269063139b617293469cc30d4c04a4e5b855240fa727d1271c490f2e1e590a29c9b176431747578ea645043ab4e4984260982017c02f116d385633e94789c0b42041dd90748107047c0414e018ac64aca30fc2f30c3d37e62ef843c99c31cf41d78ce091733dac7e484bf1fa1186e6fc8a5a8c271efc3a886130c3622e490d92f69bfb469ca494df9869a28ea6f9c2b520ad376e35a800923f5375e26c91b083530e4409981a89ba7160490f89ef19ca0eb49ce8bf09b9f1c6ca414dcb841e486a0bfc34f251e4f1a06bc17f01ae00a230fc6710c3e1bb25e2c3931789371e3b091de9b7f2374a9945938c66164a6d3c7390689343679880e91e35321639880fb15a9320e915951e86631f0c1984c7f8a72152c3c643d18bea1d5a1e4c3d120ae0f2484043d1879a0f42628c40d07ad309e1a983c68e0f0e3c1b8870697e31cd47814bad978637244904b5d8a76152c238437f85ce0dfa57dc0eb1f410dfe3e6839f06fe0f5253fc7610ebe32c246cc7350ade34343e492850e261c6c2788de511b10f461e8904c8cdf198c33740c3818645922f2c5db0bc91236246800893a7030ca6649d1a6fe1d4246cc7c911b21d421bac3750fb11f3e3358271053d0de61bc87cd0e36496c3e749cf8e621eda4e6c50309e218a43aa47bd820648fa0e5c3930a220f046df956e8157273c4e981cb18fe2744642876116ba309c4e6838f15f61ef40e08177015629fc1b7837119062eb42b9952916522fc48a38cd0965314448e5834f1b7204bc4778b27a45603c40aa47bd96ba309c4e68afb262a2d7461387bd16ba309c4e68afb039631fc5f8817713a232143b091cb23a20e3c2b98b29164e29fa594c511069e2ca25aecb5d15f6070c62847cf8f9a1cd494287cf0e36358c3a883d50692148ca658b2298a32d7457d8c512ae229fa628c9d1190a2d7457d83a117e20e6439681cb18fe3144acd8c8298a32d7457d817713a6273c9f8837f1b4e354a5aecb5d039a2d7462891dd17e131464e88d9b19092d764e88c85073605d40e58c7f13a6273c53f851125d604b48df880b190648ac3e6837f0ae6371c5f88b5d029e040c38d8d63274e0c8c3c6892327c92d76039807516ba521c6284dc78f9a072c63f89d3139e57549d38b5c9b7f14a4a684c81a31a20224e8cc8115f6274461387c31b7e2eb26e1c1cd1fa532066408c270f86274c4e79592990302ac1b7837119061d8c3dc857324c52ca60978b288397072c6138c810f7b320c1b880aa83971ef40e58afa9b7f0dd417383d506620e7ca568c849903561457d87bd8f7a468c61340ab9b7e31fc0558c85139a2bec3e284b1190136fe4e68afb015632141d881c516422fc41c58fc707022eb263cc1c11fa502ae3b08dc318f236fc5f880ab093631fa6e1c761139a2bec6df953f17e136fe4e68afb2ade2cf453f4dbb827637e24e6c9cd19021ef42588c7e939b274c4e789cd119a320a4e6cdbb17e227444e64dbb8f7a31fc4e88c85072a274c4e78cbf0e5a2cbc53f88650a4e36ec3368c830a0e143c62892c909362d74a0c8c789b771ef463f89d1190a2cbc4328cbf14fe0e541da8c8124ee12ac5ae8c51214e4554ad1871b0fad27466dd8bf113a255f464149d19b7e32043de8c7f13a22fc41c8957e93a31ef463f8dbf19020e340ba895b237e0b744e88a7e9b7f36fc53f89cf13a6232a6dfc7bd18fe14448ba90f1112e524c9438c828f7b1ef45bf8c8093a337245ae47bd9b7e32146dd8bf1071a27443de8c83025a0b848d54dbfa95a02aeabb80ab190536ee6df8a7f1b8632046e38c7f1b76551c6414dc78f7e471a6e1cdbf14fe2f2e1a78bca9b7f0e44abd8c7f1b8632041708cdd1b7d370e1c886a316ba0b6c6dd8dbf92b6320a6ddd221093631e24e8d17114fd273664280ab871e0dc40558c7f0ab233bc9c382db15f657cc5ae40ab939a29fc4e989cf01562bec6df919e939b0dc44e689d10e0e31fc6dd8dbf85c20b6c6408a5116b936ee1c7875d1b722fc48cf837115f633bc5908c7e8e0f1d742ac8511236e524c283889711321ca439591d1230a1e6ca9985c90c661c1a6dcd1cb069e4a6a6dac2db06a601cc1e1918310d2139426b929c9b67480ca8e4d99844e3b0a6cad41521f5364e77c900b047e42326bfc4ed09de180a127c24f0bf653126bdc69f059d35e61f483eb090a00226b0d35915ae0e6458a484589da5272285c55b0a151a7e35580090d3d15de2bb88449abb2e3c2214d5b87362b126aac7350691352e3b0817507364fcc9754d4982ea4ab49944d43a98a0b3a69fc4f709ea0d1269ec169026a3712428c4b1094e2d821dfc3bf2ac221441af8f909a3f04e4a7e4d198cfe11ca689cd13047609047fd4d13a09208dc80048238b92208a38bc71719b1059e09b81c102cd33be1e1886510d62f3e8e89203179d338e35e86c51f55230e0ba838d11860f0266cc5230e621efc92c4cd182860eac5cb49a182ee4b6c99089a09993149c9414cc78d76332264bc5cb00720fca5cec6bb17392fee5fd80e901e23a1a5fdcea101ce3d2a5a1c5e1051234cc1449113220209642204aeb8b8e08fc84e4a958b3e3362385c09b044a283a37ec70b0df9) (ReplayFast.packedGroup 6 0xba417682ef2632161c30d907488b301cc22c4693836a3f4a2ccc04125cd13ee01587c500b11286a7b908c80b300ac02c82e3838a3f4a02cc2e30056016480c84a1188632d41c79081075632d43b08c430b1613ec8dd44a1894254fc2cc44a18942314a2ccd01900b21a4c30790810b324312250c4a117bd1a4e2548c288c1f0e3c1c58c0e89f70d3c59e8a9885c70b8c1e4cc870926326a171c4a9079101660e18fd2805700ac1718058879b0d3c71e4059a38e0162104c30d068d01668d5852709f601641e693e917e2487c4bf90810c4e08248dc905705b62ddc71087352b160bec29042098dfe30a462387191a42311446e855f22e5016630791ab0e621e5435c86a921a2425402c90570d460b6c4a78951119501661c482d905660a9c15683c31ec240fc813886500b218ec2f890f10d26231c3ee93290411183e8d589a5134e232a27dd1ab15fa13ec1e6921f0c4e128c57844fb925e24c446543cda0f234a457242e393fa00ac6cf82ef1fa607349b6905723460ed49ac83cd09f6087c3149365211a1bfc171860f1a42366c3fe888317e62f9c52d850b0a2601d40968c05029e15b428c8d952239183e6458a9d118a32dc818855f19010b8e35c841f0c1e224c41e82e289f713ec8ec86270e4e42341218a3b1c962dda6cfd1a3126224bc57e8b1505de0f740e68a2720ea0f541cf8ad7247a0d444768ab3230a4d9446686ff1626157c8c549fd93fa00aa27dc0931df2090451d845980ea2d52015c02b09f6116495f91aa9a530ecca6e9080990b04b417095188f63038c79c4719983a30a438c88e71fca30ea22cd04908b213ec0158c850f6232d466ecb111b36162a642c39f06f11ec63d89359079a23146cd8ad589522fca462ca0914162a746078351274e2dda403c39f07ad1fde158902689f713ec3fb8dc30056149c56a93e921024a141d947f799ba00aa2ccc2e11be511669d2802b88b2370c0154459805611642cc84fb16264724642459988b200ac72184fb162a2b945898b1115fa39143ae8491071e2374582908123a20ecc3cc813b0e4e149c95884a115e111663fb802b09f61e546948459188632cc249838d0ebe326ca429081212a4cc41d685990a96162c46388c50912201c6a487dd22360b141a68005204d116622c8d9f190b424c2938c849b3f19541708175071a06a491a908088b311646224d299852321c1c682e102ea42040d492328fef00ac27d8fd327d242041d9813b2372415c6948c43196a4004ac582fb0e6a1fda694c0ef05c23ce46148c4523624a92015cfd3005647ec0e88ad596221ec62548afc805747ec694802b1fa511667208458805707440158cb309523222015c02b190e124c398939f193500ae720802b08b3157c32a8d9f212623746e6873115aa177c22c9086805700ac62943c9893a31ea015c9d713aa1cc43d8802b17e62d7c1cb82df0791314e2578c52a46b0eb46065233875a2fca910ca59276645d2905c867230a29628fdd1c7235534a68e38d28a3cb157ca9951e3871e2c0a8e7d1cf07360e3462551cf95ce0e3c58c51b987660a9c15a82b3055a0c9481f90951ec2409c957882ea09307447e94dbfa0920fbc5cf4d29a35634a434386511fa60b9c82b8dbf01de3ce48d8ce431c8e06440c191250baa1b348464dbf996a321c5888cb30abe34846df4e459626367c57e4d29a35639047229093234e4af47e982e720ae46c48dc818b23923dcc6948b93210e1b2c54c8cb5190e1d7c975855f08b636160ba943c9a53415c849900b0536173401d8d2926b242041e682bf05720b0411a8f61204e361484a51cb856256aa8e4cb110caa2bf28dcc6cb196546c679c829f20ae038498d8f60a34f469c22451ab83a63f4a3f6c7ed0991469e5e48655175d465e91e8adaa0df01048a9495784563fba39fc73f12ad0f367dd9075079a41ba8c6c39d2a494596af980949aaf0bd46ab514d82220bfc0be514b80e201cc8748b7a92b70e344ad469b873a1a6a89bc7bf226d45262f88694918300f4460473b9af21cea8a0c71f286d36ee39a8dbaa27b0e04a944cc78b82331a65ec6c119793e5e11993aa992f0fa47cb4aeb80622baa4f8c463192d1bf639786fc8fc71f043f149ed909a27c2019c03313d927863e189e09337005c4cd40a5817202922fbc59f0bed383620f8e0ca273107c9d751379af256024d5c4fd246505860b089aaa2670e6ca4b50bb871a42ea5cec5ed173939d689995b301ca39d2897d14b0881449e23f8cf89d2f038474b51218e7a21725c4cb8906d1447608192129f2f16942db8f96a1ff22fc32d50fb85c23f6a246c3e907d612320d1c1a3237143761c5906ea17b10b404750a78256053a090c72102413fae6cd8c0c8c373fac30d507dabe21a7c1639382a0f30ecc6d29080a0ab0eb4a2995cb1bb5048692d8120a093567c224501da3ee4d926dcc3931b714066398885c892b0b8424a50138f9256fa807c07306a60552800c2e128f9048639081211a16212c5ca94330ea133163538cc49ff712d4a6191249fe3121c0044feb869e0d4c59d4fe7871605fa7f2c3ef210d3a1e743831a9fc70afc83f4fdb872a4a5a7e8c11f03f20c627dad22928d13ece399872f22b13e5e34f83eb249a00227b5c4a709362fba7b3c7352b3136a68aa8da89d8f57ccada467990ae48d21a2c3ab068a))) (q (ReplayFast.packedGroup 6 0x12840544689a0ae423411c86cb0b9a003c22b90952a9a17b445d88b10c11000e82b8df92126415c365800f2016173422b8689204e0884388909501d23d84161903f0c6e196c45b88bb108243f4712800329b11c4611085cd2a9a22dc45d912921fa364400094d88d13424c82b86cb201617344bf800f08ae095434486e385920af47b0903f0c6e43dc04f468992fe415c00792ff2002028c6ea82c5217e552a27dd0c9058e1daa250c2cb1ec102a682b8e0507aa161a052c0c5001d00ce3b78259119e07f4880841f0e36013c843909711a63dca015d2dd0b15003e01584a1006613ec344800f2016095c491400f9c8e390c344828f09f6010406380a5211a02a4051817b255240fc00786d324a22e4454a857312ce4362007c5c71ec24254360847f0c7642c446388b11fca17b467c860b204e107c128800e814b1b742ea80a48d1313ec344829520ae0104371468989f6415c02086890dc7031c05190008d1313ec805905700820a0c05c903f0d1242343668239102e18fc41e841f0dc6421c1f384090bbe251c4e4902703be01842fe8855299216f43888680939308e443a48559c86391c0308855200121d62e385ef076e22b44579129102a0814000909c90ab077c2fe90d322b2532437a8d7c907b08e4a5c908708421b8a40bd08d0b8e415c11c90950dd62e4420f883b115a22bc42088150992000c84e4689850640fca1990870d1242543678dc31722107ca1986e3210d1a26344841f1b861b8e25388788d130104342821f0442023c03090268d0b205c40991291082001441790271ec209546ea44fb92fe0a3c27d8923136e178410f824b211a1a1484a86c1212a409c025947b018e40fc051863b224e3d8227dd00b09f642342e38d931df225fc1478e431c8e4f3c8b586e3087a01342ef8937128e4b8c2098641252a1a22371c4270b0a2e444628bdf0da6421c84a85ed0c1622bc43884a7187d13ee4bf828f1c86391c4fa912b0ae6448c0c18fd2806712840158033008220f427d8257050e4f140639101212e003caa99087083e052408d8f73097e272401e887489f7424c80584fb0dc63f9484646e3a016087c2e69433210e00fc22e86e3083e4d9a371d433210e117402092a9207e18dc5c88dd50d721b5c7b0865b1c16425227dd09313fa1b8c27d809505d2214227dc5cd09f622bc40a81e88dc742348498041255240fc31b93a117220bcc3718dd5056221547b0483d894200cc849802b20ae315441e821f209242341219074a0931b2c02094331a02421c13e85cb08ba40fc31b865b116e22ec4209105013e3d846ea92e7083e046c1f9803d1ee520f684990570d960104a3d903f0c6e20f420f9049211a1bb42e089f110a209348135049a12650cc12d908710a21174374849b0d562d6a41ecb910dda20f412d84ad16a5315682b900b18aa370e11a907498ab424c82b900b006600ac62a841f0d96391484394330dda370c2538bb09b87424c805905718aa107c14d8dc3200303a47b04dc39c8a421ca19908d094e2e746e14e4588ba21e262ad093201627f43768b91894e31524fed433210e117425688788067128477c803312fe26dc84689fd048e41d24fed093136e4234143804b2552031c81f80a30c6e3d8404a824b10ab215481349f18bde182c449882892ff415c0788ef88eeb451c01440339df200ac250803301e2415a019d09320163be401990870eea08ec83a4775809a173477c94db103a1f9425384b1255227f432d4033a016173477c842308ba00cc43c8877044a22fc813954d05624252250cf390942421c3ba85df12fe39144f88b909c8b402c250908712fe50cc8468f3900562e442e38f39006e183c72287ef21fa42747f2c23d20e9391625380b68eeb12848438775083e3ce4849897f2866118484686c70b8239145c98b910bce4c4481f8127013618dc7b9865b006a4432722d08d21261b1c79c900b1c8a409c73382a30dda2ec2733c0e31b29391611383b727fa5682250c4a11c89396e26488311162181a722d0571bf303bc79c44a19bf225fc25090931c8317844f8c2891a6512863ba841f1e7211844f88877117e172c63c954d0136026484a84a1207d37e679c8b911e721dd4307900b0ba6107c22f8c789be7399c7b04dcdab92204c0ea4c79807231e26e1c2c32129367e06f8d95855e3d82694c30d20d5320621083f28eeb3ce43ba8b9181de415a4fec637207d1dd64bf8b912972421c4bf8f3913fa2e443ba86dd211a183c01c84210b8a31e688383f2972327f44bf8f3917221b8c0718c53856e3d825c8c02b04ba1dd407184ad1ec22d4c02e82af011e0114ad549fd92fe3ce4015877518a9183e04d80990c1d25fe77c88f981da3ce241ed0930dda117441e48c58bbe2e4241ed59d210d1dd6230845f212652e484347198d02570c6fc460f9cb63d8227dc41f04ba094484690270d8e0eda250c2c31ec10b8e12b8259094101668008c4305be2d2a015c02b05c600ac02c84fb0c1e0eac84087752a7e1a4c38c8e0520ad1c66174838f17991a4e61484931865186e2f788f88c1f13ec01580590e3220f430790810d263d8430d80e920ad20f67e981c3188e30a44d289a717ba29ac91e88ed11de461491592bd187614342ad951f16964e9c9b2952f18891c6663c802a8c370bbc174861b0566420430785868c37) (q (ReplayFast.packedGroup 6 0x3be400780a911f100ce2fa80328153390477c845708d626dc4919087211a092c17185c5187e409c43b85ef1165015e00180012396402c01680030002003c22b80571df2076481f80a91e7200dc1db87ef21fa42740ea85c7210e423412e8435227d02a615890272016119c14782b71ec202a484685ef08fe4d0487940a98c7e1b4c2ea85f504ba20944e595c7274a121c35b4057800600040738c52805b000c000802d211a02a40008003212600b402b908c81530ac4250902680af0ac481385ef055640fc31b913b18a500b684980030002003c36b85f500ae409c0548f39040a233c086800100060aac81f809b001e115c01683de840b003c000800300ae409c0548f392126115c80581d92b7a40fa0ecc0010556000a086cef9086a11ca054c5f50dae424c4db900b055640fc31b810d043e089477c82b71ec222a441881d90152421a0ecc03f04ad04364db900b055640fc2fa86d7056e3d84ae4881329b6075477c908704ba02a621a8e4c80af000c1588000800700040079095000602a47208ef900ae42340ec9027046623e42f68ef908ae11ac84394f70d8217140868c3e83b3000400180a91c823be412589231b3e3ce202bc001000602a47208ef90bc20a2484a800f08ae26dc12c8f3903fa4404307802d009e421c7b98255207e13ec813805703b22084102883683b307641f088710fb6438407b8d29212d13ee0548001136e399c79c4255815200044db825488ff171c22b846b210e00fc640425396ce06562588b648153402c001800f08ae094c84685c708fe40fc0ca9027044e02a479c83b727c25112054c4570151065600184fb1df2065400082511fca025227dc00f08ae2bac40d87f110ee0edc61f908708d63ce2129d00b032a000c000800f08fe40fc12995ab0006175400086dd212a003c22b82af16463d8420f882f106220cc88287f1076e3ce42359087007e174c1f94253a07e425404a825d04a63be4813870b106e3ce4410846b102a0754843447f8002000c1548f6110be1ec212bd0fd294d065600190950002003c22b828f04f63ce481f860f014b18ecadc83b68007425484986330002003c22b80a5211a17b435d8cc7116e21044488003032a3be412b804508fe409c27d903f105e132434a8f61012e11eca9144fb84ae09dc04a84a1846241d223fc2a5207e20bc6ca4195800642540078457198e22fc3f888bb220a22dc8948c3f210e11fc0ca902688ff0004007845704960a94880903f050e3ce404d802d016d000e84a800f08ae331c45b8841225200048058003207e20bc7b082af204e089c00243b7806e440a001c00f08ae331c45d90fd20162bac77c88b1116e44a435d81e10006409c11383b72b42536467881d5083e3ce401d8f61210e029c7b9805d07ce46d498640a5a1264254000800f08ae02944db85db04b23ce423f8ef9262240fc04d84c910661fc405b803500723dcc8438317286a10d42b48b2d012511fe00089b71e72003c22b802d094209641528277204e0254102c22f20e9029684990950002003c22b900b014a3be41028f39006e11fc250d5bb207d0f7e1ef80b688ff003c00090952126029477c820504ab3ce415480e31ec1081612e900b0b9a115c102903f04aa17346ea841f086a421caa6803f10e60fca12acf61105e43d4aa64205a0161734319845705520a947b090270be21af4aa6847f2a7222da052d00b0b9a42540008205207e029401885cd055e37ca102c5cd00060296813822522a1000e1528001a0ae095484680a5000625fc0078df920ae1b3422b846b1246421c10f824d0b8a108481385ef0c1622b4457912910e2081400083f284ab198c052d00b20ae029484682390006003c22b84a0814b402c82b800f12fe000c0528685207e37e482b8255204e0884367845708d6010484381d510f2204c20f95c91ec24c2429390c105960f547028c0084ab1b3c2fa85d50c7e077c12a913f059213ea342c00320ae217c6fc40a5a0ae4254362800312fe003c0528663211a1a1481f863b1bf211ac4919087043e093421085c513e2409a342c0a50cc61bac00185e112fe01140ee8d7904fe276c9d381fc8cc7000c4bf90571a020a546fc40a58006415c0078457201602948468239094303bc79c80a988d627e484340a5a016415c8009057212a000c4bf800f08ae0294813822101de3ce423580a9210e40fc43c841f0d0902a614182bf015102966bc9095000625fc00784571c86391c15d903f09423ce401b80a48943095467e85fb03be175402080a31baa238421784372152141433187390c29029604d87ed016d000e82b8df92126029484685c120ae1b24007845700061284813822d0bde03a440b44a18dc6424a001d093212a18cc6bc80a520ae4234364897f000601140ee800f08ae400466380a300ba22dc01488910942409c1169149092e2e72250c05d008a390c723824d011e4b9c85f8525026a03748a693da814b000c0ee897f001e176c68080a5053e12842fa864b08e60f9ca1a85bd0e1a1464914875289430294001897f04b6176c022800f1c86391c3748473286a10d431785f7285a301a052c97f000602946804003a016415c001908d0472424c36585cd001e115c25090270bde1c440749095102f3d84161903f0d1318dc9df88288943402c82b800321261a2415e829b01d2) (ReplayFast.packedGroup 6 0x2f8c3af8559257a1cc41b78a1915922b14293811b094a14248518ac11a9252d444c838b230a2aec3bc921928e619440c7943508e500ae1c08be3257a0dbc603950b190a197c16e802a990b0b845e14c0794320b745274be38ab20dbc28895472542225c45090f110da45d45f183c706a6246c48e8abb012a188e64786190c46486c6424be38ab21444950889721e245d4aa382d912362b2455d83ad1242323c9028be30c46301a6c9c7c5070211245678b3d0702364c2589569167a4af41c08acf06de293c5e191e11739364e258858b2a8e293a6c8d1551abb12b45c042dd8ab2230c4ad8175071a1d7c90782dd21e2215c8d2921106d21364098911918a92e2616d8b889aa3004c00a88ca9a9714246a84d498a4e1d5437f8c549a530e5c6a44cf98ab237f262ac55918a9335e3df873d0c26496c6f24cc78a4646241d695cb0c425304642419b8182066a647c73d29420eb490284f106121d525b5cb6b17c20022642d05519031c3c97b4c55ab2e462a629c7bf26c931361d79278987f03dc1c08ac690c712cc2ae8862984f12b42538c16865b0ebc1964be3875a2f8a609c24304523e22603c3011bb52f8e39e820b1b3a4a9a5f0c6b5286126561c68994823f04ec08f808502d52efe994858a91cf239c8ce8750974f3a5c7424b9d9c42309c04a4b9b844e3b2a2c7c58f038a05dc278927a84ab372c12a4b6b875a068a5b3c77d157503de07b91c6892b369424a4b2d871e371a591c14325f1233e98692f2917b018c86348a9a47a162a3c7c55d117903de07b8ace8de337945b583de8d0f0e045e840f78f8203da0c2cdd711b903de26f91b311521f4495e80f706de07140c2855d195e2a5c6428b0e830b06140e2818f11521f441c2838101ee159c1b786f10f1e1a1c56694af0ebe1de446e90f122ea294a343ca870d0e323a378c36f159a05d41c68bbf29322f4207bc38501ed16763b0836a81ef137c07b431384de37b2133c3131a021d5207bc0f70fa22c8c1b78381143243ec52740f78a3e159c8ed836f04ce01c43e888a907024af407b8b230ace063c0c288ce81ef0e3c3ae956f025a05d47258d4b1a4244cc87d816f09ae1ca439581db0ffa237442c897b1786053ca4d836b01ee1c0c378863b0b39233e1c78795119e1e3c56494a924161a1a467c8cf15912c8e1338567038a2af420f8381173d2bee02f806321cd2af60bb8afb003a2af257dc177157a1eb4006801b00ba13ea223c4471b15107620e860a95d331345748d9b17c12bae2168d80893315e424c4acf86ee3b024facfa51e4a03ac75449cb9d4a2bec7904495892a4ffc5f1449587361252133c37704ce3b023eac13d1ab912561cc8ace84cf0e042b388a90ede1f441b787c104ce1f548d981cf031e07140c284950f1f15f422592b30f1e18fc4e59122892b27d452982e1071e1d748cf849493eb0e041b782e1119e23e456648cf85c21d741c7919f23be1a4456147d584ce1f041c088a90fa247c40e78a4f23e20e045e881c5257a0e042b38ac9178612cc2ae88ce84cf1f041c088a906de099c8d981cf038a1f541708a53233e28623eac4a90d0f0b8434388f916051a1e34394a910ca43c49dc4687872a478a133c7c1070222a41da87d106de1a1c0e781c515d6473c1e183c12b6a2ec452782d9069e162c2518267174d1a1e1c0932b149e0e0495e89f502ee1a1c20f8b9e8d0f1dbc1c086870ace304c3ea49f5876a0dbc8e78aeb07860f0416c95b5069e162c4fa862d22ae0c4ca3849f58ede1a1c9da87d597622e7c4fa876f1b7e1f52575c86517a234845644a958286379406b81b6892b125451149fd85c2467a4fccb592be62faa4fac0751d5d272e27992ca930b0e04224497fa62a162a47cc12d2a31233e0ba839b0af21d741b7818f253e348440488dd10c64874a9948c78af21cb49828d8a917b157c05548b381d203bc73948a987022ef2448c0ed1e2521ce2b381c5188213c48ed48718ace071496a91da90ab03b40738f10907b02e4869818b281520de83d8c4e81f713b427f80fa85070a0c8ea48279ca647da412c49718d9205e04992270a46018c21c47f78ae2209a3f7c17707651fb61f483eb1fe11eb600b93ac8eeb15cc3ba81988497092c6f34417890a1eb420b938e8fb7070c0cc47c7817646d499c47b1894e2d123c3c4a919151dd60d0817703a5183e23f860f1dad1d2e99f8cbc8e8717047cb863717351c46a6d93fd1f2d1c2e02f90e4840b1d0c3a592ab04091b8e29e87c68daf14ec89846d38a7a4d121ebc3a307ad1a162578bde884f1a1484184271de51ade04d8c788d0b10842118ef48d071e1c341822704663ae2341d0071dea08948114663896a2612323c76526d6191a307c0e71eb1182e0b1815d0a09095e2f382568b8b4af45c945698b064dd227dd2db216d06fe96d81be8943064490b800e88ff03c40748e9288cf1bec1814405a0de09a21f0c04528b90f7e470834685c7031466b4259827256c45ca41d981ba076445e425780a64af4203425589da13bc301938e849703bc67f4205811e024c29395b083b3019406e410d836a074a054ce3f1c5e12fc6a6405790820012019c2150ee900b620f8404801f06440c185508007075484240018002000c01686d30c7e015c72082890bc23be43418033211a003c11987f6801f000401680571c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35061bd81cd0a4e52f408d8d41050e14825d3d481174e03940758f1a9c4b4084765823b1fdd382e1bd82e72b1937ce6f98a5e9b0b15ec6c290309c0b03e42824dfd962a4ca46074df9864603f418d4df39546366c5154bcf8a462f3a6f6ccb71fd62c4a5f1c2231d7d29765f18a5c9baf08c47c14dcba0860d8481a4dc78aae15540554da786f602fc08c9440824b04740928da69b8b427ca8f4dc38f864c726dfc4b1153536f609381989b4f36f48694cf5894e33d26cfc6cd1f953676820906c990748f464188ee8a7b153429e8471052a11ba4abcd9f1b3a54044ab4da5a0b63bf40758f409b3f367475f82211d95367676e95011ff90e76099839d245e49026cac4b11631364e1c491be9af7144409695372805357637f8cea87af00ac1eb4d498e7e528a69ec2a3053e07ec8b44cf589622bfa26dccf50e36332439789ed0e66496c603831d172a0c0c680802709b5346e0f788ea99f3456401581fb03f21a7c2de852b04e235ec14f8215232923ae015832311d60a6a675c04500860c8a4e8c7d326e2189c4e84c9783c607741c24c8f83fa1482642d1990a55194e381865298a71c7c19140c38056030a61fc49b1869301e0f181dd06352f8e3a292aa8fab0e943ea4bcf8e664ada5cec1ef0e3633344f686f922a92e3e29e923096530c046d34acf89362da243ac6ff05f60c72113c22710e927ce1c98b2893db00ac90649d3805637124d9c02b1fa126160159354925700ac73648e58056274a46dc02b2a352316015944a90bb1f3493f43e1849a0f82421c02b249d1eae07b91e6864300ac190431d80560c72191c02b06450c6e015831a863300ac18c476588d623123a9c5bb192d1bf63b286fc8e3b00ac729466787ce1c72311c9ed11b51876176907c868b37941a24521a30e34f21c0c3810a41184e01586668a5712344d944d1805645821c2c02b1d0d0dde3999274863f052489c430981b600245c7402b870a00aa08fc525023d0c161ca830885bb04ac2c54267872a0b72095d2e1247900ae4c28267005603dc095862284cf1344133812b070203dc61f8175145e2e1a133c73507020c14293811b28e6099c95e812b06ee134418f8c3f06de467cac582fb29fe388218fc0f706de2b9461d958b1a42157417d88dd063e45ca268cb3d060b0c143ae812b01ee0dbc56783810a561342182cacf02561d7495e838101ee134430e8ac71782184c6908e2111ba252c182461d89a20e3c1c0836f2be636d404a44d1870203dc52643cd8dfe19e2095c12b00561d4c567836f07024af45668bc702630e340ba875f0ab21424851893f18aa225c44c870121e2215c8c291a50c3a0dac1b487790262210c04f412b8ea615645679387071e04ac1c092bd158a518c55d412b879a1d4c2ac8acf270e0e3c095836f0e6a13441c08ac50a1233bc6a486291c41075e0eb88288ea72cf41e6c38106ee04ac015836f0b0e1d4c1e68a53248e2b321e6c75f0ab20e3c9c38a190a22524ca5a860d079a225c16c83532a66474404a86510f3618a434686e68ea70ddc2c3802b0ea6294c288954729262e34450886d06de57cc5ce475386ee161c1c7875f02560dbc95e91b719de1bfc3a987ab2ade566c39387591ab91eae525946314811d4eaf98e208d0f126c612430582560bb439a83048cf31f4c9b243cd91ba2f3c4724305841618a49c289cd060a0d1a0cdc1230ae2066a095c985005603dc09583cd0c470e045e643cd825603dc311812b079a0ddc61f836f21f63b021e6cb3d02560f3407b862387022f221e6c0f707021d74095836f159e0f34526852baade2e1a1e6c38101ee0dbca9f82e109ce2ee2184c3c305bb21944f990f123a214ac2948d1a830b4af49018cea8257261401580f7025606141bb87d705ba03dc01583770fae04ac258818507021564184938715910c261bb838106de0c241c78ec719dd0c2639a875d14da144467c86ff0ea6148ca8142dd86de2fc437f8309236e0e247b3418580561a1c095802b06de0e041bb8587257a0b740a48b3d03090b765298bc72146225c45090f110da45d44959165159904ae0158acf0ab204ac9c384b10b16551c91e88f124064af416e90a316150b7695e8b3d21462a4a095c12b0b16551c95e8aa1195e2cf496e8b1882570dbc0958381030a551c5c6418585ba2b32095c381167a2e34aa38a52805726140158acf0256061407b8381079a29344b9897511950f361c083cc8c2703dc1b788f9158d0f3607b928d079906163e2812b80562b3c0c2861301ee0e045e483810ebe188c49087ab0e620dbc1d68c3f071a05d4a8c83c3025619e4432462387020b843d580f71b92243c48686228f5703dc5c3836f07160f0c43290f1265230fa309c18500562b3c07b83810c262f24490836f11f230fa309c7ab0c2603dc4b986228f5703dc4ba461381ee0f3656383cd170d095659e8a4c830b0e0401580f717920e04398802b01ee217424e8bb880572b3c1c08d9300560614224418f8f7e1cc4629862904a906162ac87bf257a0e04398836f031e184c3d58f030dfe47e40c28c548f57292c96e928d1481184e1c0836f031e184a12ad1f50e3e4cdc39b87ab04a9184e48d8a19123a232a0c7c5590a22551c9508c55112e1bfc8789175123624743098aba80570e042248acf1b2600ac0c7465f8a122c2a0c7c95b0702) (ReplayFast.packedGroup 6 0x12345948103214d064e04e80c307420dec1988193144d0cc6061809d074233d406183a10c3a24e204ec0c306f60dd404e839f0fb232cc19884af18dd0cc604e837506f6030c1cf87d919660b9c4b68a9b066232dc39a8a05140e148c35986e516ea1d841cd92eb00e60b7c24e88111db237ac64e88f32aa64ac43cd88e10d1a42fc1e4409d86ea030c1bd839f0fb215ec04e86798d0a31b42518c86879b447c874409d818615ec1bd839f0fb20cc41e6814906ea1b9404e8951003a16942d980151406282c4eb807301161a0432a839b1df5027606186e5228e15ec1bd839f0fb2572c19882e70e6a0f341ba86b3079202748cc83130a0d027604e86788dcb18b481643c983f243ac14c82a30e3e09c4340409da57a0f241cf84a901391aceae580bf0172194c01983488cf3322c2498c9e8ca702fca21431381720c4a2bdc37b01860e7c3ec833105ce0f340a4837508ae03143e792bd0dca15ec329844b239a19e400e8015137e02341cd807521d23b644a882df140519e6ae5873511ce1c1489686b323ee16f433c87548e0b451cae58c8521d654c48fb46538012239c04e8825193515ee8a380c50ae2572c2bd844b217e4324161847111ca0f9c8cc457b8eba4af406287cf08ae0024473809d194e326c259855d25d60e6c6c2881111e611f43cd409d8eba04b42bd817525d60e6c69091bd093a202440888dd0e56324c4f189e716ca218c47987290aba0b7c3cd86531e5e1a3c453809d10f517a638f81fb07f619f431085e88dcb451c372870491cf572c105920506020722382ccb5095e31c2372ca0b196a572c24e8c9f217e432416188e523310f361ba80c306f60f34173839f12da1f6454c839b093a2a2c484914702ea243cae586e5019246640d5812303f22394404831904d621644dd46e5a19212bc53b467989e22ca230ec73506f607348f690a102c252521e6c37501860dec173839f066225b454e437581860dec1e683750c3a19e41cf87d90e0a12c4646467981860dec99190da8c3b0f34061837b1c8e0e7c3ec84b119710dd61e680c30c3a1e541ba93870aae371c91d8a8486eb030c1bd83b509aa0dd46ab8dbf153d18761e680c306f60cc41bd819315450f362ac93870799141e019941c879b030c1cf95cb05ce236c2ac83cd2806225c87888991c8e04b495e857b0ebe05d424081a7019212c45098caf1946218c22284890d5e1acc8fb848d0206452c6bd448d86460c740fd92b8879b391c061837b076a0b9c1cf90db11b625b426a8a8286eb1cd406284d5292a06640b090a08327073486d4153a17248fa061d1a31c16054c72380c3181a2b6c0c98315894e2fda0c9c37b076a13546ab88468187054c1bd83151322264c173837514b60f343e987d901862fcc4e88be700ea4af40c98c0511ce024c6bb43cd82a60c541ba8a5b1c8e162c56a8ad7181e358424e903117fa204447992490d1a42fc2578be686eb054c18a89931322475a18ac15306f6156418a83750a22211c3e987d90712141c39391d9270e12b456843758ab20dec258858b1aae07349c38a1a862b054c723837b076a2b744238d5709aa129c5fc41539c160dd47238153196e1cb45038a051626475c7258a9a85eb18b413041539c1624ec1ba8e4706f64af40a987d9079a064c9638b0915660bc62868c8283271f4c17a86790c5207bc387861d2be2098437282c5041e1994246901c81870dec6ab87d90fa60bd4062867703261f3c9ae898905e2030c151829f057e024c0fd825704de0ae47da94eb09da13c4a1c806f06290f361bd87d907124af458a8cab265212cc2ae850d14121d7c6c288091016322c24984450c2248ac64f8dd12a3e31c45bb83cd0a15054e95e893b06ea391c17388eb0eba28943c792c716222c2457e86551ac24cbc47688ef0c22461491587730dfe43ac0a98ab303de0c8c4f681030e5e36a20a9c50d06a2412c16f815329be411a512c8eb0eba0b9c95e893b025e0dd41bd80c50f9e4d74963893116121574286923d11da23bc8c2922b19062acc0f782f10ca219f43b992290dfe0c8c8aa8103247e2bc20a9c12f02a523ae17392bd12760dd4723837b162a32ac2ae850d141235843af8dfd1012202c42c8611230a48aca8f8b7703de0e1417d934304d60a6c8f9942911d52826286855d162a03146b08dfd1012202c42c86112456547c5bb81ef12560e1413589bb85f64d0a49dce0b06ea24ec497893123ae289a49dce4706ea366c54e8a0b1412475a1bace0b127614441ba89bb1c8e2c6c95e8b0d0aaa04aa49dce0b06ea26ec1bd8a2b039a355c455c4b1162d0dd64dd83751c161cb445583992b3522ae95e837b1276355c45581cd0a12289249dc939297a031467a4939896228a21bace0b257a26ec723893912762c3c8eb8a2d0ebe35041ba82f50a121564a498899113618448c2922b2baa2ae40f786790c522ffc1c24d419c8e3652092c125238922ae45587d89377391c4dd8d41257a32fc9698cb09a831fac4dd4bff861e098415c88ea9377391c5ff81a5137637ca5ffce4706f60ed45ff87d31aae35040ba8a2f09aa129c5434bff85ce391c7268909137707346d389bb297a4f4caf091ef17fe02e409c802907d64f2c0044e4d86f60ed42b880c509aa52541e981710a9a0e24517893f095a12c42388caf07f231d2723c37b0661)) (q (ReplayFast.packedGroup 6 0x189c17b9227087d0e460e1802b0fb625cc4ba832300961f5202dd51f00b617cc2074173874229342c395f31cc21cd40b9844906e20ed401592bd167a066c83a8a4d0aba0e445e68ce10f7e1a5ca12904487230ed4015844906e241d43af8795071e460c3eb83c109ca219c43491852456188caf6417392e625d41b18bcd0ec20e3c4668bc9284a2c94348953f1771041608281730523573c2244173949a05cc8ba880910b200ac1c68175020a06941da875f06e20da41b5826b03a60eb4ab04173949a2e1c1a781731c7a11220b9c105170e0e44526834f12e625d43308bc90f5e219487895de820b06941da8bcd020a11241ca8a4d076a25cc4ba8d2110ca23345e48541034a074c2d64105958e04146cd8b86820f4af40cd4105958e074c148400b8eba1434259834f0d36231c70e8a2f1b2e016c2f98105020e05cc005882c8cf30dc447c43a78c3a0e9c526461d8f8600ac08d81cd1ce2149c4f083dd1a6614821d3c3b502920e9c24645e992e625d446585870f7e0694ae784490056074ca5845c3967a2934015956907622e1c1a7837121b916b60ba8761231a2e1c4b989750522112438d88cd22ae4e8c5e4448d8b0e00ac95e87c318a10046008804b0082046c4e9839f82762e52176c6ff12e625d495e871b269a066c22480290eba157405d8773175e21848d3850b27ed0a4652692bd03360bac2c3855d09660dc4015876f0b0e1e547e98fbb0fae0d4c04a86291f960d4c04a83950eba0bb41058fa31f0e05d4899958b1b0a17bc148816f10b220842ce911b01421322175d2bd0e6a0ed4206802b073616b45268975073e0f4c175809500e63aa46759553091916b652692bd076a10341cd819b0e6a04b437f839f2286201c04a87cd0e9201cc2248d751ae63aa42ae90ed244e57ec6b8457b90ea462a2a0c095124214a61a983c48a0f15641b888c289833d840da908089570714566419b83362f042b384ab25ca2f0a255c19b1782141c56284c1177a12ac4fe8bc68a2734843fe450783362f0426f819b178213040e2856721c62f0c25582e1173e2f1c5258bc5262a2e12260c19b17162f02255c19b17822e2c0cd8bc1177a03dc2b3957b14960dc42558ac5038a05dc5cf819d1732144c0818fe7170912ae0cd8bc1177a55ec525896f1c7a0d3c3f187c116d62e120cdc4c1149614442558ac502ee25c44b785070b0e10341d08b850a522f1c39683990256566c6e3802b08924c0c0cd80bb13424972294c4ab158a141c2c383a1170a13042068a4b0a224a642249493113648aca8f809509562b141d486988a0f12ac562850707162e14a9f925c8a0f130452585110a0e219443591d12406129c25884ad254202ac5e18ba3093614a45db81eb217e2b645e345078982292c2558ac50a0e0dbc1b884490a824b5c5e34541876a130452584ab158a05dc2c2897112de1d844f98b85228e3344a9f8123176e1dd4060848f0155141e2558ac507820f0c1a78e212be62e12260d25d095645e456244ab89822f1c2558d9b170912ae39a84ab0a0e3c0c2a0871b0891150626093948a0f13045e3850726e61122283c7c909622f0a255c4c1178e1d840d28d5b14964e1c3da95271b8e1124478879b0d1a141c3e48bc30b8612ac85f8ba28a0f13045e3868d270e371c2a9897112de1c6c01588d9250a4aec5c78c7f0f16170c27694ed106d13062608587093618f45db44c192e225bc2608b850722573c22493290fd60dc43af90f11496483c4658bc289830e34abe844912b61ed4525928d17590dd6366837487bf10b4219850487ab0314a8643d1893a125c60f43c99e0a0894817437f8d821af4806902b044a3c021bed06320ce1b3484d437b86f6417c35e906086f71b1c360906486eb1b143659098866303a40778f1485cf113423a42499f42091475241ff8a7252ea0e8c011004e03f41ef41938e660f420c4c78b171e0a3c6a9409d813a0df40c987cd274a0b9c1bf83d507120e9438d95871ac6217492d867b066215cc0e692bd21d648240e885470eb607bc14a8189003a16b4004808b0c5e148c9588727174e03240ff8799049223c48be942083ff282c2588a128313027438d87cd06fe0cc41be8d630ae619ec6039587031207fcab943319ac619ec38d8c0710ba561c3e6837d0aca56540e885ad03de2cac31742498f3223c490190a31262365c4c941ff8a46030a0f2c5470a824f4494a41d1a32227b20c9c09d06fa5622061cb910cf1027604e80c306f6074486d409d81860dec0f280c3074202740c988ab1625064e0c980c306f607961cf87d88327027406183a106f61cd40c9814906ea24c458881e505ce0e7c35983c9091a09bc4958ab32aa601cc16f8ed71db20d7c76641e581860e8404e8375162224c4497819306f6031495e8b090a1a0b9c1cf87cf11ce2acc03982df03ca12bc57841e585ce0e7c47381490e6a148c2f484c10b7a47dc18083310eaa0c6c1a088030c0a07940ff882b0491130639f82170c2e0514493891f03f2022a1bac0c3013a0e841ba8cf4891b572c2834375832614442ac80c306f6436c950889b24560e7c1738e47013a0e8406287cf09622c6449a875d257a239c5858ab500e60dd437f848d095a2bca246c5e906610dd62ac92a11132461430884c125d21dcc1f681030ca253e2198c5232b961cd43aa86170b7a) (q (ReplayFast.packedGroup 6 0x1bfc03881e8865f0284081832e86d70044851889b2456144405081511f8a040c3e9832fa7f60dac5da4107865e041c9698010865f070c0508011171a1f0c7e983a70336428c44b90f120620e241af832f07b20aac7ce43a7814230445c641c3802202840e183a7171a126c31e8b82874f004499193a10022129c00880a112d62ed44b487eb0962112438b8bb08387070c0a483b5081a02846088acc86d7004405084a517a107a69118075175505862b6802b1b610286050810681af00ac6de40a1814205842c380110a1215549508897113247448c2923d01ae2cf41758aba81af004428485552542225c8e8923d06d60f5c06b83c103d1035e05083a701ad0f061eb81770056004428485552542225c8e881610b0e0e3c3b084e1113648ac1b587950b0a0f6c2248b1f020605441a9809526260f021edc76f06e21f5c7e943d78142247406b82f715910e9e3a9891c81af035c04a83d701420e9c50c43d7802214242aa92a1112e47440b08587071e1d84270923d113648ac1b5817703d20d4c306815106e2040c58f844883d305dc9898a4081af00ac35c81610b0e0e3c00885090aaa4a8444b91d10ec21e6439587270f3648f4450886d1132461430880a106d612f410f90130c52325c224837129360f0c3bc86231f961bfc3818609139a22b44579129102a220414981e92a9e3e1c7be824d03ea444c75388b91f92039421281151ea2123c55f80d717410e960158d5286d70e941b580110a1215549508899230a05841758586874b0dac0e080110a121554950889723a24e1c75a41f783ee314a1b5c36b002214242aa92a1114221b444b91d102c2161c1c7923d14820e941e0c0110a121554950889723a248f40b085870ec20e3c3cc8727114221b41e0858b29520dc4224871b1b210f0644b91d1247a05842c38761071e1e64394872b0e4e258c4ae896112be1e6c44c91850022155435c88cd08920dc4a4d87790c4618cc411849f17010dae00881610b0a0dac0e943a7802205842c38555270e1424950891b123a0e3c450886d012a0d4c30683c506e2248422488cd15910e9604a8e210a510daeaf98161002214242aa92a1114221b404a81430e6a379444b91d10b0e0eaca9f953b06920abc16d8009071e00ac82683c506e20d4c2248a49119a2564527416181420dac1d0801102c20e462588ac882c30dac1d08161277a2afa1b5c36b079600421b5c2f70b1600442aa938715760bbc1d288da85ef12c400842558fa60f6a0b0c4ad002102869c4801180222e2c050801102c2095417b801116fe0b8426f8a4e82df18b49e040a184aa00440b08b7f072a2ef43ae8579072225ec4bb837102ea392c899816f0e561ca442c9185257a0dac0cd863b0aba218ca4d953301421c0c727439184aa00440b089fd17790bde8cf8bbc84ab00440b082f7038a09545de875d06e20e3cab78db5157602545288ac905c252a459684e710ce1a34561918514b22b0485f84af157d0bde8d9801082c3058400882f709be294a17bc011177a05841b882f71c7a19e41a782e11c422e345288bd085ef05840a480110ace03dc56684ab173e107c03a8abd1d4d09560e28bb282c300443e08160839b0b8433c41618022163c12a891d123600445b38011039a05842c3834f177a03dc1b8907484ab07340b0858700222ef412a8e3d0cf20d4c1a7809512be258c0c794f284ab05842c38011177a03dc12a41cd82c2161c008957b177a03dc4a68a19039a09561b8838d0fd10736008957b02c2161c4a68a1911f623f45de95d30a3e0dc4a8c82e111aa293a0b9c1c5110905868d18010820b00ac0cc4011802204140e6858707120e2c93c8391170d0046082802b02c2070498c811b0022028c0cc4161839a161c4b9816112ea05cc330844906e229341c88b87069e04bc1e0886710d246149158b1d174a4af466c894b033505ce0158105039a161c5e482e105ee0e9c12a8173170d0e9e0bb81c1263248dc1598fa284ab07342c382e105ee0f0c434922b149a095404a951f0a1a041a12ac3a704aa11221d3c1cd0b0e04142e1816085ef07342c382ed02c104160b081cd0b0e2b1c08282ed86e20a42082c2ed170e07342c3838d02ea04140b083ad1b9238843d980c9019a2ee435a8c950a961222176c175039a161c85590f110ca0e340b0825508920dc41e182e10bd22f2212ad5cf02c32f340b08b8704aa366c5634255979a05845c3923d11e621b40e68587071e1d84964809504aa0dc42248aa5149a36e41709013179109560e68587179a05845c387612ade0952008c02b27f6066400880c682c30bdc1768ac707221cd48f690a102c24c4a1c8c1cd0b0e04140b98ac685ef0bb456381c102e50bb65e681cd0b0e44cc8c2810505d7149c09d811b257a2e540cd82eb0dfe1c6ca4d844885d70c8c6809188839b0bac0e683b525810bae1758b8705da29344b98975074e2f343968e4b158e0bdc09187d485d70bb41d08ac705d62f343e183d685db0bb430e8bcc85db39c4a5e82ed0f3e2e1a176d23d11da46143088011023637c4015852723de14842f28d0118060bb43aa42f7838605dc015819d05ee370c5e642f782ee070c58f84490ebe00ac3ed93fb13462ebc0ce85531f7a066c28684b307422e1c0a4923d093223b42058611230a0e4437f92730a161dcc5d291a70a46) (ReplayFast.packedGroup 6 0x2485743d3801216f2014c00900510f3673b82231cf10f1e1e3823d047e3bc21e3d26b20090f0620f862e875302ec06083a2874f37bc89a8d468747002496d90388743389448c822f17c50e4628c8ce915d6484a1bcc36b06730ce4249849b190d0dae24e84a9096231ea19ccc9b094e31f2176c4ef26a50b96015903a854305f4184429b8cea0042148d3d9002109d639e81df03c60ebc0a1834a831b06340c581eba6ba00420a3c29b0021042e7038010818b159c07b81c527dd028600481e1272d01de764901f04763fb2013c0090f16532c2b2851f2ae5008e1728010803b05dc0e28290801302840044015ab0e0042004c0230012244c00a801d2b0a009a00ec0150012008c489801d004f12c4487401d8b6616dc2b381c5261e22143b640158012008c04e890112260b8400888f7002a245400e84a9120d007606281eb12b6243a00ac0090046004400a89070cfe0a8200ac02300120f9c2b5890b0ae623dc2ad801d0f962cac00a401d921e4e1cae78916802b008c00483e70ad6242c008809d1202244c1708015003a023448283ef1dfe417403b82e5021500260118009004e00741768567028e09d417643078eba26b213ac0090ace147c2bf83eb0b6616dc25b92bf23b609d43b6800e85df1ff48789174828f1cc444287c11a7207145f0814685db00441768a03094e0bbc4ec4303aa8e162a176c4b100220bb415084a913ad0bb604e89a705c200441768993025e0d3c2d985a51c360e2c49883c510ca0bbc8e88681247a342450542ed813a269c170830305da004401180090afe005425b83e90e6a4d2428289310cf242ec50389510e3633348ab833907990a8606282a0860712c426e42f7a57a02aa177c3e707d615c4062847085db148c1768a03095a2702176c523095e12c44df42eb8eba36e2150c5712a69053601581fc813b02740084023829a008c14fc02b1a690a4607b931e829b07040a6419b870e00420a6c0090afe33942db8027033600241f583e900220a443f68d7927960b2416182b702990a461f3802307d615c4238427583d603dc00485b30b4a1fb46bc92bf0d560b0c15b868103fb0a7c00841eb87ce0fac5fa41c387661f5c24a8fd48047008c063c0c50021008e06380231af1066e181810782361c6c18e40c7802a009c2dd83092631008e0118015018e00242bf8ce50b6e009c08d87ed056e0b2416582c3029a1c6c083414d80121aac08d814d09be1ad404e857f19ca1f5c24a905b205241dc02c822910a1053601585b30b4a07bc4c2829b0e361a02083c3030639028600486ab1af10256150801180560254050810700222cf45294011820e55e404a8011094e12b424d84b1148e291452481eb149d041e0838095002205340e192bd0336428c44b90f103fa577c50c41fd80224af40cd90a3112e43c4ae784490e62149c08d871d03d209d41488bbf11961a8c6a8802703fa274a148c01105c2256a13ac11b0e3a004448e88cb072107a638f85e50645070e04a8107029a161c00892bd0c3a066c50c848d14820e244c0414d820e05342c3861d074612320a6c095020e004495e819b214622648c295cf089216141da82eb06e228640e9948c820f02540508a53020e05320c9cd5f0331053605080112146129c256819b176a527c5d5410781422b3404a8a53112e2264878918526522e3409d93d305d6574204ac107012a161c0a68149032610343e188068327041c04a8587029a15b43f9873d07461f0c28c82750c7a175c0c995cb0d5a1daa0a6c0a1020e02542c383a1159a00440a4814d08921ed41c492bd081a0f4c17784b117a1053608380a107422b340a6889721e240c41c48378812b02840e1829105da112404a8acd025a46948788897029902560f48094829b028400890a3095a066c3c98baa812b028400880951c420d4c03983c510d221ac9159203029a428c25384ad0206066c5da916f17550bb60088511014215641b887b5296a2b340f48e208523070c00882ed0f6a0a42176c1c3020e0bdc1b583a7114221b41768e2105c20c1c56443a7802214448519493095a066c2248793157d0bb617683c286d7041c39e8581038605dc0a183af2a76533c1d384490ae61d8c98582b706d637ac3248d7d0c2617f467043a78e7a0044288855906e252d41b5cb231c410bde00491211239095644e949283870e3400881c307220284566928d020d070e00881070142070ca9f8cc083d357cc08341c38022041c28881e90f761124a498371114221b412a81c3078d09561838e2083d3041c00882f72a7e126c5dd41c386a64e346704107820e161c12a838b020e070c12a81e90b0e00441b5891b123a551c224857325160e421b5c34f025e004428893a91192055407883c483d3070c083858704aa004496b81e884ab070c08385870022144412a84492926225c878917515760044197c7c5108d0956ae781c3820e02845c680a10022070c2538bb48387161c1a78011038607a6aa3844883870284008812f095a2eac29184cb03364ad40388073012a18b438d875509fe2fa2083c1c30142041c0f48b8d1576258c4af81770752370cac841e9802207a408381c3076a1f0c8e08fc507ba0d4488b839083d304bc08381c3002214440508acd1f7a066c2aa90a31132226c308922b06d60d4404a8255065e130c45a814f07da)))) (q (q (ReplayFast.packedGroup 6 0xc4e18980108313062400846538ca60042351c6a300211a8635080108a7b14f400846918d220042336c66d00211f0e5ce80108c3b187400847c1936600423ded43f00211eee49580108bd317a400845e58bca00421c1c38300211eceab580108c3f187c00847af8f9e00423d5d13d00211e7ea4a80108f173464008458f8b1e00421c0c381002107260e48010837b06f4008450b8a1600423c4c78900211df64cc801089bb13740084775931e00423b5d1cd00211d6e87480108ea740b4008452b8a5600423a4ce110021196632c80108e6f50e40084717a7be004234dd0eb00210f5e1eb80108cd719ac00846698cd2004214ac29500210a26144801083e307c400841f983f2004213ec27d00210a1e1438010851f0a3c00840bf817e004213fc27f002109de13b801084f709ec008427984f20042138c271002109be1378010817302e400841ef83de0042332c66500210bce179801085d30ba400846778cee0042151c2a3002119f633e80108cf719ec00841f383e60042338c671002107ee0fd801085330a64008467f8cfe004234cc7611b090cd60f181dd02360c62005c12d0eba14341a78b2f0d3636e400587fd0669197e34c801089832a7c03a8c7288f700ac7e343a78bba0f4a02dc09d00b632d4ae783a687b704a488443a780220e9c54c811b1966016c65a8c4314024af42938b3d0e62329c58881e90aba0f6c2c5813b075a2ca433a43db82ea0dc43af93291a5206a4404826b05b201648c28d1a874f32cc62183a707b6162c097847b13be219c434918524562c746368c4300b632d495e8731194e252c8aa447b96e60e9c621858b13be21a4915951f0a1a4af465343db99660e9c0088c431402451c71e8b1102ee16dca9f913d0ae20de21d3cc4306a60d3c5b9858b074e016c65a8c43071a0f6a1d3c02b1886016c65a834f0b160dc41a98b73074e0f6eab48b10874f052402d8cb5034a074ca45405b98861e5401583a700b611ec65981d307b511ee1d38a991886016c5889175102223cc4548c4300b62c441d38a9922ea1c6c405922b025a004423d835316e6455ca4187bd18d911ee621805b16220e541d38a990e36004495e8ca70a1a05d40968e1b27ae040ca418058866b08ac0aa405b80561e54621865f00b615cc0c88cb30fae0e3c1b88f3901c6130202dc3a7153215e4621873708f654fc2c583930e5a0d3c0978717247a23bc9158849163a0cd46368793194e12cc286805b10fd1cde0088177227a0e9c54c8c4314021cdc0818127022a329c2db850d0b164f1c94487fc8e6f00440bb802b28720de238bc761188632cc1b891828cbf05dc01580111402384432f819d1c0e1c1608a866f861213ea32fc02b0f2a310c2b983db19650e9e59e8cdd162200ac0088a010236197c8fe8ca70e0601642b9811b02761cd438d8cc90a4e2e548c48323074e07a439b465f988600446598371233e562c02c82fb0d650cce1c9833287ab0f54008460d805606721dacb3d02c90306060860c82cb059416ec09d15cd05960e787b9039e149c0b281c1162e55ec0e08b1112661cc41b883b505ba2ad416d83c307120e2c2c5813b0e7e143e08d81e9165219ba1dac55910ce21ac8c292032316428c72842ddaaf62c4408d92bd0cbe0ed20b2c1cf2af655e45888b1702360b740b2808915e6143c1dac37118aa1bfc1c3c98500210b760e795790a4e046c499873100560a7c9e9932b23de07a40208139005202e464741cf839e0ed458c8a1126322a943eb80c5021f04640878308839f0ed43ca81cf070e1f5c5528b11023647f458585550a1247b416e4387927a073c3ca83b512661f2c14f811b0fae159c3d593d32656153c0208564839f00440e081cf0f2a0ed43eb838705b61c12378c5bb0ea90e1e3ca83b5039e1f5c1c381c123fa2c2c37888a110da1c5c2c58735074f04ec29385bf023651cc38d81e9131e462419194830b8a0e9c52e43878382073c3ca83b50fae1bc4450886d0a4e15cc4998011070e1c5c2c587350276046ca39871b03d24624191873783ca39043c8471787264b24382cab50e07046c6e746f1839e070458890a323fa2c2a372c5730f21015e89480568d6707bc18c4349832e4d82092c735096e0d22004c0090249194e004865283cb00240f246a380123aaa350c0090d651a660048d3c8d2f00248cc46918012531a342c009282d19d60048d488cdf0024a51466d801233e2330c00919ad063e004818e8c8f0024663463d80121bc2317c00915291876004883c8c2b002432344178012105a309c009104d183600487c68067002401946098012506a2b4c0090ad113ee00484fa837f00240df45f3801240722f4c0091f6517960048e14868b00241a245d780121df22e1c0090cdd16f600489a08b77002491445b7801233422d9c009172d16b60048736834700240d145a5801227ea2c7c00922b105b6004816c8b0f002496d456b801253222b2c0091355150600493908a53002446641c980120722285c009193113be004861489bb00244d744d180121982265c0092b1d12de00488e08957002441c44438012110a252c00909a1126600486a0891f00244cb448d8012232a224c00925291096004866c881f00248fb440d801246d2094c00902510fae00488d687d300248bb43e78012486a1eec00922210f6600490d287af) (q (ReplayFast.packedGroup 6 0xc2c015841f050e09dc144800700f602f471786b719fd02f605e83611c1102f635b837a807b00f401585490a6e02f46f38287034102f60f7814b007a0c3410087f325a202f4003403d829600ac20f81dd11560fdc003824b1a1e0a544568d4d1c5e34ac71b803d0b9613ba456c007061a0d840748d268497052c18683f7000e03bc16c8cf706c2092a1fbc02b0a9214dc3f981a086f70d8467b414b87ee0dec6fd802b1c7e07bc04e8d5909ee22b466f90d51c4609040a583bd146522b61fb837b1cb208043f98007052a39a42e58d59007a107c0ee8d0f1a7613be04f8831220a11741f943f7850e08021bdc201083e0dec6f78d470056379c14a8df50ee2234a1bdc2010fe6001c01581dd0a8e13cc29b84e906f638bc04e829503de1e4472a85c90ee20fdc85988b71082027c6988d0f08750fde17082df169d0dee100837b0056077427984e90876343c0748d2a86f708043f9800703ba0a5427783f7097e1dc44558d0f1a2e027c41a87e508ba0dea3f9c4772a2d13be100847703ba151425a809d052a09f40f788ab1a1e22a44b384ee8c9f02e401444ef8a8e151425c84b509e614dc274843909de193c36a889f0fe522ae27984e9087522a645482db05be30f2454cb4905c22db2125c02b049508060158200914f228c2318e590ee238ba451ccff0ee2344235bc5cb08c61ada23bc1dd0a92151425c84f50a6e13a406384770056179439b83170c2e1d52450c4a716e922762b98d2e90b7091c42d489186f2437c061488d90a2016c2548b5e910f106406c8486910b1c2c0454881a0e608c4812487f809e012c0cc419f8ae203040cf487b899603120cfc3d9033d209e25b927d00511e36288922d2a391bc61ca8b2f10ca4b22058c0b1281e051a353c51f2181195e32a86330cae223434a43e38ae61d8c3dc848f0f1903ee662854b0f7e1a9c89b848501f60f8a30ecc0b0789175e1a983c510ca4744434922b0bae13945b845d780e20d4c0aa84d716e114c60968395078a480443288690a62474491593b70f3114b6099852c83a300ac2eb4125ab9604920cdcc070de106260cd8188804f1f2c013401f803e074230cc6191c910f560cd83d48c2702746764609807e529a2bcc1df104d0c4e06983128a5f078c37b83d28a4308b44f84417817e18721f1c4170c110e76015852087031cd41c043458056184a019c1df0065076e0a183448017143443d834f073a0f8c0ed800a8a5b15e4297852d231915e62bc872d10fe1dea43dca2f0a5e231a43ac58f05d2197a36fc6df0531217644388e3293521260bb81c502c11b7e36f8094900f112c2b188068fc70fe43f1916e9087031c33b8472904b36ac6d787711b410d6e2a38545104a0d6c719483d9df23c243b88f0690733c9c0778fae86630cc479580e31ead15862b092e49047017405047ed8fda3c2c0778f4a8fdb03a4aaa41f1817e07c415147e98fd21fb44118e8e906f3a440748ed48fd3039c3f4482d82460454014482b822a048c05048278146019c01448259cbe39742a8482381e222ca40ac71b0645201e40388cf0119201e02e88bc8123107c04843e787ce1eda401c2351db51fce05584a70926324a2d6c7bf0b591fb607480e31cf91fa607888908fb7344c3ed823f1fe91f8e6c381288fb7091468947d9894e228a3eac4a70952016a3e7cc3f0f9b12c424e8c3287d715b428c83eb22111e8608080288f3f00ac0cf437b8b96453a1bac37506f51df62dd86628dfb0b040df464d8c060f4a0b9c26f0165041e8cd919281ef03dc2b38571121103de07b864d00b503de0838a2901ee05cc550466780560682326c107145205dc07b8aa10f42126c54643a982ee0ea498145d7824e1c943be84d3108506960158fd2820f027453681a500b603dc5508911020e175c2c54107820e2a7c07b8aa1265220246c192bd230a1bfca4d8a92834b02740838a9f14da4af454990a31132461444b885721e205d41c68371130246943af895b0a0e2e24a4d410781ee573c55040f781ee041c5148d9b1a42162c44b81a5214655dc02d40f7820e28a404e8a6d153e05d46cd8d250b16016c0d280f70aba041c514809d14da0e540ba913306e2467c42c91850b3a54cc16c82db04d619440a381ef1479041e0838a830c990cce47788490665193602d80c5003a01240e2891101721c1226dc1150611041e0bb810700b603dc0e2879e820f041c2b881770a121554095858b02861cd43d58344870705dc1b7c02b0f3d0796063867f1c0106960d2805b22e2041a0e7c069005106960d292bd1526073ca848b0a839f4dcc65641a58f2a0044083d2bd1525004600887cd09b500468bd805b0022312c5528ae7270e15542ab8c3d1856527c2568c1e802345ec00881e3020d00460d2836f09b6149c2b985bf020e046c38d801106460e0c0fd81cf29ea099c3aa81e50f22248c12c83dc83cb1bec99381e484cf1cbc399844907ae1e420e7c71b02360c8c2938573027651cc8c481e514ba1e442a489230341069626d91fd039e016c0d291cf04ce32bc2848555296a0b6c0088b7a84cf136c0e7805b005606948e7826707860b6429391fd270e366cac58dc70b160bec33f80c7151211cc09d86fd03fa0a8c2a2853f0c9a199a000c02b00011f1e015926e8e07428c05544db8236136c93f40118e060042359c6b30021) (ReplayFast.packedGroup 6 0x8bc83940578056015c143905280af00ac025821f048a08ac844902500ce516c8a38578806300ac001821f00620a1c829805700aa422202bc02b048641ca02ac02b0006011497381dd037a04d402e808f0a4a38dc71c842f0a0a00ac3a29092806300c4157802b1e6e000c018821f04ee40f404d804525ce0174047841f1c6e38e42648831220a22048448435210a00e422f83f30b9e3f34848815d040900c60158f3701de414a002c02b0be20012001c02b11a240248398003046a088c8298005855e4092001c02b20e640240018f710076001402b802b11a20aec8129009102644a41014005805640240018f71007600144098056800700ac83988d100623bdc02e90090086015484486c1102602840a3825d011e10d400140a1805600c477b804311a2017415d80a1204a03d407e906906520a4c41081e708f2165a360c02b11a241cc8049129000a0aec812820384063f8a002c02b108244a4468903d028e0abc002902480ab00ac46880311dee40242e385ed0d8201540f3c02b00ba402484e80371e6e046c41585990046051a02bc02b03ce4022018c02b01e2414c4689009055e409401882a9207900c6112803100ae204c0f348d18056234482988d581d23d7a468c02b11ae3bdc4688279207a3d7c4178835112a32f484488310fba43f4020900911b239ac21a88d491b300ac7af902519e2088c83948d780e200ac7af80e71ded2356304908491a300ac467cf5f1197038c79b47d3a22a2e4c1768d808c9b00ac11582bb204913d627a864c8f9300ac7e541858fa61efc3e48ae90fa21efc3e48ded0f7e1f240c28b1b182a4b7495e8cb0830b1f244659197030a23c2465c7c927124af46cd8c088dcb00ac37247db8056266a1a3c34711951ec63ed87b0919b0bcc13448cba85e232c6cc8eb6919708fc49648c99cae2e4a461c2c91f1906f602080a303791d2e3a5882e917b050c81c48b3881e22be180831a915b32041e948ab8b4e16d43408758914f1ddc98083c4833b042c094819c914728cc5548b51169632fc598487b814607620c9c3d9032620b22e1c6db0da2504c2e148258d8e1b34829425384a6519c3f9c49d00b51f3e38695f88c9b13cc25c864c868f50bc11e83468f9b1f3c3e6805a8f633ba46c68eb68dfb0b0c37e4791844a3bb2231c3e90f6d073e01c85cb08c6443a0bec17d037e073c2b4475983ba07840a346b79e7e3cec35d8f3c8d130934718419f87a230d42578c18832702ec98141198d2e470c01440099b6e0474685800903250306060819f02320662325c0710eb518f638983d6833b06640ce940907b117be3df956689d3451c27444ef8d2e1cea274c1770b6d11b60c8912308da128223bcb55094e2d4a1fbcc17092630621f1cf5301c63ca21bdcc2711a108ce8088fef04663afa1add559095a54121aac7b116950d1e11882471d650a760158f34852f0b8407b4153825a054c0d6428d8c9618fc0a3428b86e22652142c87b0039093e34d81da8497031c00e42078056049c39b41c780560f8a0dec05d005106862a4870b07b1052e24f865a81bf12ec00740bd845e2852059c5490a6e1e7a01ec02b007901ee2e085ef0d1100f603d803d096a0c5c059407b807a01ec25a830b01672e4c2a4873680f701ec05982d9051609fc00384b5007a2e4c0ee84b90bca1024a1a828d0bf6052a059c03d016602f46f38ddf1bea09fc0e340bd896a13cc2748b4304ee38dc0e38e0e8167194403dc4b5007a2e4c0638354807b11dc015803d062e0c2c04e81ef017a02cc03d81a101be37bc6f38ddf22fe06f42318cf304fa071e1b08006837b30b45b1835302362a1206fc477005600f418b830b03de02f4059807b034219440fd81dd0a9212e429b80df037a090c120822906b620942fd83d3038e081c1388296838f071c66f420799fa0b1c69f41bd81be01ec0f7809d007a0c5c23b84f5037a2d1432a8759169906f606f841f08ee00ac01e8317061607bc05e80b300f6068432883bd077638bc71585cb040e06f445388a318f2026415f8d2a81bf11dc015803d062e0c2c0f780bd016601ec0d0809d01be09f4003809d01be081c616824b06c21174704424b88ba38ba103c3bd031635ba06fc207077a38bc67f846301bd081e3288c2d08ba0a7468341a1813a384c6f18e191c46380c3b88361000e09f467d8463185a037e16d8b628167151c01e802b062e14dc3c881dd09720f5c30b828a80f700f418584f509ee01ec69f834701660ae400340b3807a0c2c05e802b050a00f4185802b00f6013c06f8e37052a09ac27a84f7068e34fc2a4854509760b14059863d06f5037e02783611c1e0a5413584f509ee0d1c69f85490a8a12ec16280b30c7a0fda03dc03d061600ac0d0800701be0a5403d41a1817a07ec0f7809d007a0c2c027802b04fe38dc6fa8e1f1c1e0ef40d082071b55068625c84bb0cb1037e0ee803d009e0c5c18581ef017a068401584f309d2037c125824f19fa0dec1b083f7999e0394693437b99a6039469540df83ba00f40278317061607bc05e81a119e60dec1278cfd1a46037c665437b817a00f4185831703ba013c0f781a109e613a4125c43f02360f820d0c4f509d21d5413581bd051a052c13582d102364b9a0a5c02b0296379c67f8da119a638ec04d822b141d052e1b08cf71bbe03ac66740bd807a))) (q (ReplayFast.packedGroup 6 0x3074af983ab012611645aa83531dc90e0604e8c1d023626f41c082fb2b160dc463785410e36016c3ba8bde87eb31c40a4812d12ba392c69084d70ffa403c5aa81ef0d66205417d83f518dd25766388a7722ea366c5f3812d237a135c405922b0206053c32584588c9f02fc32747f389361fca3f3c24f12ba2bc48f48af716fe1f9c579495d8936093a4a2d14702ee25063d585b6849f093c62e894115da250e0e291b29283027460c824f18ba137c53991e918c60e544a1424f849e15cc4a08aed02ee26c44a28be50f5613a24a2c24f257a316c2aa953d0256573c631424f98c2027460c837112822bb459e92bd14e654f4aa38c5517ca1bfc39a824e928325044a28c609283573c63193891281251604e8559136230641c68943270e256c5398c63091a0b8462f4943813a30648ba880910224614479894318ba47a46318b7f18be366c9248be5257a55dc62d8c610aba0dc44f486789287027460c917521e2225c8518941a57a316a195c6db0655244e020804505452416025881f0472244a190c6fb0dea0c8245bc0b90845223e1748677018e0a8a3d0c1b5059d108e137829886572414211832a8e0305dc0df46bf87b21e82349c261057a051a343c261057a0a62311c0b9019e09bc867432f813a1a4c253868686270dc409841cd87de24020a5c14b167e250c29481cd108e2cea0e6c14b257e2cfa0a5c14b16760c4c0e6824b154d073604e814b1676137c5188b31065e07342c54313813a052c59d84df14622cc4197858b12862cd424e8b370626488455343138626071400e80db017e13ea197c14b16fe2cea0a5c09d1662052c553838d0f6a2574518414b813a2cc41b885591282251495e8b3d167228c428490a3219a315444b88990b921c048e89185065e2d041c7924919de566c31986bf0e4e1cac2c58623111e2ccc45b814a92bb250c4ae8b41096212342c5495d8ab24e1c59e8aa692b30c8c4988737172525461c7956d259125362a68666929714ec2a7879e884f1b4c1b7402b8056109a3fbc02b0fed24f60158d9e915700ac455419d805606720c9c02b032524ee01594d6913b00ac44e475980561d62341c02b0d050a36015828c801300ac00441f1805607c241ec02b107902c601580b08c1f00ac307487f805621fa43ac02b10e91b7e01586de8e6f00ac39b471780561c5a133c02b04cd0ea601583a8821700ac085429180560a42013c02b004d24e601593f883d700ac0f541ff805607fa32fc02b0cbd24d60158c7e8c2b00ac30a49318056378223fc02b08fd22e601588b8815300ac054492f80564a4a3d7c02b0f5d0d9e0158366925b00ac4ff43bf80560efa495c02b230124860159302923b00ac845491b80563832151c02b0545246601593e48ed700ac3b544c58056131248bc02b1ad1134e01584d2922b00ac70b429980560a621eec02b07b9244e0158fe8922300ac6c4490f8056368a485c02b1c6924260159022920f00ac83849058056421a480c02b209d23f60158fc891f700ac84a48f980563f3a47bc02b201523be0158ff2812b00ac04a48eb80563df2473c02b1d7123960158ffe828f00ac0a348e380563702470c02b1edd236e0158de691b300ac6f448d78056413246ac02b1ee523460158d6e919f00ac66948cb8056390a440c02b19a920960158ef4904300ac828481f805640523f1c02b1fed1f760158e808f9b00ac79147a380563e1a3bfc02b1d891b060158fa28c9b00ac753464980563eea30dc02b1e59173e0158ed68b2f00ac696448380563c5a23cc02b1f2911be0159032888700ac768441b80563a4a1f0c02b1eb90eee0158f5086ff00ac822433f80563b8a195c02b1df10ca601590568527113ca08428188964f22122ccbb19b5088609a8028840b05eca8740c18056030209ec13d03be15e4221420383c60c820fec3370631079e1bf8d028333106c282806b0c0503f6015819929d61cda050cacf16e9015628d9392809700aca1390510442401a002c40d1bed000e015809d000a414c001908f01de03a40788f371ebe3bdc7e680a3059641fc02584df038a1664a3082c30d561ad40a3825b211220948e7404b8056001482980ef1e6e027402582e1096212a40638c28809700ac001908f000a414c0748f5f059600ac839800520a63f340778f37212603a47af875901e23bdc04e8003211e38dc71c907f0776012c36a908904860b24812832b0c35012e0c881830c9201743e68c010faa120c615846f001e1f8ca1a843307f61e8c3eb877f033500160158003211e012c01580051195012e15b8f5e8063137c07b400580560014812802b050e000c84782ab207a0adc7af802b201241cc111881e800b00ac00182b1211d000e01580310006012c79b805501de414c13b8005056640f4839907f0c76026c13682af106240943ee828080ab00ac467804b8056000c143905311aa00ac0018287009600c434680a11dee015437381ef25ce031c26f888c80ab000c12d8054814300ac001828701e2414a02bc0110fad00c601580311ebe015c00182871195015e01590730056000c02b804b20a600c410f868d1c6e38e412182410452422477b902504fa0f8467e8e6505a6149409d842f067e141202bc02b00623d7c82980e11e6d00c6015800300623bdc02b80a120a619340fe40a1805600c477b82af204a) (q (ReplayFast.packedGroup 6 0x2bdc0bb81c506de12a462c436d83b6072c1b6839d2aee31da1cec36d03960e7457b8b2106d10e761b6819f03960b84258867902fe137c53d436da3d2076e258817e8397076c0e5836d235e05fa1b6c4b1073a0db428881cb257a319c9c4855515e604ac4bf439d802a076a1b6c1db09620db400a80f686db12c40ed879500220cd42a041db839646cc0ed425791ba1cac394865723c9076e0ed81cb02fe095c63992bd0e9231a41f885550a122bd40bb83830256315c5f584910e6a451c317824e84af067c1b8809d03b61e543eb81cb0349076e174809d03961e540cf81db167a47741d9891683b72dfc0bf81db257a095c5bf817f0aaa4f340e5938906da2bd4095931517d50db60cf8b7f02fe0e3c9e691ea84af067c4dc89b518d21c1c53a41db833e2dfc95e817f03b626e44da8c690ab21c1c9c38a75167a2bba0edcb7f02fe072c12b836d03b64e241c18aaa86db0b6c0cf42578396095c0cf8629122e24ec0f793bb0dbd095e0e582570c5207bc202852702360e7212bc19f018e0b6c0edcb7f08ed072e12b80150396067c12b8b7f257a05fc0ed89b9136a1c1c63441cb86da095c0e5819f002a0b6c5bf81db029205fc16c90a3079622640a58beb230a18a40f7949b04d235748a9436d813a095c5bf81db0292074c39a8305828637941824257833e072c12b836d084a4afca2f4425a57a076c0cf9175102223cc404861103960e3c71e837125b20d4cac584d705f60b845ab8c6703de15741c243f7a57a319a12bc17f04ae031c5c84257813a067c0e5879504ae1f5ca2f829786e2000212bc17f1722072c16c878b0cfe095c15141db8396067c1fb81db052e137c0bf81751a4a1fcc061945f049e112c0638380852f072c14b83f796fe05fc95e83f7084a4e2453a442587ee2dfc95e817f0a4e0cd4212937307e10fde1fb819f16fe4af40bf81cb15de1554284812b05b62b4455586290ea50fde0cf8b7f257a05fc0e581c114ea0b6c9e68555146a04acaf98a5683b7067c14b81c103b50a5e14b819e86db072c0cf8b7f038a076e1708af283af0d4c03985308397072c0eb836d0e6a15cc0bb87ab03b50db60eb81c502fe07041b68a57257a48f44bc8a7486db067c3b081cb03ae07140bf8db9130e14a4423436982fe079624d953f049d072e0cf81d7038a05fc0e081e50ec20e3c6778a79039636d44fc41e583ca075a182c3ab0d421cfc594887483cb067c0e2817f03821d841c7837114f214446dc92bd17d631a485188971136474491584e1201e0da20ebd2bd033e075c26f817f03ca0c141b6837107e34e24634436d89be05fc19a87950a8212c400841e5833e075c26f817f066a1d841c792bd15de14242aa90a303ca47ac095889715e62bd456891d1093a1c6c3cd824f0d36451c34684ee83cb067c1c784df02fe0cd428491eb0a822bd20ebc09d03ae0db40f28af286db287c3b0819f1b722b441c792bd15de14341b68aab06a60f14432886923a248ac3cc84e5201d0db604e92bd033e087c0f780230eb61d4ca1a81d3257e2bd41b887e3120212a443c41d787ee05d40cf919f0ec20e546cd8d2122661ff442c845902fe147c95e92bf18e631a45f58a79138a143485d8735025a392c8ba8b590e561ca440880230eb61d4c10581ef11e601c4aa0879b029e1a3c08186b306460bec3a3836d0d4e417480d8c5707e2075a22cc09d0b0a074a1fbc09d03cb2dfc0e941c796fe00c20cfc09d038e30840cf817f133a14a4a8141c7813a067c0e385710fb2305a0e3c09d033e05fc0f28c23038e0fdc0e08a630a22524c44b91d1247a02745ea809d228e071c0bb899d12810fde04e81c702ee26743cf860d09960e2404e819f02fe079461181c7257a352c9fa845883cb02740cf81e50f8a071e04e8adf033e05fc0e38c2309624e1c60f85590aaa155c6108c1b182e19cc26a8d36838f02740e38c2115be05d41fb86a9013a067c0bf899d091a17bc6c98a6287ef02740cf81e5aa0605fa0e3c09d133a071a0cfc09d03ca067c1fb41e5813a067c60b81e518422dfc60f865523d2308c3ae855f12862b7c26f8a63133a0c1c6908d9b0d1a23745ea87730dfe451c34d84ee83cb02748f48c2303ca1cb4abb8bd483cb02744a18adf09be298c8f48e4b1845067e8f4809d1846250c56f84df14c63484725888309ae4af404e81e51842067c225856718361574063933d098a1bfc34d439b8d1a0c1e975839b060d07960f2819f813a21340cf4459a62a2f52013c71b004d0e0633f8a8886d357cc5ac43338c5207bc466432d9b160d3c097833282ff26f41c08c7102fe071c637417f813a30741b8875f02fe2bc40ba838d070231c44de832d091a016c17083c3035221945f38857075a0da417d8f66865b02740bf8af1183a0dc41c6838118e229dc0e98e3d08f60d3c1d68be682ff027460e838118e205fc19689bd075e050c8a3845918de0dc40bb92bd1aaa319424c8b2900b60b842db8675055e048c38f895882ff2cf45f3809d14ee30741a7838b08b231bc1b889df10ce461495e8c65279a526c0bf86ff020612fc4839113064511661c095cf18e10fd62b984dc87030fd459e8af11b360e045f343f5813a307453b838f0f2a0fd4578895d08b22f9a4aec09d183a1d841a78db923760b841b8805b002a31ba1fac09d07ea307222cc09d14ee) (ReplayFast.packedGroup 6 0x89c48888d912162724487422783fa010400481910316060c49182270872456c27f84f3082611b4442912306420cd41d38322844f1b440fe8041051e09ac0048191030611ac17e83cf0bbe10b48918226847b182c4424227864e057419a877c83fb00ec13580090322060c1478923103a07f411e847f087a11048d480a308d60bf42ef84f9082a51dc0589123036a474c34041fd801220741478923007609ac46c88db10421f8c40f85230322060c891881d083e183c21e91a9014611ac05887190d72089a01dc28f03fa236446d88210076207411e817d0a02110211ec523103905f6004881d0322060c89181df02fa105421f85050bbe16ea0bed16d0012207414781910306448c0ef818b27b608f41ac88df0756028c21e82ed08d6013420485df02fa14bc269435983a638a4a3b860e847b062ca39403b92460a3c3f180090316238401d88db11b201841bf9227047a05240b1815d258a4f6c40c832510a60d620fec00904d611ec030922702ba07040b18191031603a42cb80c700c2489c26f80411cca0a3c491873908721044036837928ee1b440fe82d28e730bf439c45978b2a165a39cc4df00c2077c9ed83df0e72047a23dc1df001206440c58183103a03c423f843d119e22040518067017e031c49b84090bbe448c0148501082611ec269481d8eca10f2004c28f0d820024078864c80130a3c36088d10012207441dc0e90775207636d804112fe4b9a004c81d0012240407d481d801223f449188eb0f92171c14786c112f6107c063932503aa2074449883b11f218fc368890911721e1468a49098da2065c98b888c80131f24020892311d60a3c360846b0eca0f3c20f893d139203a43d183bb03be0024973490589e212dcaaf48e79246241447385cf04761f8a473c241046a239a482c33f11ca08dc1bf458d8b1a1a2ca36404b80962414484497f8baa3754292859514ba0cd409a81bc805700ac12a497b91d608e43e4490191fa10843e4432b90421084480402b865600aa2a0d1e90a8110f621e802b01f502c60a380b10f0215424bcc6170fc125de01481f513a516f62b981770f56042c2de4783818e1e0c3c44889818e19fc15141398272193a370c2a3260e0a62351c3712199096608d87370fb6274c2a481f904b200a2040c08101f50c76603869b2312031c37083ed2aca130c30b81030d460c0418e46e1818e2d742398d8708e232042f284b70a8a4f420b8c75d0aba22243b9810311ba1cdc87891d102e21b824bad4ab22e925ce144847292e3048c02081048c8f1bfc32347058ace071400e80c500921c1246bc38f11ad1c1608587048e7f104407d450f875a04ec39f85270e7a143a392c7251a6e035c6a7846b26dd25be28e80fa849f2cac07d411f8236047c127496d8faa1f9c25887f292d70b0c15b829892d3077c006801700ce06fa4b3d1470c9d258e28e843886f70ba4a0f409d813a0dea02bc09d00ad228e04e88a291530274454435b813a0d6a1aac09d06a9070e04e81c287a302741e84495813a1252122c09d04891fbe04e87ee92c302748e74059813a0162086c09d0219257e04e8aca925b0274496495d813a53824adc09d1a89256604e89a8928702745a54941813a26920e9c09d03a524fe04e8982924b02746174903813a2d12466c09d1849215e04e8ae0908f02745eb47f3813a30aa3f3c09d18511f6604e8c308faf027461a47c1813a30e23cdc09d14cd1e6604e8b468f2b0274571472d813a2f62394c09d18651c5604e8bda8e0f027461d46b3813a30da353c09d18911a8604e8c448d1f02746164675813a2d32339c09d1551198604e8b488caf02745a74655813a2d42317c09d14c917be04e8a6e8b7f02745354591813a29522a0c09d14e114a604e87d689cb027457244dd813a28721d9c09d0765135604e8c3c89a302746254499813a311a248c09d17b9123638a83d288f714bc08044778eb211ac0f54459896e2ca2212c0e31eb5101618b866687ef148c8b1403d896a00f488943af813a16fa0cec56d03390da607787cc86c7103c8c44255887a03ea08fc11b066a347c1ec811f27321f02127c09d228e1834333864f1a3e074a0f2cfdd08423f5a0edc0ff01f20c62044c08901f5072e15d8298833f112c0bfd34f01f504c61d7849881f704c40e587c5039603ec098892502fe134457a417f83b603ec50f81cb0262067c1b887e70b2205fc288954718aa2b4437f866083b710140e5c1db033e03ec579813123d2072c1c583690b15072e0cf813123d205fc0ed81cb0b16079407b95472b9e31ca0f2c1db01f62cf457941cb833e04c48f4817f01f6076c5798143189a0d8c07b8c730a2209541a994a116ad03ee09881db033e03ec1c681e518e6072c0bf895b0f6a03dc127858b0276528416d8b56849f03ec0ed819f039605fc0ba838d127e0fda0f2d5cf026103ee0989287039610140f2817f0262126c07d824e880b04c41f8c335091907960cf838d02fe270c3da8902839747a4098c1cb03b631d40988b7f02fd04c60e581e5033e10141f88c77257a04c463544058396067c0ed8c75138e0dc42948c7683cb072c57b819f03962cf453d83f118ee551c0f28bec87e3072c0ed801518e90e761d180bf02090db645b80b083b7076c8f4819f039612c40bf84df14f60e741b68bcb17d90e760e584b102fe))))) (q (q (q (ReplayFast.packedGroup 6 0x190c14685b10b6a16a42d082990b1e179405f80df28b20bf432780f5097604341a4800f0aa2251c0c381911fae3e047ce8f6d034a00fc30488190ff20d7c0848fd502920b1404582f5011906460c382990b6a0a3406f82fd028e1904a2c864f0976190c33485a90b62163c2f2810d0aa2159c00780bf0a52273c16291ef053e098404541878b5216d42d881470b1e0a6414680df05fa1904a2c864f0976190c2f2810d0aa2159c448410d8afa165444840df853216d42d485b1028e17942c786690b42037c0c381970322070c25d810d0b0644920e1c1c3053216d42d485b1028e179405f88b70b1e190c1468340838706440a386430c820a6406f85b505ca062c05f88b7051a15f41a484bb0cde0c9a0c8c0df0532062c5fd40df8532037c0c88bfb01be070c2d485b50b62051c2c785670bca036c1bc41c38532037c0c885670b5216d42d881470b1e19a41728641051a070c16982c5139d0b4e14c80df028e06442b385a90b6a16c42c785e504be24a444640df853202fc0a382e50c82190c146832b01be15f4062800f09760c9c16940df8b6a16a42d881470bca163c1468891028e190c32082990656060c05f88b70b6a16a42d885e50b1e19a414685a101be0704086834182320de2086c019097651dc2bf912481bf060c08681d30b06161c06f85b286570a6405f88b70b6a16a42d881470bca163c321828d0c1a05e40bb811906f20a6405f82e5051a0cac193c579064e0b3a195c2e5051a0b4e1698327a3d20eca17ec04128b20f62172c299018e0a6414688b7017e0b942da829905fa451c0de42fd85fa0a640a386690b6a1904321828d064e0cac00c84bb001e160c2bf94768657060c0c884eb017e193c277806921de0de46ee857d1ff50c9e14c82fd017e16d414691470c9e13bc03490ef06f214742c64321893a1e6217ec665028d0b9601982d085971ec442d8d1310063aea14fc7471bf10a0e3f080fa84cf155496f425387160e5c339423d83f200ca113c371156d080e25b94a083fb20b41ee41938a324574094417d84fe11ca0b1c0e701da120a0aec4490ade2592080c5c10a4101ee174843d0c1e02f402680a302ba0a540ee85e70dce01ec88a8b930a2e11048978501082a05e408b81010ad61bdc34f407b817a0a5400186b908ae09f403d80f11042207c3a1846e80f71dfc412807b08850576174860f017a098c00486e7024b0b0c0a340bd817a03c4076861a817b173c07787dc81670a8c2ee86e080cf0414033804302364b9c3f640b184de20b204ec1230611019e4e5809d024a041409180b3022a049c1d780671cea252c0f581ff124215c4149876b0d2e1ebc99e80b107d20bb42d287ee8163148c0ec409d817a04140918115024e019c73a91b3057e0534a6f80b106d20ef404e4125820a048c08a8e7503d60c2205ec0671cea3a8478f82bf058a0b2c7c78f83017a3eb2056c9cf0a51019e033814d024a0a62033c1050246019c73a81eb015a20ac1d1817c824b0414091806703d604940c9838302f904962f0806702ba276c0928e7525de50ec6a14125820a048c08a8067236607ac45e817d032602c2033c917236604140938067029a0a6433b8b93013b548404e4067820a048c08d89171cea46cc0f580ad10560e8c033816306160a8c49486710b5a0494451417d853e058c48b8e7500ca019c6aa91b31cea019c00c815d020a0c2c233817d0a52255c451417d9cea25ac4e74163922e00340598e7500ce006400b91b303d60d044fa895b092a1a5c39881d90a460d6a0aed1b3020a0e942a7817902c621fc18b87890dca0a6c058816310fe0e940f5815d07b1058e8d983a502f205ec0f581050e2e22243a4882d0162057602e87ec816307ac73a869706f102a615d8e7480b347a412240558c9a03c4360404b8e8e0c8a01dc4a9093a2d6a015c5890875002600481830316064401586db0076012c02a85d50db6031c3e5912480ab1b6c14784b511b6102445487470151012e004802b0db600ec0c8818b051e012c46d80c7111a030c4738437085e080a025c02b0db60164063885105b625b201dc28f0b0615f42c088d903a6015c16f8252805700ec015885f11c500ae01d802b00960154063828f12460a0c23782e511de08e44464055809600ac14788e7087a11ac446404b805600240c8818b03060a3c06285890096207430782ed1c52058c43d404b89be489c049841502c6258ca32846b064100ae02586d100120a3c40e802b0c1e11ac49b82fd09da1404208841510be51dc0be87a0809700240c5828f1246010438e804b011e39946ea831906461bdca1582830e82170a025c04b02c6062c491805502ba0c64058832282c713cc25a8409087102c62ee81910306448c5e7852e80ab012c0c59227082a017c21c946508d60bf41ef87412215012e02a81630812205a01dc00903fa00ec0b18523012500ee0fe828f007609ac0588dd5285607f4058809309be1d9407d828f124600ec025832b00b2031c42842038082248c11e82030e6214a2101c785040619ec13340b1851e248c01d804b001206440c58183044e094c058841128ca10e423582fd0643442c3c291248163031c14789230076012c113825303fa09ac004819103060de426f92272aa610544b1946505fa02c489242538afa15fc1294227883e00ec14789230d72) (ReplayFast.packedGroup 6 0x137c403844b0a3e430439a80fb141a03dc096850d097a06b40a9880b101a040c91587f5201e2c745bc81e90e1205bc07980b5189e246400681f51902129413282130bc905be16c83bd018e02f208fc02b00f2137c07b802719722c645088e3d069e0d4c0c4858a8107047c038808302de2dec0f7807909be03dc03a80fb0c5a095a0b7c02b04e601f42ae807909be03dc0b7858b010614340058d8b065a2ad447682fb03de18441c2427380f2137c07b811f00ea03ec0388083004e2de431681ef04af008c134416f823e020c015802702de2ad45bd8b7901e2467a0b7c64b023f020c015807909be03dc08f834f0b1605bc508818983922dea0b7c02b00f2137c07b811f069e162c041807d004e06245bc8c8d097a124c650816f094603ea0c4c07909be03dc0c4802b010609cc5b0895312aa34841838e4b06e2124c12b4273805601e426f80f7023e0d3c2c58027004622ac0e4416f8a3e1cd48a0816e831300ac03c84df01ee047c1a7858b02a3020c49981c91569047e041802b00f2137c07b807d0a1a009c08f82d90312054458b8aff156a07bc14681c30b161d4c3de95c306e2000c4728907094639120e1cd8b025e290a0a8c50d02a10626015807909be03dc03e850d1632054609682ef02a9047e015807909be03dc013811f19720a2c58c411f805601e426f80f700fa14340138531023e2c5a041c02b00f20b6c26f80f700e60d4c03e850d004e020c58b8b19023f1d74061c961114d020e015807909be03dc85d807c805701e426f80f700fa143425e856712b20b74268812d010619d4039811f0fe6030c28e8dc50b161cd469087fd029e040c0f484930fae2cac98b841127821d1c30b832306d22e4c86181c30055030e061811f810619d403c82dd09a2009c353807d023e137c07b850d1b8a162c07d812d00e61d742ae84bd0a3e1cd47258d2109c621f43fe88dd247e040c0f483d10fae1c2432887730dfe12fc2149188823f009c353807909be01f407b82dd0aba1344259811f0fae2584183847d0d31047e1cd90be8107134401386a70eba0b7403e807909be03dc041811f02a2162c6cb80c9019a43243eb41518aba14348ab86ff1a42220c06384c4823f020c26882dd00fa01e401386a70c5a1fcc3ae811f00e238a40a8411f8c5a1fcc26f80f70a1a12f408f871f2782054624987d6823f18b428e812d2312162c3bd8d97245603340a787d7020607dc9e040838106030e4af87f28107134401386a70eba0b7403c84df01ee01f428680830b16365c29680c9019a102c86387d6810701e426f80f705ba009c35384d100fa04b407d84b3043e1d742ae83251c961cac4b083071a4236143fe8639163a0d5c1e89539109d01f603e92bd09a901f603c84df01ee009c03e92bd195e32b41ca89f702ea0c1c8998d9b06e2467c34688590b16167416c88a9228e082c135875b05a206f43dd407da57a2c2a03cc0270a5201e403e8027052e2c5a03ec05b257a009c03e8cad26e632ba03ec05b00f2428c44b90f10692016c03c90a31132184444b90f10a1215540138529192e01f48ba80f680fb1cd41d78527023647745f8921f28e607a4387807d2b8e182c29b8549023e1cdc061407d97e21c3c08d852728e6487c09d8735075e01f4041850506ee10bc3ab40839c4e37fc1de88ca80fb046c29394730276451c03e84ab0106096c0148273001d01e6268805b004e1a9c2ac938705b9009e03c8959004e00443b1857309be015c2479206804f573c01380790312225c95f81508313134497880f682a301e402d81d321461c9426a407980f21f2c0a88961002201e401381d30e361e0c00880f7025a016c28893a9201e2e4444691570f8505463dc807980f24afc02d40798e3615cc9038763002203dc4b080270b0a074c44e818902061f1c4cf4027ab9e004407b92bd16160b7401390a3112e474458c83a500f24922013c933004e016a03cc89723a21a3403c858b247a4ccc58c4079aaee1a341d283a300b61444389889b2456225c8e8857312664ccc38d8b190ec213840aa815100e2040c1c383230eea2ad40fd85c500f20c9c07d841312f10e8e02d893302920d4c55a871b22ae0e8c07d863d093e24bc57f81d306dd0e96499896107160fd42c543a38b5616a425582131afe46221cbc15f07b908ce11983c9047e2e6a1b4c54b08a222b21adc3e521fd0d3631680fa80ef01dc1a68ebd045e400a1a6c2230f21015e1a683b500ae016c95e84d512b24b4c287858a869b0ed402b835b00b60da42c5834d0b164af425680fb072e4b745b643978236347c95e833529e218b42808135215a274c4bb87db17250d6e1cb805b00ae1ee41ad439780ae0da64f7850e86b7162c1da850706b34b74aa24349a422162a1a0cf412a2a3d92195c32b1d06038c74a432b81ce03b478c432788920c9a0a2c1450ca60f72193c3d712c90bf62a1866685cb0b9402382fd259e4bb4093832285fb10cc1729433008e1e4c43087230b4646244f642f5ab6e0eca172c9dd172509963a3826485a7203c07d41c98416008c0f7828d03921864459428d84e2003a0e1c05d008a06460f7808a830f0dc454d410d9ef23a6c0728f4481d73b8482180eb1e6504260fd82a281fb031c07e40f58a4a03ea06fc2a3053219140f5862906ca17ca046cfb10d9a3f72007c1470c82)) (q (ReplayFast.packedGroup 6 0x135c474421183820e0a103c73f04c9075e2518188834f0b6c0eb40f783de18648a3862904c20844327829905461914176858e818b0bcc000405b816a099202bc56d0ccd00c639f848a802312c4000c0570062016c06281a7002203dc28880010b16081c1c5812116f64af40f78caf2146226c91593c702062052103c0010b1603140d3801101ee00c402d80570ec227ca0dbc0930e7e03ea000c0010286069c2b989eb1289069e0008177036e1cdc0db871d0062081c018805b00ae00040d381c101ee0c0c018800102ee451c2db88df04ce016c0d381c101ee1444062852900ae02fc0fc896b06e21a8c47b88fb094e164a133c1b700620314294805711aa0dc401882078faa32320e8c0db11bd06de0db81a7031600c402d8001038203dc288805703ba078450680950ca21a8a0dbc127022a048c0d381030002070407b803102ee016c02b81d10f1a06da0e8c03100b61444000817700ae32b4851889b24564f1c0dbc5b70b15069e000817706de00040bb81610062015c02d8dc7034e06dc07b85112542226c91581d10206048c08a93c70b16050c85b89eb0d0907460d3800102ee183429c81d1216e140424341d181b600020dbc1a722f200020d3c0310671031600083b10062016c24d84a70002031413a81a7203231f20d3c571128a0002062c0c500ae000493c80f70b160d3c097803100b614440bb81a705b207bc0db876303a222246e392a1164e226a0dbc057000249e42c5803101ee016caa39019093632820d3c03101ee015c02d838b2a8e0d3c2568511000205dc1e284a710d221ac9159203278e428c95081030aa6069c6568c8d019a082426641a78ec6074439b80aa82430d3c097807305b61dda062c057000249e407b858b069e04bc018805b2a8e573c95e8b7926d232b204ec0fb1bb2095a018c031000207148d791e9018a040c04e8b210b16015c1a781210a1a4f1c3fe922b23a221a491e89df1971048602b8caf14fe57d4656409d9092000202bc00102ee256402b84f7097604840e280c5013a06da090c121000205dc39b810300b6015c25a84d504ce0fb42a28537018e11c202bc00112b21c1402b81218faa1fca02bc571000205dc3d5836f0e6e081c0e081c509aa03dc02d90a3112e226c8e8922b00ae01e6227862280af040c0008959105a015c274858a80af2564000923d025e134491f87310126030c2b44027898a1bfc18e400b8e7e121a000c027064a1a9c03c805b0002002c2c580570fd603da005c00b064a04843eb86b5000205d403c805b004e1a9c2ac9491065a152c07b812d2806225c8789511034d048603c849b00b5015e03c805b00020c9402b92d302421352192c07900b6009c000832506920d642c54349804e0c9403c805b0936328400586b52922152c256817e864b00041c68324865b01e400580571ba50c9603c832500ae0a5a192c07900b600043da80f68343150c0d04227844e19ca080c6c90201061e0c385be800b05e400242ef83c21bf211fc23f0e210bb62dc88b28527372c19440a9854a02a2133c50904cd057633f815c804b15c4149401f804a007a14dc29b24ad08163149336826309d409840bb8176081216ec2e90531023e20f808e8517107c2004281883e101a139c41f080503ee22080fa84cb10e407d4257887603ea109c3ff01f508261fc80fa84070ff407d41f5886203ea0f4c42d01f5070e21580fa835b18ac07d41898c4e03ea043c08701f505c61fd80fa82df189407d416d8c2e03ea0b2c42f01f5054e21b80fa82a3188407d411f886a03ea079c43301f501fe03f80fa810b021407d40cd8a2e03ea061c41501f502d620980fa8127148c07d408385d219b203ec7590cbd00ae19a816c8003000403c805a80030b740138b170056162c000954701ed01d6a8e8511025e0d3c402402b805603dc000c07502ca000203cd1e9001500ae00591e9005603ec03a8027162e002c02d85110c8e315203ac027162e0dc416e402b80ea107c16e8149004e2c5c499800b06e247a40e9864d01261eb44b882028017009c03c84df01ee01f4286802b023e002c58b808301f601d406180b50b15030e1a781c2816b002c0a84083816a020c2c540b5804e01e40058b17023e00ac26f80f700fa1434259834f0386231c038807308162fa455a4083804e01e40058b17023e1d7401584df01ee01f4286808322ae2ad41a9807305b6030a041c083018e009c03c800b162e00ac03e855d09be03dc28686ff10ba1312005c11f010600ac03c84df01ee01f42b3857d016a1574005858b019a147407986ff12e903ce28684bd063a348444140cd80fa01e4015811f016a020c26f80f70016162c28f80fb00ea0e542b3857d0aba04b428684bd019a153439b8103029e35c43ff86ff0c220c72066c0c7097a11d499e86510d361bfc0b840b5804e01e426f80f700fa143408f80b500e201cc2608b790c5a2fa41768501081614b42c59157041608249a840b5804e01e426f80f700fa14340158083023e0e5409680b501e6328406681ad101648ac807815516f20d3c31687530b1503ce0418079004e137c03e802b023e03dc05a8395219242fc064868d035a20444799248816b28341ca84df01ee04b428680fb1752162c24b8ca1016a0324a7790c705021a343578419216a1ff4807814f16f2040c20784a4816b) (q (ReplayFast.packedGroup 6 0xb8400080450946000a004c4ad0007001403380c7000600240008083012e126c2538b5b03120dea04bcb5f092606241bd8b648013001403380c701060022001c00500ce031c041800300020026170835480070014033800910be031c001829101060d541b8803991422d8a001c00500ce248c01c80031f820ef404b80831286248c1aa84b109360b8c000837b0f31025e063808f8946240a01cc00500ce00e402ac6cb094612b400080c7008b2dfc5af4039800a019c01c80c700aa020c0228fbf077a0d52022c005010600e40338055018e077407880e906aa0ef475280451e9d020e2b3896f23b501160a9804480ab077403387c900aa03a40a983bb008b06f40418598807300e40028067018e09f423c8f93077a03c407483551d3e023c7a44039800a019c49186050436001c0638039008a3e141de80f101d20d5474e8f47011f137c2cc404580ce02e416485fd17f608f434440398f4603a416483ba800f18dc0804005800e001401c822b04823e1201cc007000a3e0c1178fa0800f00e404b80a700021b2c00387471f6100e601c80051f163eac1148fc0800f025c07280a7043e001c01c81470bb6000402285f50782047c36586c11f5e3e9c3b888d31ed20c2c49c404599c63eb43658fde8073029c00082df043e00e449180e11f4100e604b85d501ca029c003821f053201141d7810d1aca00e417c83c1011e149c02f93d08073001c7c78f1f0136359404b8299075e01140f585d5043e054c0b2811f1f4e1fb422f805d011600e42648fad0bea18fc20783d30b7620e437785051182056c7b440398072001c7c7809b21f10436053822c81cb029c00082df1d41029e00280a71d423a741148ea4814f087c0038005012e029c36d86d5029a03942cc82d081cb025c003821f0db6244c0a687590daa00141689459037a023c09a811102a605a2003c00701ca03849368f7a81cb001c07080051f09038600280e11f0608d47ba40e18452088c7bc40a7800a262a041c11100fb04d40b4400f8e160242003c21f01c9001604b800f000a087c03e80a7000e0b143f683b519f9001e1df8083000e0d7c6b9407d8bf6011467e81df04fa555c15c826f08b201f2053c21f012e003c00288d10106038423c4083875e17ec67e85db03be0c0417f83370676020c1e08165215100160028bfb05760b1448a82410c9a3a7c1af8ea8800b00145fd80970bf6087c15d80a729890016360800f012e17ec10f8cfd014e09f4aab82b900fa3e941808004814f1b047c7893906be0cdc7d2400f812e077c10f80a71ace35947bc8fa104763a8467e8061021a051c14c800f0baa01042d28237011e054c1ac4237808204ec045410d814e025c7bc8fa104763a8467e82bb057a3eb43f6885f021a338c00040a7812e17ec05381470baa077c10f823717f6003c1e98cfd04720c0407042399f2608d47bb4237812e029c0a385d5043e17ec0ef82c5298a0efc007833b16520f4a116c2df0001043615e82b910be0aec020852b012e0a7c37440a7843e019c0538097057602fc086803319f904360868237046a3a92002c35d0009025e11680971f523e8412382391d41025e10f8097194908b61218c131f7e08b47c242439f52375c7d04239994a087c11c80978492025a11ccca504721b047c7824306be3e92121c21f008a01840478f8f058a0b1c7a58fad105e20c4458824304930a5403342439f5a3ea42f68fab11fe0dd211cc21f194a039613e8066812f329410f80e504860924022822d1f0a01846b58d6d04721b242e0808b011e03d41e4859f0b5617ac2fe916d1f8604ec09a8d8f0cb2025c72d8f928793087c0728243194a09241168f8500c20114045808f01ea486410e40e581ca32943ac8fbf048208a47568f8900c201141e4821d0116023c09d80f502d20c2c0888fb700520d841378f98879317f410d43758b82181a11ccfc104863f6210dc37507a103861df82c51272038410b83c906c220ea072c64904861f22070c3bf058a086c07083bb06c23d22070c21b077e24e407080e51255038667e80e129c61f22070c23919fa0b1c07083d706c21d2c47c43d79eee3e6c49186c307a31b9c00040e187a2038478e43d186c203843e6421b877e24e47c882c51e9a0394751806119fa086c7db874b1f710f267a68f9f01ca019c1da8e311d450ed60ef821512cd001615d81df076a01840338041014e00a4002808a876b3d347cf80e51d45071e50d8a27071647a451681c7247a0e9e479886d24ed0bf629a82fc801300240d243a58312000202dc16d00b5009e2b892bd075e009a1d1c2f907361cfc0218041040214121cdc2f90e7e4b9c04584870a8a1c2a1cbc5391299081639a820509e237940c7439584ca0b9407d43858ada049c333416f80461d4c0f7816f0dc10dde39e8581104d0da60498189266d002e225800a83a3074406d918e86b305942824357895a01fa1a4c3970181015e08e805686731c2c85e8504827304d409c431b8002062410341c98392008c0f78323063622dc4f6882d29ea1be4385938086671cdc082832d82ee074a192c33300010c7639f848b04b31aac00041fb8cee000207ec11b0e6e05e40638571075e4af419a852704b2274c281872f0e6607e40fd8b950bca0f7407e828100fd0c0e063802c85e70814000427585d20002133c8a7078a) (ReplayFast.packedGroup 6 0x48c774800700021aec1558eec82471d1c778405586be0acc7724007800e048c7768ed50d8a0004115883700aa051c09282bb2bd5049602a8147106e0aec09280551daa001c0918eed0d8a00040778e7f04be031c5bf8354824b01540a38ed5067e20dc1dc82bf1dc9015600381231dda3bac3198ed50d8a00040778e7f106e09f476780551d8617c40928829112a1a5424b8188824b3b5419f82db024a3bbc09ec30d031904962e487710fbe42ca02ac27d1d9e0cfc162813c800f3b5407788371cfe001c1658927052a0b2410d4007850a3b540778e7f106e3ba41288eeb04360154092827d1d9e001c1648ec280ab013402a826903e60c0a142cee91dce108412a42519daa3ba436680011d4a03bc73f82511d6e19dc3328671017e062c74c8323063214bc2f58949084200b477342519daa03bc14a8e7e845b049c737422b8db63bc20ddc33f1d9e048c0cbc2b5027906361b08ede827b0d7c7724123831a3b5409180010d963bac14a8eb7027a115c23582df095e21e4773413d9daa048c00086cb1dd6175409e8ef083231e14778413da8761e1409e418d9daa03bc73f414386be3b3a09eced501de39fc0a182950279050e76a80ef1cfe3bbc19f8eb70ba2050c2ea86cf10be000416f82e1095e12a443c83731dce1dbc04b943a82873b5409eceeb0d960004091c6d51de103467488ecf105e3bb2058c15903a5004606d801080b708ac02d81e1028202c202dc0d1038a016c14240d1827a048c0248011045603442c381dd0dbe025480c85290f0a301a024c0110456050411c84cb01a220b2008c04905d200440a1801d06f1050e0a1813d8316132c02dc1e3077d01260a18011045613dc0bb858300b6062c02484cb032e04f40ee85b50b7256bc167818d05221aa43b6418d8b6a008422a85af21b222aa02dc1430532013c115814124f2016c0d881910fd1016e02d8298828708ac0a0882b00220784142814305d20de20a1c1e1099608ac281850109ee13c43f4804304de15a2008c22b0282050c07c84f70b0600440f1882d08ce0092008c0110456050411c80791059004603c8177045a06ec008818d04560504416401182ee08b40dd81c5045605040a180f90a06140427b84f124f2008c03c812305d2022c2b48d8f03ba0042116c22b03620ea40f083be845708ac128822c845754ec115805d24f2010c3b3834d25cd0946a9d822b24f2010c81c92e70316093412881ca845b49e4116822b2a76010c0f792e6848f12742588bfc847712742588a8a845b08aca9d804324f24b9c0118260845740e4a9d8123022a08b408a8123047640e4a9d8247045509062a3878104824492123d53b048e3104a9d82af0612008c008c0110493301c3a38346802300444a7424783ba0c22121c189036d090629487690a8e2d7436b80510bbe179414083f70bee01f211fc5290126432a11ec4af04a908ee091953b09b608e60f181e106ce08e41af835d206d08e60f181e11b3a0d9a11ac0010faa12c44ea422f9e6203b476e40eb9b4a0d74075422d85d208ae0c68308845325bc28a8280833301442cf8603033202d4094828081eb03d428d828083cb09e414383d483ab008c0f7828d070e1c3c1a284ab06c9029e3e880a6837b25bc39f809c835b1f0491e872c833b1f2c3d941698d22108a0b2c4bb0a8a15240b9802882c314e42a5896482b70b040a3414d92ba4a8c38a41118016112c4438766814f0ba428f81890dda1bac31f86a5081e1d3c42280a70b7503a63ee80e30835038673d80e31d1901f605a80fa80b707bc033404589e21404132404180820d340208083018e00140228b5f09620e92022c1890fa9010605f80c70082011402d825500fa078c2d381dd118a218203ec0930c9e0954063819d24e62e4c6fc405b817e022c19a811b01ea01f432740458082000c0638083017e030c022805b011b024c132405b803600141aa8917000635943608d6700120b940798039011e1d043d38faf0a521dc42f48faa808b030c00c8fa91ace2fec12a8ea10af2019449b8f830fa63eac11f8f78808307bcaf88083017e031c13480810c9e0f6402d88eb1efe3de47bd86cd077a00041978df90e7e1a740228041028d016e1348089010257c404180bf0172031c002800900b600043ea84b1093a21e43f38c7b15020b8439f8fa11f4e0d3c17280f317e60ddc294405b817e57c4134808107b2193c02d885f0d26086a02dcdf9018e051c332804182c20f3c049805b081d00268d681111f62000c07880e901de3ac47a98f290082031c0a68fdd011a002400082950c3e1bac7c080e11392230a0a6cfb101e23ac4002825b28663e0449d8fd703aa174c01f881b10ee04d41f981ad0fa904d625184ad0fcd044613a82d9235a12bc258849d095204444ea87e718f604d447a8fe10d1a1b1c7ee814d050e02e405f8f8102b60adc158825d09f63e345af8afd04461ad49f68c8a82b73ac407382b71ea5053615b83e2826b12bc25484b1235a12740888c7b0e7e0a3c0ff905907c504460d280c70ae20e0c79481ff07c6042c23880ed05523ac47ce805d03d20d7c06e93cb1fa9043600581018e7e4dea072c3c10bf217d496540e1805a0792053c5df04c9025e0a3846b0531023e061870b01f5011642f821b0d26000a004c08d0dda0002001c00500ce031c0018009011e)))) (q (q (ReplayFast.packedGroup 6 0x4940a18097005a033414c828d031a22dc0bc910b0322065e2fd807c832312d40ef83d303221bcc10a86132ab906460ef81290c9e087409f83370d7d0636162800702c2050c15c8097005a00c409284b503be0a34105820f041a0f4c45b894707b204a41b6811d0dea184c2a84161809a011c14c82bb0fd1046608c81df0286001c4a3816105320aec0c683dd00c21fa20c6c007116e077c0c6820d1059063600382990576019c195815f28b905860a180b702c205e60c5804082c3050c0638861000e077c146910b02c2083c2464161828602dc02080c70286442c43084b5016e03340ef8007051a123430085ff0bf601f410d945d10be3474305415b84de025a08cc1df0286001c14683890232056c10783d303be001c45b817700b61cdc0b0804d221606fc37b82a082c30a8c14c8667057615b41e787e882b704642c1838903be050c003828d116e05dc02d89690e6e0e740ad816107a6087425c953f11be12840e54161871217fc10b87b702960e2c1cc865482b705dc39b858303be14ec2a38919023a013405b92730dea161c066916d07a504660ad8217041e04620adc38903be050c003828d028e09141058494828f0fa41f341438bbe176410d4117856a056a054c27b0152045a08ed10b0ccd00f608e856d24be04e401e40d781ae0cb41c240578ada015c0e9879e827b05dc1c2406f92421cdc05881d300de1032092c14708120a62091d2bd10c10466129814a822f098c03340998546177c04c90170515027e003809f051619c415140f58a9a05e408c40d180b6074a05bc04d0605027e02680c704e5026e1a0823304890266016804d0dc10166375837d0001014e00c811707b900f6a8983dc805f1d448af8528800f171404c8007018e19fc2b183810da610140b040078132027c10485e700a608a401781ef007a07741f680c7003a001c02c809b0cae47a4339884d0002195419083070e7e4b3204dc3ed03ba014c0178099013e0824063803d0bce08a400380590ac6213400082df00e6026c36986d708ea1cdc2268317061616ec3aa934b014b05b41e9409b818e179c02980990452158c01781ef075e00f40ee827f051219ac2dd809b1d9a1fa405e836122ba3b4c18583dc8137014c01e808b00be0ce202cc01d109a00042f784dd0ebe05d42a0849d231a1e6c04d8590800f031c00e8563109a00040f781dd00b202dc00391e91546254424e8a5f151e026e8a380a4800f07bc1d781dd00e60d4c003808b25ce1c2c1988289013502de426800105c22adc51f812d1c360d3c0a59147093a2da4052c69700150166426800105c2031c00e856303de0dc405280d1016e01641e140d1947219e455840b790ce4614308886506e21d7c063855d0ef2194436984750e6e111408185330986143450b40a586e2213400082e1018e00742c281ef03ba02948f480d11fb62a5c2ae80b681a30dc43af81c7145a451c1c791df09ce1a342778a22816f031c7ed951902ea06a41c684d914c20f0c4458026814b01cc1a9837f000e0a1c973829d01c60f8204fc5e700a60a0439085e700a60a046d6809983de031c04c80670132014c2f383f7005e031c1d7803d03ba074c95e817705021cdc18b805b036600fc3d785ba8133014c2f383f7005e031c1d7803d03ba0a2404c81d3128e4af40bb82810e6e0c5c02d81b3007e026e17385ba8133031c1448426807f1d540e18504805f014c0ee8571005e00fc03f8055818e046c1ee403f8bce014c4258280805f179c02980f5023651cc07e4007867e001c01b82771d9e0d8476f8007006e0a1c73f82891dd609dc7678637007e3bbc19f87710136073c77385c9005e197422b8b930616395a017c007006e0a2477582771d9e0a1c73f809b005d00d60038037050e39fc1448eeb04ee3b3c31b803f1dde0cfc3b8809b039e3b9c2e486b906c242cc76f88bf06161fc474c8035016e115c4644037800e0ba400080371dd6015435e8eec80ab001c0f9833f000e0aac0a14037867e00fc7778eb70ba2001c13d828f1d9e39fc01b81ed1026210402a819701a10156003827b1d9e3adc01f8eef0ba20a3c73f803703da204c420809b000e0adc136863b1dd900fe01f8ecf000e09e40528eeb1cfe118401f8ecf000e09dc75b805510361fc413c8e7f006e02dc04c82a91d21015601f8ecf000e09dc75b82791cfe00dc0528eeb0b9a07b201fc0a51dd609ac31b81231d6e173401f8055106220d487e87e510de3a6486b84570cb655343638eed03763ba202ac0a51dd6027c748833f00aa001a01fc0a51dd63b9c22e81231d6e3b9c01f80a51dd618dc2cd86b91de21d1c7748eb7000e000435d8eed05620adc76183471b9a3a42091c13d067d02960038289000e029413d8ece814b001c75b828f1cfe049477486dd014a18fc77680010136132441987f109520eda052c0070dba3adc1478e7f013609ac2ee812303761a0477684570149049675b8007051e39fc01b85dd0246171c0f680071d6e0a3c73f809b04d6204c40d88410fe20edc22b8ef10dbe1a04318826c82470644003833f024609dc09e8ece82473bac0918ee91d6e049476783d5031a1aec7768007032e0cfa0f9c2b51dc906360918ee90b821dbc85988bb050a43f486b886f1d3104967758ef11d6e001c13c8e7f006e049435c86d91dda1184319859a824b) (q (ReplayFast.packedGroup 6 0x40c3e08513029d012e00882e9000212bc01884df093a008c16c804b00762abc51b8679033a2da2025c01104f20a9c13d827103c20ba400084af00621274254803305b2012c57c8a2302e21b4c36b807306a61cdc2318103160e0e3c30e404b895e0e34195811f0d6e038c7aa8f63046247fa019c01105d2000401182af055a12bc018804b0066019c71884df0099019e0198011055e0ba400084af00620a940ef803f042a01ac26f837901760de4063840d014100ce0258011055e0ba400084af00620a94156803f0046019c035821503be0f6401980bb01720e14430406b80220a9401f80070bbe025405c803280cf517400084af03be01b410e8017009a01544b785d901f501560268001095e08a407d91e90e02020c8e384950e8e0cac063818b22cd013600084b1093a0de43948247018e0e2c195404b80220abc1748001095e00c40ef803f0046167c10c804d28ba012a026c94709be01541bc404b8126065a01fc04b007e0144026801105d200041cb84af0952127425881c30406121463d404b800e0044174803f00a200042b384af03ea012c44f403f80220ba400080ff00220ba400084af0022008c1748001007e019c39f803a80cf011c04980fa807f014402684af0952080c10980ab007e1cfc1cb8484807f12c424e84a9119a31ec00e84df15f242ec53e4011800e0044007803f008e0584452403f875e001c0078011123e003c10d807702860fdc008821f000e077c030803f0b56085c03393db00d60a640ed864e80d7087c1fb806700c24f6c0ef806a807f050c008821f07ee01dc003828d03be16ec03d806107a6087425c8505007e056c25b407b8a0213cc19c4077801e004400382ca80d7217c32c80f90141019e00384bb096a1964092403f8286218401680cd000e0a340ef83d30972003c008821f09fa1404281806b2aba03ec19e8237027e0a64411852a801f01dc0a18007051a00fc23b800f096a12e414080a4801f001c008814300ee00fc048800f12ae1d1c673828d08ee16ec04b826f00ce0a04afc819300f5019e0a18077007e11dc003828d001e0044033809112ae1d1c0b68189041205742948129028d003e0a1801100ee00fc0488007051a11dc2dd809704de0fdc10f811f286a12d404c83d31cc6003c38582210bed02662d5888f07810246003828d08ee025c13783f7043e17ec15d83d300f6018408f943500520244089870d242901ee06387e8807f01dc0a183f70022001c146943310c200b425a816d00f6077c2dd83d30e1a077c10f8007198600fc45b890480f701dc0a1802d0312218425a943307ee019c008800719ce255c3a28747049200fcafc80f909de0de203bc011000e011c02881610096255a033c143000e0a3403392bf00ee013402882a300f6080c053868080f701ec04c8561051501ee28f804b218101de28f8007051a050c008821f00ce16ec8f4857d00ee00b41408097109a47c486084b504de0f043a385f7120a161c25b922500f605648ae93dc80ef4afc003828d0286019c0b680a707a601dc43086e10d161c3403440778386147c003828d0286004410f80670b7615f40b683d3097214140538001023e47a404b826f0ad2241425b8077076612543628ff880f70b54168826f096e0eca034c18b2449019e0f181e1118a0492029c3e90c06051a008c05300b2001c14681430232064441f82cf04de014c10d885f00d213d4008826b05aa019c14d8677045a01ec0498519051501ee003828d0b76032417e831922ba0bec050804704c601ec12292bd044e027c0ba81ab00fa20241b1885926860612034c5bb09ea16040a389cf1afe066448c406784360b5441f8143257a02f4033800d00ba01a414083f701f5019e03380eb016e04f433f828b036e037209ec0010d0203fe257820281d7011c973815f014102f6131804700ba0f3c14081e92596037205bc94703f9014e003828d0286064441f8053018e499405b816d02f21f3c1e940a1928e0f72029c01102320644167826f05aa20fc0a18007051a028405e81c301d615b41098053005216ec03284b521ce45742a1805681d7070c0a18007054603ac0288e6f2596037403285bb02da0c441d78a6881d7050c05082fd04020e5c24280dd0b76457205ec0070546050c05e828b0cee03562578000817b050c08c819105aa0b3c1378011099e028627681f5017a131c0508104817b0a2c14092cb1001028628a851b03a5004608c8191059e09bc16a883f0286001c146858301b6004406a817710e61cdc1ce81b1014202f40fa80b7027a0a2a05ec7370286086c42f86670ada0a2c04940a18e6e050c00380ff10c20a2c0268047054602f433382010ae61a04075826301420dc41aa40eb817a001c15193d103861b6c2c785050df203aa07fc4b50ada4424333885f0c9e105c07f821a8323046495e8129800e04941378143051a0644094804d018e21820c8c007024a07840a18047286a251c1408861043613d407980c7111219dc0c8857d035316ec38581fc8323086c023814300b216ec29481a10b021e94234418d8b762bea094c00705460a6408ec85f057e1fa207fc0ff27a214ba08cc143000e058408c82b9031a5164003828d0572025c0b0802d024a033425a829903be22dc4a383d90252193c08e83190a5e03fc1d7916c831b001c0b081190572) (ReplayFast.packedGroup 6 0x30c12b801100aa1ea40534037895e0002005c00b2566175401b40dd8046003a067c1770706033c39b40c1818e003c06c80c10002471c258849d095e0abc06e83a1004604045b240dd84ba017408f80490116010c3fb40c1800212bc24e84b1238e03340058729052e3272007c00f238e03040078001018e037417082df096203c407786c512863a147a1825b12d50376257822f023e012400487f7019e074a060c00f018e34340778424815b15f42c08066801f03042ea8571018e00840f585bb001e0a64003853d1b0e00ec5ae84710fee0dbc925853f0e9a03743f480cf03b1003e06f8571018e02b4238800f05861fa206fc571018e02b42388001095e047a056c0010182175406381eb004216ec2a2853f0a96113c22581ff072e02b43a680dd80ae20b2056c0c7019a1fa408e82c3019e02b42c481d8800309d4063800081b326dc01e40d58a9a1b8c147847081a7001c0be40cf836a016a066c67f019a07943c5803d012a0aac00840cd8cfe03060638032806f1ae40724001806e000202ac6b900a900be35c802e806b00d400040bd83ae000205dc369000102e61028000816f03dc00040b384860002056c6b9015902c635c8234815f1ae40b740a78d72055a052c6b90165028e06f800081430fc4000409f8262000204cc3050001025e16e80008123142c000408590ea000203fc18f000101f63e2800080f7163c0004015802a000203bd2e5000101be332800080db1efc000406b8c520002034c6710001019e35c852880cb0dc41944057803616ec3854053889e05ec0b9404b81ba076400d85ba809315c403f8085066a0d2201fc943020e198201ec00712e500ee29b854508e100ce0198472806f210c33b8033800e0a8a018c4b90e8e05b460383d2804b006c023818d050100862b880c70cd60b9a008c00700220b6401182e9007e00cc01882b3055200ac2be802d01aa25bc0b8810d09be21cc06392e7012a19ac01b807d01f6140427f84f3018603740108025028e179437d834b092a00ea01bc01105d200fc01882b3055200ac01680d5000e031c04a84df10e6158c127896f0afa070c0638171000e1d1c3a2816d180e179425c804b0a0a028445793dc805b00ac0088031055200fc0038037005a09cc2ef85e30d1601a404a4037805615f4008803105520acc01f82e90046001c4b780370ace137c439889f25ce012407d809d096a012c06e80a3007a0252025c74522b900f625a817b015e00f2024c4f301860374051817b015e02542a891230f021feca6f403d8aa21e047fd4037802200c439f84850a9a00ac4b7853923b6227c06c803f0046137c04580fb037a0e14015818b0e8e4892015c011006200fc1748001000e12bc01585a70bc605c41bc8df90d2d00ae00882e9000212bc25484b1006200fc015803706f208d443087e701a6036c39f80f5019a015c1ca828f19120dc448e4037805600441748001095e1274258803105520acc019803f0046001c10480c707aa0254232866b033e2d944f284f5006e014c294806b04662c140679522806f251c003850109f2030c0f483d9014208cc1208550805700f400882e9000212bc0fa811f00620aa4159803f000e251c01b810b001202b44e783d5125a00ac430828f01ad00de01e801100620acc154803f05d200dc025804901b606bc39b8378809708e400084af03ea047c0e9804b07b20604032816a8097074c11c8947009602c42b28666806f00f400882e9000212bc08f803105520acc01f8007015a0f5401b404b800212bc0fa811f214900f600882e9000212bc0e1811f0962127401882a9056600cc01180070a76151c2a5854f090a0de45b2836f0e6e0f5402d80b1047e0e8201bc7470e9a376460395f9007a0342018c067006e012c019803f00220ba40008023000e12bc254849d096200c408f81e90e522c1463d8b6513ca08240638c9300d6160485d823b00fe1cc406081650c061072035c2e9000212c424e8729095231ec64f86f1034e091c11d8dbb243e0f542944067806e012c01f801105d2000401182d900ce12bc24e84b100621ca45b293192a7608ec1c483b10bae327a033c05f026e022a01bc03700ce17640258033007e00441748001000e12bc254849d096200c40e189e518f6251c06384750da60254227839700de0a9c02d4037809600cc00882e90002008c003828f095e1274258803116ca00dc03580ed1e1a0894787406b9d123a2c1118e90806f038c07383cd006d019e025803300220ba4011800700ce09ec00084af09521274258803116ca31ec394868307aa0dc464e4067809600cc00882e90002008c00381e700ce12740ca4067807e122c244803129de13b420c845304e600b42d385e307b5012e019801105d2000401182d9095e00c426f804b05ae0e24438803a809b1e543cc88cd0f361f0439682091b8a14343ec403b8002009e257896f093a12a4003803b0f2a23343cd9031018e08241ea880910221f64359861111e614348f4855d004e06b201dc49d0952013401d8aaf146e0f5433c8b68809b013453e8a2307aa2a3c8cf91e9152101360398353078a2194878917523d22c1c3b08266809700441538873002209e4153827b04e2078426f82e9000212bc018849d0952008c02587950f3223343cd817104121b4c36b8073025a1f6439b84630a1a))) (q (ReplayFast.packedGroup 6 0x52434d8df90ece193c049801d054601bc0cd403d85e6024c036806b0016052406281ef005a028a001c3710052002c13a81490046009c0e980030d8100c604c81d2805301ac06295f1016d009e39a8098804b000418a401985b60192005c0270062010c01282f90016022c023800f0079002e00092bd0062010c01282f9012600a4013800b0b06003400c801b02820174a9d838900921cec1d1868d0e4e1e744789203094e1c0a024c025007a009a021c00b00864c642938335021e059a021c027095a009c059803d8002129c24d8a7c80670e9412a4031864a00c40058007818a07ac03581ef03aa0984003805a80630004018806b257a00cc939804500d6002c0bb803d037242dc13a82c503de098201ec18b0e3a0752019c0310016024c6038583039100c6035800b167a00b606280bf03de007a015c06d266900a60058b3d0002002c014807d150d00a625380278016008c012802700fa2a72013c001004600940138a5b1502005454d855f0b7e24340058275005628ec01491a1088e1bfc32881f100d609d42c181c903de007c049402b804a008c00a8a9b0b7e009c52d8d8b11e621b41c981870685009e0128023002a002c04f8a9d0b7e009c13a95f314760b6c2df818711ad009e1d5800a804b2cf4005402184ea0012005c0270016008400092bd0f1e0cd4050811b0062008c0128b0900560b6c0ea8ab28057008c0508b15000200c41c7837104ea38b459686ff0d1a00b4498402580020dc495e878f004600cc6458cab092609d40ea8c9f16ee009401582db039900ce1b88d212b1623742bd40218046008400a8b12804300040508031004605d400a8c89196e4af46cd91330ec232a46068577193a128c010400b804e028400080270066002c01892bd094e0c4c0554033894e4af4000800b00664e24055403380020054648400b8002028495e800b006600f425380ab1606518c569403d8016028424a4033800200542538b0080170cd4293811b075e04ec39a839f228e0d5c13a864f040224642828c81001612b405a4031804600c427280a100664d6424880230142126400a86a1265e23c48be93288077046c9e98139020900ce000802300621f9c0198021006f124c39440338002008c09a40218a4e0082018c0010062129c42b4031894e000400a80a1005e4e1c492402f800215642ab868e804f000401180271502124c2518a8b005700940074029804600540c340278002129c256849b074a024c53e8207004b008c12c802a8047159c03b4021800204ec39f857f074a003c0db87352312011c3318796803f00c4134401d80d20422007c0930635002e0f58084800f0ae41268096800300a426f8001095e003c063801d0052001c3fb804f08e619f45ae8563007614f49258d8701a600f40ee80210afa002c169896f04aa01142dd8057009600bc126801f05ea0b32007c029004215f4063802303c2009c01b8011008e25ac15580330cfa08a42dd81a10e6e00940f48043001e05947024043806e009400e8029004e011c063802300220aac019867d0452078401080010b7625ac08882bd00b215f4005845700be023c04084b91bb612746aa8495009a0b846f54025805200dc0138047018e008c00882ab006619f401080250ecd00de01480c70ac6009c3fb8043004611cc33e803b04de0784010857d006e25bc0d440378016008c063847304f6009c3fb804305f200c63b3820d04c1009e01180010016009c008823c804f031c4b582ab0fd1008e00080c70016025414c867d095e008c12a8059006e0cac0288030804700a400084af12de043401182d9003a00842be802f0022016402382b10116006c02b805f0972376c0138d55092900be01480210afa031c01d80550fed00a600e80c7005215c402481d3005e07fc238800712d60f8a024c001018e014c003801112d6018c15580490fd1018e014805300b208e4063801d0022001c4b5800b012a0a6433e80230562068c04d80c700020126257804880b3004400380c7056a0b0414c40538ae20004063800b047a1fdc238815f03fd00a600080cd00ce00a402983ad01fa00be008801d018e074c2b881ff08e100a6066800100ce1cc4056801d018e002c02c802f03a615c419981ff06de34142388549000e25ac0148031065602a4028c35f10aa0382014c051000e031c005802900461a1a02cc0c700222d743db402f8002033403383350d621ab4005840f005d00760318011000e016406380cd0706084400e80a700a607ec08b406380b2031c066847303f6092c03383b100b61fda02cc0c700b2034c003803d019e1fdc686830b01de0a4a02cc0c70706033c108801d00f205dc05383330182010c02c82ef056a0a6202cc00b0056016401182f90116018c04640c1818e002c5d38275056a00ac11e402985f203cc442401f803e379401440a7818e034419940538f52019a01bc2b70021003e0b4802880170004066800f018202b406380210016097401b8053023e012401d84730fee175402ac04300ae022a029c25d018e15c417c87471b6e50d406a87f702be0dba01bc1530a4e0be2018c16301d1002e01080cd00020304056800f006e1d340a8803100160adc067819f0022361c025400b8182000406380dd001e00dc3a38c07004205b40a883d30e9a03642b8805300160c8c34d882d05da) (q (ReplayFast.packedGroup 6 0xc1c26b87fd0d1a053c0bf8103072d003e0018001095e1cfc4b784df0afa003a008c001000612a448188471b8a143417b400d8002000c257849d0952002c466873f000e00140e28857124a159c4b7857d00120d340db8265010e00346cd88468017000c000800709be00140e284a905c2002c5438c910cf22c0a005c00300020b8400384df000a0714254800b1442467c542400f817e194c1cd90e7013900360008735001e4622005c00300020b840038567095e25bc00281c50afa002424e84a900162c0457c82eb0e7e2b4c39a800d155a0d340db82652312021c007d0d7002605141c8400d80060b843ae835300e60e3c133400b8006000417080070952069c005867916c5002e0018007095e25bc002800b0316000c00082e124aa12bc25481ef001a19e45fb400d800600041a691890e6a029486b830f04aa01145e9400b8002000c25782e124aa001c00280090952002c8cf80af17ed002e0018001095e0d344b782e124aa00142be849d095202fc0c181f7001616a4006873f0186259c5f7400d8002000c257826510c20fac008400b800202fc005850109e61cfc05a80c3082e128437d83d28017000409182648013000c00085a703ba07842da9145012a062c38e4007a57e000c00080b106d615cc00284af000e000439f871b012624d490383950c2a05fa003c00300024af4257836b0e7e15fc05885730e36024c1ca834d0e8a05b40a8869b064e027425c860b073500160018001096212bc254800901060dac05887e70e7e00143c380670b7a024c57e803b072a2a041a681a716bd0016ae78003000212a425884af01061f9c17080b106d61d2464490190d6a2bf433c84ef23de2a02001c0010046002c0a48003001e074c00280d7026a09d402040058002003c001800510ae129c0034005800e002c288800d2926225c87881490046003c0e980030f6a05d4240875f0712523c3a480c9019600140a687d9228e096413a852a800b001437f8007001a15640058511292622648c287730aea041c43185cb0c6a116c1ad400f800200540078007000600f42538924802b003c95e80270016001c2888003002a00bc950889723a2001437f923d127e1c5445a810303a9003e0078017004e052a00bc0010006008c00780050dfe240c00b803f0cc20fbc04983a5003200ac32a40198016001c0018511002a00bc095400f8002002c00385110006005401792a1113648acaea8027094e211a006c001000e000c00a84a70d1d001e00280030046006c0008007000a12f49398019001a000c01187e70016052405e800f005a0be2009c0012bdd001e0008019001a001400b871f000e4e2c0074007802600340058149000e0be2009c0050006008c009801b8e421c1a00cc0010006008c01b87e6802f1c8400240138002000c01187e70ab6003403880050dfe002c0a481d309ca041409695d8801b001439080010006008c38387e7000a1c7c1928943017a004c00b88610019005e00580731e0a07e41e340138016000c0118325128601cc00281490e8200d41a88491002600c43a440138002001438f88610066000400b400d8002000c01187e7000a002c192894300e602f4387871f12823bfc1f78283016a01ec0484005800a009c00940058002004c005800d0006008c00d894300e6006438387e70292074c00282f91235004e00680030046004c00e84988027006c005814900da004c17c80010006008c00680190e0e1f9c1f7800b0036250c03980150d4220f4034828b1dfd0076011800d0006124400d89430016006417887068037000c011800d1282002c0a481ef018a01ac192869b003e020400e4019824e57e2006c001001a005e01180030269003600680138e6201b404983a50e9d003600585110006005401792a1112e0014000800300460cbc253831d124a211c06d8b2f10ad001604983a52311000e00a92bd0002002c0a48023002e074c00985111b8e4a8444b90f10006003413a800522ea2ada006c0290019005e013800d80260034001802480270034001800b0292008c6068013013e02e403680bb03a60c7a009c003004600346068cb70002008c644800b00522dd40d38b132a7e124c64e400d8006008c0068017002632da00bc023140a002c0a4827500fa074c03f800516e9004e005800300460034654850d140a0e4c090804316e90036000800b025e0d3c2888dc72542226c915815500e20c94000800b000604bc25685111b8e4a8444d922b201e00345b783cb16f90036000809300460bcc01c40038006002caa3800d06e201b400581490046069403e81d2801b000c006800b025e0d3c01183710ebe277c8dd886916ee32ac915850d02aa01c4192400d801604bc1a7802300e60b6c03a82eb002632ac286838b0eed000e001804902960034009c27500da0062006c0030092003400581490046006c00989910116005a006c14b001a0b6c005807306a6008c00b8c0f00421d741334017800212b40598f6a801b00040a5800b02920be4006808b008e003c00b8f6b0043008c1c78c0e802f0b6c00583530046012a006c00b0292008c006801700ba01340e98020809b0b6c005835300461c041c4804b878a175c4358db3181d012603580c52be2010e021811503a9010e03580c503de0c94af8826100c20074387864f05460d9403d401d8016) (ReplayFast.packedGroup 3 0x3000212a4258800b09be1f9c170800917e600140e08afd02660dac003898d12fa3222005c0030002001c002800b23d2001a005c36b2032074a004c00723d2001c0008003095e0dac35a94910a9605fa003c003000212c4254800700121e1c0338c890006000425484b10fce0b841b584af0126002c1a69281036e2fcc04482eb1501002e0008003095212c43f38b5f00162fcc6c58393074d002e0008003095212c4257836b0e7e002c0e88afc8017000400184a9096227f43f34009800600040028007001212bc24e84a9038a137c005862f119a249442b868f025a0034481807300221cd40078e4b1a42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39326 : (runProg 6 (evenMask 217) (s39326,get4 s39326 0) p39326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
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
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h87 h90 h92 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R Z7448 u92 92),(R u1 Z3 1)⟩,⟨(R Z957 u23 23),Z4694,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1778,Z5691,Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R Z6492 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3668,(R Z7775 u64 64),Z177⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨Z2008,Z5824,Z2008,Z2008⟩,⟨Z2781,Z6722,Z2781,Z2781⟩⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,⟨(R u90 Z1284 90),Z5290,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2239 107),Z6068,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,Z6874,Z2952,Z2952⟩⟩,⟨⟨(R u78 Z698 78),(R Z4364 u22 22),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5445 u22 22),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6300,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3186,(R (R Z7306 u16 16) u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R (R Z7530 u64 64) u92 92),(R u65 Z29 65)⟩,⟨Z990,Z4929,Z990,Z990⟩,⟨(R u40 Z1849 40),Z5759,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u124 Z2668 124),(R Z6556 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1146,Z5053,Z1146,Z1146⟩,⟨(R u40 Z2061 40),Z5848,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2818,(R Z6767 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u90 Z501 90),Z4208,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1358 90),(R Z5318 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2275 107),Z6120,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (R Z6922 u16 16) u92 92),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u78 Z722 78),Z4564,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1604,(R Z5474 u22 22),Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3238,(R (R Z7333 u16 16) u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7611 u64 64),(R u65 Z62 65)⟩,⟨Z1006,(R Z4954 u22 22),Z1006,Z1006⟩,⟨(R Z1888 u104 104),Z5778,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2712 113),(R Z6597 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3817,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1189 87),(R Z5214 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2176,(R Z5968 u16 16),Z2176,Z2176⟩,⟨(R u40 Z2846 40),Z6794,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u107 Z556 107),Z4265,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1407 u92 92),Z5362,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3079 124),(R Z7015 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4608,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5494 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3296 124),(R (R Z7358 u16 16) u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,Z7679,(R u65 Z117 65)⟩,⟨(R Z1037 u92 92),Z5001,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u40 Z1959 40),Z5800,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2762,Z6682,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z356 8),Z3875,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1221 8),Z5269,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2221 43),Z6024,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2884,(R Z6838 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z606,(R Z4323 u22 22),Z606,Z606⟩,⟨(R u29 Z1471 29),Z5393,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R Z6242 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7144 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5670,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z6452,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R (R Z7394 u16 16) u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z7457,(R u1 Z12 1)⟩,⟨(R Z962 u23 23),Z4706,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1782,Z5696,Z1782,Z1782⟩,⟨(R Z2650 u60 60),Z6506,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z187,Z3713,Z7787,Z187⟩,⟨Z1134,Z5036,Z1134,Z1134⟩,⟨(R Z2046 u104 104),Z5830,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2785,Z6733,Z2785,Z2785⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4096,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1340 90),Z5298,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2243 43),Z6076,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z6883 u64 64),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z703 78),Z4484,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1572,(R Z5450 u22 22),Z1572,Z1572⟩,⟨Z2480,Z6316,Z2480,Z2480⟩,⟨Z3205,(R Z7315 u16 16),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R Z7545 u64 64),(R u65 Z34 65)⟩,⟨Z994,Z4933,Z994,Z994⟩,⟨Z1861,Z5763,Z1861,Z1861⟩,⟨(R u124 Z2672 124),(R (R Z6568 u64 64) u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1177 87),Z5198,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z5855,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u87 Z2822 87),(R Z6771 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u90 Z505 90),Z4224,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1362,(R Z5322 u22 22),Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z6132 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R (R Z6931 u16 16) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4574,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R Z5479 u22 22),Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3246,(R Z7338 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7647 u92 92),(R u65 Z66 65)⟩,⟨Z1012,(R Z4959 u22 22),Z1012,Z1012⟩,⟨Z1913,Z5784,Z1913,Z1913⟩,⟨(R u113 Z2719 113),Z6604,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨(R u87 Z1193 87),(R Z5218 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2201,Z5980,Z2201,Z2201⟩,⟨Z2853,Z6803,Z2853,Z2853⟩⟩,⟨⟨Z565,Z4284,Z565,Z565⟩,⟨(R Z1411 u92 92),Z5376,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),Z6188,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3090 124),(R Z7055 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z810,Z4620,Z810,Z810⟩,⟨Z1659,(R Z5499 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z6424,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3301 124),(R Z7363 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7701,(R u65 Z127 65)⟩,⟨(R Z1041 u92 92),Z5015,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1986,Z5805,Z1986,Z1986⟩,⟨Z2769,Z6694,Z2769,Z2769⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3880,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u87 Z1231 87),Z5275,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2226 107),(R Z6040 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u104 104),(R Z6843 u92 92),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4338 u22 22),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u29 Z1489 29),Z5401,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2360 109),(R Z6252 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3143 109),(R Z7176 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4656,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5676,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,Z6460,Z2574,Z2574⟩,⟨Z3351,Z7402,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R Z7482 u64 64),(R u65 Z21 65)⟩,⟨Z970,Z4718,Z970,Z970⟩,⟨(R u107 Z1815 107),Z5703,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u60 60),(R Z6532 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z191,Z3733,Z7792,Z191⟩,⟨Z1138,Z5041,Z1138,Z1138⟩,⟨(R u40 Z2052 40),Z5837,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2795,(R Z6738 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u90 Z488 90),Z4106,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1350 90),Z5303,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2249 43),Z6094,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2978,Z6888,Z2978,Z2978⟩⟩,⟨⟨(R u78 Z712 78),Z4494,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1578,(R Z5465 u22 22),Z1578,Z1578⟩,⟨(R Z2485 u104 104),Z6336,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3209,(R Z7321 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7568 u92 92),(R u1 Z38 1)⟩,⟨Z998,Z4940,Z998,Z998⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨Z2681,Z6576,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1181 87),Z5202,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z5862,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R u87 Z2831 87),(R (R Z6778 u16 16) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4236,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1382,Z5353,Z1382,Z1382⟩,⟨(R u45 Z2311 45),Z6142,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6981 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z755,Z4594,Z755,Z755⟩,⟨(R u87 Z1618 87),(R Z5484 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,(R (R Z7342 u16 16) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3583,Z7655,(R u65 Z70 65)⟩,⟨Z1021,(R Z4964 u22 22),Z1021,Z1021⟩,⟨(R u109 Z1930 109),Z5790,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z6624,Z2734,Z2734⟩⟩,⟨⟨Z341,Z3845,Z341,Z341⟩,⟨(R u87 Z1197 87),Z5249,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2205,(R Z5992 u92 92),Z2205,Z2205⟩,⟨Z2868,Z6809,Z2868,Z2868⟩⟩,⟨⟨(R Z588 u16 16),Z4296,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,Z5381,Z1421,Z1421⟩,⟨(R u109 Z2328 109),Z6208,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7059 u16 16),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u78 Z819 78),Z4627,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1671,(R Z5505 u22 22),Z1671,Z1671⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u124 Z3307 124),(R Z7368 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7734 u92 92),Z141⟩,⟨(R u87 Z1072 87),Z5020,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1991 u104 104),Z5810,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2773,(R Z6712 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3885,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1238,Z5280,Z1238,Z1238⟩,⟨(R u107 Z2230 107),Z6052,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,(R Z4348 u22 22),Z618,Z618⟩,⟨(R u29 Z1523 29),Z5407,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6260 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,Z7261,Z3176,Z3176⟩⟩,⟨⟨Z921,Z4668,Z921,Z921⟩,⟨Z1748,Z5681,Z1748,Z1748⟩,⟨(R u49 Z2588 49),Z6468,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3378,(R Z7413 u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7507,(R u65 Z25 65)⟩,⟨(R u87 Z981 87),(R Z4922 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1828 107),Z5754,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2663 124),(R Z6542 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7843,(R u1 Z195 1)⟩,⟨Z1142,Z5047,Z1142,Z1142⟩,⟨(R u40 Z2057 40),Z5842,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨(R Z2812 u23 23),(R Z6754 u92 92),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z496 78),Z4192,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5309,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6108 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2984 124),Z6893,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u78 Z718 78),Z4508,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u29 Z1585 29),(R Z5469 u22 22),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2495 49),Z6350,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3234 u64 64),(R Z7327 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R Z7592 u92 92),(R u1 Z42 1)⟩,⟨Z1002,Z4946,Z1002,Z1002⟩,⟨(R Z1884 u104 104),Z5773,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2693 49),Z6588,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3811,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1185 87),Z5207,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5871,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z6784,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),Z4250,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1398,Z5357,Z1398,Z1398⟩,⟨(R u109 Z2315 109),Z6160,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R Z7008 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z773,Z4599,Z773,Z773⟩,⟨Z1627,(R Z5489 u22 22),Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3291 124),(R Z7350 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7663,(R u1 Z100 1)⟩,⟨Z1028,Z4996,Z1028,Z1028⟩,⟨(R u40 Z1944 40),Z5795,(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨(R Z2756 u22 22),Z6646,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),Z3866,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1201,Z5254,Z1201,Z1201⟩,⟨(R u43 Z2214 43),Z6012,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2875,Z6821,Z2875,Z2875⟩⟩,⟨⟨Z592,Z4308,Z592,Z592⟩,⟨(R (R Z1437 u26 26) u60 60),Z5388,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 Z2332 45),Z6226,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7109,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4636,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1675,Z5665,Z1675,Z1675⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,(R Z7388 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R (R Z7753 u64 64) u92 92),Z161⟩,⟨Z1124,Z5027,Z1124,Z1124⟩,⟨(R Z1995 u104 104),Z5817,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2777,Z6717,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u72 72),Z5285,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2235 107),Z6060,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R Z6855 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4354 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1558 90),Z5413,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6288 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3182 u64 64),(R Z7295 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4680,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1768,Z5686,Z1768,Z1768⟩,⟨(R u113 Z2604 113),Z6484,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3417,Z7426,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R Z7450 u92 92),(R u1 Z4 1)⟩,⟨(R Z958 u23 23),Z4696,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1779,Z5692,Z1779,Z1779⟩,⟨Z2626,(R Z6494 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z181,Z3707,Z7777,Z181⟩,⟨Z1131,Z5032,Z1131,Z1131⟩,⟨Z2038,Z5826,Z2038,Z2038⟩,⟨Z2782,Z6723,Z2782,Z2782⟩⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,⟨(R Z1306 u93 93),Z5291,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2240 107),Z6070,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2963,Z6875,Z2963,Z2963⟩⟩,⟨⟨(R u78 Z699 78),Z4474,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u90 Z1563 90),(R Z5447 u22 22),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6304,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3188,(R Z7308 u16 16),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z7534,(R u65 Z30 65)⟩,⟨Z991,Z4930,Z991,Z991⟩,⟨(R u40 Z1850 40),Z5760,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u124 Z2669 124),(R Z6562 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z5056,Z1147,Z1147⟩,⟨(R u40 (R u8 Z2062 8) 40),Z5849,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨Z2819,(R Z6768 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4216,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5319 u22 22),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6122,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u90 Z2990 90),(R Z6923 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z723 78),Z4568,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1605,(R Z5475 u22 22),Z1605,Z1605⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3239,(R Z7334 u16 16),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R Z7642 u64 64),(R u65 Z63 65)⟩,⟨Z1007,(R Z4956 u22 22),Z1007,Z1007⟩,⟨(R Z1889 u104 104),Z5779,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6598 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3818,Z292,Z292⟩,⟨(R u87 Z1190 87),(R Z5215 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2177,Z5972,Z2177,Z2177⟩,⟨Z2847,(R Z6796 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z557 107),Z4266,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1408 u92 92),Z5373,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z6182,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3080 124),(R Z7035 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 Z806 78),Z4614,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5495 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3297 124),(R (R Z7359 u16 16) u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7681 u64 64),(R u65 Z118 65)⟩,⟨Z1038,Z5012,Z1038,Z1038⟩,⟨Z1962,Z5801,Z1962,Z1962⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3876,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5270,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2222 43),(R Z6028 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u104 104),(R Z6839 u92 92),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z609,(R Z4324 u22 22),Z609,Z609⟩,⟨(R u29 Z1472 29),Z5395,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R Z6244 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),Z7147,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4653,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5671,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6454 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3326,(R (R Z7396 u16 16) u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7460 u64 64),(R u1 Z18 1)⟩,⟨(R u87 Z967 87),Z4708,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1784,Z5698,Z1784,Z1784⟩,⟨Z2651,Z6508,Z2651,Z2651⟩⟩,⟨⟨(R Z188 u72 72),Z3715,Z7788,(R Z188 u72 72)⟩,⟨Z1135,Z5037,Z1135,Z1135⟩,⟨(R Z2047 u104 104),Z5831,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2786,Z6734,Z2786,Z2786⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4100,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),Z5299,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2244 43),Z6084,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2973 124),(R Z6885 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 Z708 78),Z4488,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u29 Z1573 29),(R Z5452 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R Z2482 u104 104),Z6320,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3206,(R Z7316 u16 16),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z7557,Z35⟩,⟨Z995,Z4935,Z995,Z995⟩,⟨Z1866,Z5764,Z1866,Z1866⟩,⟨Z2673,Z6570,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1178 87),Z5199,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u40 Z2066 40),Z5856,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u87 Z2823 87),(R Z6772 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z512,Z4228,Z512,Z512⟩,⟨Z1365,(R Z5323 u22 22),Z1365,Z1365⟩,⟨(R u45 Z2301 45),Z6134,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),(R Z6972 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1615 87),(R Z5480 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3252,(R Z7339 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z7648 u92 92),(R u65 Z67 65)⟩,⟨Z1016,(R Z4960 u22 22),Z1016,Z1016⟩,⟨(R u109 Z1918 109),Z5785,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),Z6612,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3825,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1194 87),(R Z5220 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2202,Z5982,Z2202,Z2202⟩,⟨(R u40 Z2856 40),(R Z6805 u64 64),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z579,Z4288,Z579,Z579⟩,⟨Z1412,Z5377,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6196 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3092 124),(R Z7056 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z813,Z4624,Z813,Z813⟩,⟨Z1660,(R Z5501 u22 22),Z1660,Z1660⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3302 124),(R Z7365 u16 16),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z7704 u64 64),(R u65 Z128 65)⟩,⟨Z1042,Z5016,Z1042,Z1042⟩,⟨Z1988,Z5806,Z1988,Z1988⟩,⟨Z2770,Z6696,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z365 8),Z3881,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u87 Z1232 87),Z5276,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2227 107),Z6044,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u104 104),(R Z6844 u92 92),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4340 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1490 29),Z5402,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 Z2361 109),(R (R Z6254 u16 16) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3145 109),(R Z7179 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z906 u22 22),Z4658,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5678,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z6462,Z2575,Z2575⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7502 u92 92),(R u65 Z22 65)⟩,⟨Z971,Z4720,Z971,Z971⟩,⟨(R u107 Z1818 107),Z5704,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2659 124),(R Z6534 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z192 u72 72),Z3735,(R Z7793 u64 64),(R Z192 u72 72)⟩,⟨Z1139,Z5043,Z1139,Z1139⟩,⟨(R u40 (R u8 Z2053 8) 40),Z5838,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R Z2809 u23 23),Z6739,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,⟨(R u90 Z1351 90),Z5305,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2251 43),Z6096,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2979 90),Z6889,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z713 78),Z4496,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1579,(R Z5466 u22 22),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z6340,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3210,(R (R Z7322 u16 16) u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,Z7569,(R u1 Z39 1)⟩,⟨Z999,Z4942,Z999,Z999⟩,⟨Z1878,Z5769,Z1878,Z1878⟩,⟨(R u49 Z2682 49),Z6582,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨(R u87 Z1182 87),Z5203,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5864,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2832 87),Z6779,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4238,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1383,Z5354,Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6144,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6991 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z756,Z4596,Z756,Z756⟩,⟨(R Z1621 u93 93),(R Z5486 u22 22),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2516 113),(R Z6400 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3261,(R Z7344 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z7656,(R u65 Z71 65)⟩,⟨Z1022,(R Z4965 u22 22),Z1022,Z1022⟩,⟨(R u109 Z1931 109),Z5791,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2745,(R Z6628 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u87 Z342 87),Z3847,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1198 87),Z5250,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2206,Z5994,Z2206,Z2206⟩,⟨Z2870,Z6818,Z2870,Z2870⟩⟩,⟨⟨Z589,Z4297,Z589,Z589⟩,⟨Z1430,Z5382,Z1430,Z1430⟩,⟨Z2329,Z6216,Z2329,Z2329⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7067 u16 16) u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z828 u72 72),Z4628,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1672 u92 92),(R Z5508 u22 22),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2532 49),Z6438,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3308 124),(R (R Z7369 u16 16) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3635,(R Z7737 u92 92),(R u8 Z158 8)⟩,⟨(R u87 Z1084 87),Z5022,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z1992 u104 104),Z5812,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2774,Z6713,Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3886,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1240,Z5281,Z1240,Z1240⟩,⟨(R u107 Z2232 107),Z6054,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),Z6849,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4350 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5408,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6262 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3179 u64 64),(R Z7264 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z922,Z4672,Z922,Z922⟩,⟨Z1754,Z5682,Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z6476,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3392,Z7414,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7511 u64 64),(R u65 Z26 65)⟩,⟨Z982,Z4925,Z982,Z982⟩,⟨(R u107 Z1830 107),Z5755,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2665 124),(R Z6544 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R Z7847 u64 64),(R u1 Z200 1)⟩,⟨Z1143,Z5049,Z1143,Z1143⟩,⟨(R u40 (R u8 Z2058 8) 40),Z5843,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2815,(R Z6764 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4194 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5312,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2272 107),Z6112,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z6900 u64 64),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u78 Z719 78),Z4512,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u29 Z1588 29),(R Z5471 u22 22),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2496 49),Z6352,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),(R Z7329 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7600,(R u1 Z43 1)⟩,⟨Z1003,Z4947,Z1003,Z1003⟩,⟨(R Z1885 u104 104),Z5774,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2694 49),Z6590,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3813,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1186 87),(R Z5210 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5956,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z6788,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z548 107),Z4252,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1400,Z5358,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6162,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),Z7011,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z774,Z4600,Z774,Z774⟩,⟨Z1630,(R Z5490 u22 22),Z1630,Z1630⟩,⟨(R u113 Z2520 113),(R Z6410 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3292,(R (R Z7353 u16 16) u92 92),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z7666 u64 64),(R u1 Z104 1)⟩,⟨Z1031,Z4997,Z1031,Z1031⟩,⟨Z1949,Z5796,Z1949,Z1949⟩,⟨(R Z2757 u22 22),Z6648,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z346 87),Z3868,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u8 Z1218 8),Z5256,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2216 43),Z6016,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2877,Z6824,Z2877,Z2877⟩⟩,⟨⟨Z593,Z4312,Z593,Z593⟩,⟨(R (R Z1439 u26 26) u60 60),Z5390,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u45 Z2334 45),(R Z6232 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R Z7117 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1676 u92 92),Z5666,(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u113 Z2552 113),(R Z6446 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3319,(R Z7389 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3651,(R (R Z7762 u64 64) u92 92),Z165⟩,⟨Z1125,Z5028,Z1125,Z1125⟩,⟨Z1996,Z5818,Z1996,Z1996⟩,⟨Z2778,Z6718,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z437 65),(R Z4062 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,Z5286,Z1254,Z1254⟩,⟨(R u107 Z2236 107),(R Z6062 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),Z6859,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4355 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1559 78),Z5414,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6292 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3183,(R (R Z7297 u16 16) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z927 90),Z4688,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1769,Z5687,Z1769,Z1769⟩,⟨(R u113 Z2605 113),Z6486,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3418,Z7429,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R (R Z7452 u64 64) u92 92),(R u1 Z8 1)⟩,⟨(R Z959 u23 23),Z4702,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1780,Z5693,Z1780,Z1780⟩,⟨Z2628,(R Z6496 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z182,Z3708,Z7778,Z182⟩,⟨Z1132,Z5034,Z1132,Z1132⟩,⟨(R Z2043 u104 104),Z5827,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2783,(R Z6730 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z463,Z4088,Z463,Z463⟩,⟨(R u90 Z1338 90),Z5293,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2241 107),Z6072,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6877 u64 64),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z700 78),Z4476,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5448 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨Z2435,Z6308,Z2435,Z2435⟩,⟨Z3195,(R (R Z7310 u16 16) u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,Z7535,(R u65 Z31 65)⟩,⟨Z992,Z4931,Z992,Z992⟩,⟨Z1853,Z5761,Z1853,Z1853⟩,⟨Z2670,(R Z6564 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1175 87),(R Z5193 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 Z2063 40),Z5852,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R u87 Z2820 87),(R (R Z6769 u16 16) u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4218,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,(R Z5320 u22 22),Z1360,Z1360⟩,⟨(R u107 Z2277 107),Z6124,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2991 90),(R Z6924 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z724,Z4570,Z724,Z724⟩,⟨(R u87 Z1606 87),(R Z5476 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3241,(R Z7335 u16 16),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R Z7643 u92 92),(R u65 Z64 65)⟩,⟨Z1008,(R Z4957 u22 22),Z1008,Z1008⟩,⟨Z1890,Z5781,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z6599 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3820,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1191 87),(R Z5216 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2178,Z5976,Z2178,Z2178⟩,⟨(R u40 Z2850 40),Z6797,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u107 Z558 107),Z4267,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1409 u92 92),Z5374,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3083 124),(R Z7053 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z807 78),Z4615,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5497 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6420,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3298,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z7682,(R u65 Z125 65)⟩,⟨(R Z1039 u92 92),Z5013,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1975,Z5802,Z1975,Z1975⟩,⟨Z2764,(R Z6688 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z359 8),Z3878,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1228 87),Z5272,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2224 43),Z6032,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2888,(R Z6840 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R Z612 u92 92),(R Z4330 u22 22),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 Z1473 29),Z5398,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),(R Z6246 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R Z7151 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,Z4654,Z883,Z883⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5673,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6456 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,Z7399,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z7479,(R u65 Z19 65)⟩,⟨(R u87 Z968 87),Z4714,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u43 Z1789 43),Z5700,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2652 u60 60),Z6516,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3719,(R Z7790 u64 64),(R Z189 u72 72)⟩,⟨Z1136,Z5038,Z1136,Z1136⟩,⟨Z2048,Z5833,Z2048,Z2048⟩,⟨Z2787,Z6735,Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4102,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),Z5301,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2246 43),Z6088,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2975 124),Z6886,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z709 78),Z4490,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u29 Z1575 29),(R Z5453 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2483 u104 104),Z6324,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3207,(R (R Z7319 u16 16) u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7558,(R u1 Z36 1)⟩,⟨Z996,Z4936,Z996,Z996⟩,⟨Z1867,Z5766,Z1867,Z1867⟩,⟨(R u124 Z2674 124),Z6572,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1179 87),Z5200,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z5858,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u87 Z2828 87),(R Z6774 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4232,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1371,(R Z5325 u22 22),Z1371,Z1371⟩,⟨(R u45 Z2307 45),Z6136,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z6973,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4588,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1616 87),(R Z5482 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),Z6388,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3255,(R Z7340 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7652,(R u65 Z68 65)⟩,⟨Z1018,(R Z4961 u22 22),Z1018,Z1018⟩,⟨(R u109 Z1924 109),Z5788,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),Z6616,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1195 87),(R Z5221 u22 22),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2203,Z5984,Z2203,Z2203⟩,⟨(R u40 Z2859 40),Z6806,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z586 u16 16),Z4292,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1418,Z5378,Z1418,Z1418⟩,⟨(R u109 Z2326 109),Z6198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3095 124),(R Z7057 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z815 78),Z4625,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1661,(R Z5502 u22 22),Z1661,Z1661⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3303 124),(R Z7366 u16 16),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7711 u64 64),(R u65 Z130 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5017,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1989,Z5807,Z1989,Z1989⟩,⟨Z2771,(R Z6700 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3882,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u87 Z1234 87),Z5278,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2228 107),Z6048,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u104 104),(R Z6845 u92 92),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4344 u22 22),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u29 Z1492 29),Z5404,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3153 u93 93),(R (R Z7187 u16 16) u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4660,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1731,Z5679,Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z6464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,Z7408,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7503,(R u65 Z23 65)⟩,⟨(R u87 Z979 87),Z4732,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1819 107),Z5707,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2660,(R Z6536 u92 92),Z2660,Z2660⟩⟩,⟨⟨(R Z193 u72 72),Z3756,(R Z7795 u64 64),(R Z193 u72 72)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨(R u40 Z2054 40),Z5839,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2810 u23 23),Z6740,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4116,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1352 90),Z5306,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2269 107),(R Z6100 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2982 90),(R Z6891 u92 92),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z714 78),Z4498,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1582,(R Z5467 u22 22),Z1582,Z1582⟩,⟨(R u49 Z2491 49),Z6344,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3211,(R Z7323 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R Z7577 u64 64),(R u1 Z40 1)⟩,⟨Z1000,Z4943,Z1000,Z1000⟩,⟨Z1879,Z5770,Z1879,Z1879⟩,⟨(R u49 Z2687 49),Z6584,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u87 Z1183 87),Z5204,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5865,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),Z6781,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4240,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1385,Z5355,Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z6152,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6992 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z758,Z4597,Z758,Z758⟩,⟨Z1625,(R Z5487 u22 22),Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z6402,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3262,(R Z7345 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z7658,Z88⟩,⟨Z1025,Z4992,Z1025,Z1025⟩,⟨Z1939,Z5792,Z1939,Z1939⟩,⟨Z2748,Z6638,Z2748,Z2748⟩⟩,⟨⟨(R u87 Z343 87),Z3854,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1199 87),Z5251,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2210 43),Z5996,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2871,(R Z6819 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R Z590 u16 16),Z4299,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1434 u26 26),Z5385,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2330 45),Z6218,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7087,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4630,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1673 u92 92),Z5663,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3309 124),(R (R Z7376 u16 16) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3637,(R (R Z7740 u64 64) u92 92),(R u8 Z159 8)⟩,⟨(R Z1093 u93 93),Z5023,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1993 u104 104),Z5813,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2775,(R Z6715 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z406,Z3954,Z406,Z406⟩,⟨Z1242,Z5283,Z1242,Z1242⟩,⟨(R u107 Z2233 107),Z6056,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),Z6851,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4352 u22 22),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u90 Z1556 90),Z5410,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3180 u64 64),(R Z7293 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),Z4676,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1755,Z5683,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6478,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R Z7424 u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7526 u92 92),(R u65 Z27 65)⟩,⟨Z986,Z4927,Z986,Z986⟩,⟨Z1833,Z5756,Z1833,Z1833⟩,⟨Z2666,(R Z6552 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1144,Z5050,Z1144,Z1144⟩,⟨(R u40 (R u8 Z2059 8) 40),Z5845,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2816,(R Z6765 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),(R Z4196 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z5315 u22 22),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2273 107),Z6116,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2986 124),(R Z6919 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z720 78),Z4554,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1591,(R Z5472 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z6356,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3236 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,Z7601,(R u1 Z44 1)⟩,⟨Z1004,Z4948,Z1004,Z1004⟩,⟨(R Z1886 u104 104),Z5775,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2700 49),Z6592,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z283,Z3814,Z283,Z283⟩,⟨(R u87 Z1187 87),(R Z5212 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,Z5960,Z2155,Z2155⟩,⟨(R u40 Z2843 40),Z6790,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4254 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,Z5359,Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R Z6168 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),Z7012,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z775,Z4602,Z775,Z775⟩,⟨Z1636,(R Z5492 u22 22),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R Z6412 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3293,(R (R Z7354 u16 16) u92 92),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7672 u64 64),(R u65 Z115 65)⟩,⟨Z1034,Z4998,Z1034,Z1034⟩,⟨(R u40 Z1955 40),Z5797,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2759 u22 22),Z6674,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z348 u72 72),Z3873,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1219,Z5257,Z1219,Z1219⟩,⟨(R u43 Z2217 43),Z6020,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2879,(R Z6828 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z596,(R Z4321 u22 22),Z596,Z596⟩,⟨(R u29 Z1467 29),Z5391,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2335 45),(R Z6236 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),(R Z7128 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1677 u92 92),Z5667,(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3322,(R (R Z7391 u16 16) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3652,Z7769,Z175⟩,⟨Z1127,Z5029,Z1127,Z1127⟩,⟨(R u40 Z1999 40),Z5819,(R u40 Z1999 40),(R u40 Z1999 40)⟩,⟨Z2779,Z6719,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1278 u26 26),Z5287,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2237 107),(R Z6064 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R Z6862 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z657 109),(R Z4356 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1560,Z5417,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6296,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3184 u64 64),(R Z7298 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z932,Z4690,Z932,Z932⟩,⟨Z1770,Z5688,Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z6488,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3432,(R Z7433 u64 64),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7456,(R u1 Z9 1)⟩,⟨Z960,Z4704,Z960,Z960⟩,⟨Z1781,Z5694,Z1781,Z1781⟩,⟨(R Z2649 u60 60),Z6504,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z183,Z3710,(R Z7781 u64 64),Z183⟩,⟨Z1133,Z5035,Z1133,Z1133⟩,⟨(R Z2044 u104 104),Z5828,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2784,(R Z6732 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z474,Z4092,Z474,Z474⟩,⟨(R u90 Z1339 90),Z5297,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6880 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z702 78),Z4478,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1565 78),(R Z5449 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6312 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3199,(R Z7311 u16 16),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨Z993,Z4932,Z993,Z993⟩,⟨(R u40 Z1856 40),Z5762,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u124 Z2671 124),(R (R Z6566 u64 64) u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1176 87),Z5196,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z5853,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2821,(R Z6770 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4220,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1361,(R Z5321 u22 22),Z1361,Z1361⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6126,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2999,(R Z6930 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5477 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2510 113),Z6376,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3244,(R Z7336 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7645 u92 92),(R u65 Z65 65)⟩,⟨Z1009,(R Z4958 u22 22),Z1009,Z1009⟩,⟨(R u45 Z1892 45),Z5782,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6600 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3821,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u87 Z1192 87),(R Z5217 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R u40 Z2852 40),Z6801,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z559,Z4280,Z559,Z559⟩,⟨(R Z1410 u92 92),Z5375,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),Z6186,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3089 124),(R Z7054 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z809,Z4618,Z809,Z809⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5498 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6422,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3299,(R Z7362 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7686 u64 64),(R u65 Z126 65)⟩,⟨(R Z1040 u92 92),Z5014,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1979,Z5803,Z1979,Z1979⟩,⟨Z2768,Z6692,Z2768,Z2768⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3879,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u87 Z1229 87),Z5273,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2225 43),Z6036,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u104 104),(R Z6841 u92 92),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z613,(R Z4332 u22 22),Z613,Z613⟩,⟨(R u29 Z1477 29),Z5399,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6248 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3139 109),(R Z7157 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4655,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5675,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z6458,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R Z7401 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7480,(R u65 Z20 65)⟩,⟨(R u87 Z969 87),Z4716,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1807,Z5701,Z1807,Z1807⟩,⟨(R Z2653 u60 60),Z6518,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3724,Z7791,(R Z190 u72 72)⟩,⟨Z1137,Z5040,Z1137,Z1137⟩,⟨(R u40 Z2051 40),Z5834,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2789,Z6736,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z486 78),Z4104,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1343 90),Z5302,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2247 43),Z6092,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z6887,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u78 Z711 78),Z4492,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u29 Z1576 29),(R Z5464 u22 22),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2484,Z6332,Z2484,Z2484⟩,⟨Z3208,(R Z7320 u16 16),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R Z7560 u64 64),(R u1 Z37 1)⟩,⟨Z997,(R Z4937 u22 22),Z997,Z997⟩,⟨Z1873,Z5767,Z1873,Z1873⟩,⟨Z2677,Z6574,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1180 87),Z5201,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u40 (R u8 Z2068 8) 40),Z5859,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R u87 Z2829 87),(R Z6775 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4234,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1381,(R Z5326 u22 22),Z1381,Z1381⟩,⟨(R u45 Z2308 45),Z6140,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6974,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z752,Z4592,Z752,Z752⟩,⟨Z1617,(R Z5483 u22 22),Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z6394,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3258,(R Z7341 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,Z7653,(R u65 Z69 65)⟩,⟨Z1019,(R Z4962 u22 22),Z1019,Z1019⟩,⟨(R u109 Z1925 109),Z5789,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,Z6620,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z340 87),Z3842,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1196 87),Z5248,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2204,Z5986,Z2204,Z2204⟩,⟨Z2867,(R Z6808 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z587 u16 16),Z4294,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,Z5380,Z1419,Z1419⟩,⟨(R u109 Z2327 109),Z6204,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3099 124),(R (R Z7058 u16 16) u92 92),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z816 78),Z4626,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1665,(R Z5504 u22 22),Z1665,Z1665⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3305,(R Z7367 u16 16),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R Z7733 u92 92),Z139⟩,⟨(R u87 Z1071 87),Z5019,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1990 u104 104),Z5809,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2772,(R Z6708 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3883,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u87 Z1236 87),Z5279,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2229 107),Z6050,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,(R Z6846 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z617 u92 92),(R Z4346 u22 22),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1519,Z5406,Z1519,Z1519⟩,⟨(R u109 Z2363 109),(R Z6258 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z7229,Z3158,Z3158⟩⟩,⟨⟨(R u90 Z920 90),Z4666,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1742,Z5680,Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z6466,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3375,(R Z7410 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7504,(R u65 Z24 65)⟩,⟨(R u87 Z980 87),Z4921,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1827 107),Z5753,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2662 124),(R Z6540 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z194,Z3758,(R Z7796 u64 64),Z194⟩,⟨Z1141,Z5046,Z1141,Z1141⟩,⟨(R u40 (R u8 Z2056 8) 40),Z5841,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R Z2811 u23 23),(R Z6747 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),Z4120,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),Z5308,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2270 107),Z6102,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2983 124),Z6892,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 Z715 78),Z4500,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1584 29),(R Z5468 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2492 49),(R Z6348 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3232 u64 64),(R Z7324 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R Z7587 u64 64),(R u1 Z41 1)⟩,⟨Z1001,Z4945,Z1001,Z1001⟩,⟨Z1883,Z5772,Z1883,Z1883⟩,⟨(R u49 Z2688 49),Z6586,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3810,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1184 87),Z5206,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5868,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R Z6783 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z545 107),Z4248,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,Z5356,Z1397,Z1397⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),Z7005,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z772,Z4598,Z772,Z772⟩,⟨Z1626,(R Z5488 u22 22),Z1626,Z1626⟩,⟨(R u113 Z2518 113),Z6404,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,(R Z7348 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7659 u64 64),(R u1 Z91 1)⟩,⟨Z1027,Z4993,Z1027,Z1027⟩,⟨Z1943,Z5794,Z1943,Z1943⟩,⟨Z2751,Z6640,Z2751,Z2751⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨(R u87 Z1200 87),Z5253,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2213 43),Z6000,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,Z6820,Z2873,Z2873⟩⟩,⟨⟨(R Z591 u16 16),Z4300,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5386,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u45 Z2331 45),Z6220,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7108 u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4632,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1674 u92 92),Z5664,(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2550 113),Z6442,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3314,(R (R Z7382 u16 16) u64 64),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3639,(R (R Z7747 u64 64) u92 92),(R u8 Z160 8)⟩,⟨Z1122,Z5024,Z1122,Z1122⟩,⟨Z1994,Z5816,Z1994,Z1994⟩,⟨Z2776,Z6716,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1245,Z5284,Z1245,Z1245⟩,⟨(R u107 Z2234 107),Z6058,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z6852,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4353 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5411,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6284 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3181 u64 64),(R Z7294 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4678,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1756,Z5685,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6480,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3415,Z7425,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7528 u92 92),(R u65 Z28 65)⟩,⟨Z989,Z4928,Z989,Z989⟩,⟨Z1837,Z5757,Z1837,Z1837⟩,⟨Z2667,(R Z6554 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1145,Z5052,Z1145,Z1145⟩,⟨(R u40 Z2060 40),Z5846,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u87 Z2817 87),(R Z6766 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 Z499 90),Z4206,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5317 u22 22),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6118,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z6920 u16 16),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u78 Z721 78),Z4560,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u87 Z1603 87),(R Z5473 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2506 113),(R Z6364 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R Z7332 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R Z7604 u64 64),(R u1 Z45 1)⟩,⟨Z1005,Z4950,Z1005,Z1005⟩,⟨Z1887,Z5777,Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z6594,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3816,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1188 87),(R Z5213 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨Z2844,(R Z6792 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),(R Z4256 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1404,Z5361,Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z6172 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),Z7013,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z776,Z4604,Z776,Z776⟩,⟨(R Z1646 u16 16),(R Z5493 u22 22),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,Z6414,Z2522,Z2522⟩,⟨(R u124 Z3295 124),(R (R Z7357 u16 16) u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,Z7678,(R u65 Z116 65)⟩,⟨(R Z1036 u92 92),Z5000,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u40 Z1956 40),Z5798,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2760 u22 22),Z6676,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u8 Z354 8),Z3874,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1220 8),Z5268,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2218 43),Z6022,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2881,(R Z6829 u92 92),Z2881,Z2881⟩⟩,⟨⟨Z602,(R Z4322 u22 22),Z602,Z602⟩,⟨(R u29 Z1468 29),Z5392,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R Z6240 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7141,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4650,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1678,Z5668,Z1678,Z1678⟩,⟨(R u113 Z2554 113),Z6450,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3324,(R Z7392 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z176,Z3665,Z7772,Z176⟩,⟨Z1128,Z5030,Z1128,Z1128⟩,⟨(R u40 Z2006 40),Z5823,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2780,(R Z6721 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1283 90),Z5288,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2238 107),Z6066,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z6868 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),(R Z4362 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1561 78),(R Z5444 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6298,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3185,(R Z7302 u16 16),Z3185,Z3185⟩⟩,⟨⟨Z936,Z4692,Z936,Z936⟩,⟨Z1772,Z5689,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z6490 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3433,(R Z7444 u92 92),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39326 ok39326)
