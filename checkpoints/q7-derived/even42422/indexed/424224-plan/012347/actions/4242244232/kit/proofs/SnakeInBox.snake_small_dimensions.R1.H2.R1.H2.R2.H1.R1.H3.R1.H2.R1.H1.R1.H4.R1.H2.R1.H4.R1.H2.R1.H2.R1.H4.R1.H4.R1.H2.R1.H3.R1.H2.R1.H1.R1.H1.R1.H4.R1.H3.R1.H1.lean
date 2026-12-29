import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30779 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213327) (lf 12113433092108) (lf 3589)) (node (lf 10069194215795726) (lf 33344790544) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25819444396) (lf 17065559742504) (lf 25819444396) (lf 25819444396)) (node (lf 120549) (lf 28355620872) (lf 120549) (lf 120549))) (node (node (lf 22720877191) (lf 34142498840) (lf 7330601346556948) (lf 22720877191)) (node (lf 15829951136902) (lf 17066629294104) (lf 15829951136902) (lf 15829951136902)) (node (lf 104011) (lf 30115190828) (lf 104011) (lf 104011)) (node (lf 31871310509) (lf 29975199786) (lf 31871310509) (lf 31871310509))) (node (node (lf 27821153927) (lf 26893960776) (lf 7329778860313636) (lf 27821153927)) (node (lf 23801973389) (lf 23097530396) (lf 23801973389) (lf 23801973389)) (node (lf 28105874121) (lf 7049680418534452) (lf 28105874121) (lf 28105874121)) (node (lf 64874167) (lf 16385210637354) (lf 64874167) (lf 64874167))) (node (node (lf 28628560531) (lf 17475991256080) (lf 16378081366058) (lf 28628560531)) (node (lf 15717393957) (lf 7470652983365662) (lf 15717393957) (lf 15717393957)) (node (lf 56994457) (lf 17069859444794) (lf 56994457) (lf 56994457)) (node (lf 220447) (lf 11428943645704) (lf 220447) (lf 220447)))) (node (node (node (lf 99979) (lf 215387) (lf 16374054834188) (lf 99979)) (node (lf 30249665177) (lf 34131163160) (lf 30249665177) (lf 30249665177)) (node (lf 34141727902) (lf 17066633488424) (lf 34141727902) (lf 34141727902)) (node (lf 28627557) (lf 14523737072652) (lf 28627557) (lf 28627557))) (node (node (lf 7048439726935172) (lf 14044987168798) (lf 25276006436) (lf 7048439726935172)) (node (lf 14107824677) (lf 17067434603544) (lf 14107824677) (lf 14107824677)) (node (lf 5984586550283113540) (lf 17070929520684) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34154075342) (lf 32002359406) (lf 34154075342) (lf 34154075342))) (node (node (lf 10884489743) (lf 14595960645708) (lf 8315765919867940) (lf 10884489743)) (node (lf 6589011471) (lf 12805997094940) (lf 6589011471) (lf 6589011471)) (node (lf 108227) (lf 17481637859380) (lf 108227) (lf 108227)) (node (lf 65922747) (lf 28366655538) (lf 65922747) (lf 65922747))) (node (node (lf 41759383) (lf 7470925982226448) (lf 8387373225773104) (lf 41759383)) (node (lf 32930876053) (lf 13218340169758) (lf 32930876053) (lf 32930876053)) (node (lf 6237280849675981850) (lf 14595959859276) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 204075) (lf 12112908804104) (lf 204075) (lf 204075)))) (node (node (node (lf 39129733) (lf 203659) (lf 16243066722318) (lf 39129733)) (node (lf 84517) (lf 6415121007530008) (lf 84517) (lf 84517)) (node (lf 28642218693) (lf 34141720616) (lf 28642218693) (lf 28642218693)) (node (lf 27577895) (lf 14522663851022) (lf 27577895) (lf 27577895))) (node (node (lf 72205) (lf 26221245486) (lf 22859010090) (lf 72205)) (node (lf 87595) (lf 17482167392280) (lf 87595) (lf 87595)) (node (lf 31867640461) (lf 25818592302) (lf 31867640461) (lf 31867640461)) (node (lf 53841) (lf 28362985508) (lf 53841) (lf 53841))) (node (node (lf 28089589385) (lf 5569595485728784) (lf 7330466323521574) (lf 28089589385)) (node (lf 12869161) (lf 30113559580) (lf 12869161) (lf 12869161)) (node (lf 8600134121530516) (lf 17479759328310) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 206083) (lf 58554472) (lf 206083) (lf 206083))) (node (node (lf 9857679021583368) (lf 15417359755280) (lf 49336376) (lf 9857679021583368)) (node (lf 48058007) (lf 17067436176414) (lf 48058007) (lf 48058007)) (node (lf 47701) (lf 17482179975240) (lf 47701) (lf 47701)) (node (lf 214325) (lf 5850795049756684) (lf 214325) (lf 214325)))) (node (node (node (lf 43848327) (lf 25812606992) (lf 11289873106964) (lf 43848327)) (node (lf 8034429471640226) (lf 7470927055968280) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 9816541705) (lf 14041878649900) (lf 9816541705) (lf 9816541705)) (node (lf 62773995) (lf 14522128550932) (lf 62773995) (lf 62773995))) (node (node (lf 11839114384516) (lf 33333265972) (lf 26356039748) (lf 11839114384516)) (node (lf 14641550885) (lf 14039999593500) (lf 14641550885) (lf 14641550885)) (node (lf 32132931215) (lf 14595931543598) (lf 32132931215) (lf 32132931215)) (node (lf 33484557013) (lf 28363509798) (lf 33484557013) (lf 33484557013))) (node (node (lf 7330465535301768) (lf 12388846811152) (lf 6274935689863210) (lf 7330465535301768)) (node (lf 15450533427) (lf 34144819228) (lf 15450533427) (lf 15450533427)) (node (lf 108231) (lf 15421664700470) (lf 108231) (lf 108231)) (node (lf 206101) (lf 31733897320) (lf 206101) (lf 206101))) (node (node (lf 15482395) (lf 14182019800080) (lf 8317831799152708) (lf 15482395)) (node (lf 21594305745946) (lf 17070120541214) (lf 21594305745946) (lf 21594305745946)) (node (lf 30255981217) (lf 17070938433614) (lf 30255981217) (lf 30255981217)) (node (lf 200005) (lf 16789063919628) (lf 200005) (lf 200005))))) (node (node (node (node (lf 4650039322884967428) (lf 211285) (lf 12943189107724) (lf 4650039322884967428)) (node (lf 42286747) (lf 11565283686424) (lf 42286747) (lf 42286747)) (node (lf 50689695) (lf 12804386479144) (lf 50689695) (lf 50689695)) (node (lf 120551) (lf 14527762571272) (lf 120551) (lf 120551))) (node (node (lf 27022135943) (lf 51216412) (lf 16375128551444) (lf 27022135943)) (node (lf 5513169417) (lf 7049401782529048) (lf 5513169417) (lf 5513169417)) (node (lf 61710027) (lf 15420051460140) (lf 61710027) (lf 61710027)) (node (lf 16317982808236) (lf 55394360) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 10877042234502) (lf 27699267150) (lf 11704337454116) (lf 10877042234502)) (node (lf 31856089741) (lf 33331107868) (lf 31856089741) (lf 31856089741)) (node (lf 30253883025) (lf 15418174501940) (lf 30253883025) (lf 30253883025)) (node (lf 8953906156129462) (lf 25279112752) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 28635900549) (lf 6415119933788176) (lf 12255716467760) (lf 28635900549)) (node (lf 15718443541) (lf 11840968480798) (lf 15718443541) (lf 15718443541)) (node (lf 65385161) (lf 15421665749050) (lf 65385161) (lf 65385161)) (node (lf 204069) (lf 25274945544) (lf 204069) (lf 204069)))) (node (node (node (lf 68101) (lf 207763) (lf 12116139991054) (lf 68101)) (node (lf 15418974878872) (lf 6414433812757528) (lf 15418974878872) (lf 15418974878872)) (node (lf 50684577) (lf 7190141419416616) (lf 50684577) (lf 50684577)) (node (lf 28625477) (lf 28356694028) (lf 28625477) (lf 28625477))) (node (node (lf 3938827) (lf 33337195550) (lf 11704633152550) (lf 3938827)) (node (lf 14105727497) (lf 14182021897240) (lf 14105727497) (lf 14105727497)) (node (lf 5984586550283110412) (lf 34156402732) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 56941) (lf 15346766466084) (lf 56941) (lf 56941))) (node (node (lf 10884489737) (lf 30118872654) (lf 22038999076) (lf 10884489737)) (node (lf 14911036943) (lf 33333209116) (lf 14911036943) (lf 14911036943)) (node (lf 12504566293) (lf 17482174732340) (lf 12504566293) (lf 12504566293)) (node (lf 60013) (lf 49325624) (lf 60013) (lf 60013))) (node (node (lf 48053911) (lf 12388846820368) (lf 8390122004863024) (lf 48053911)) (node (lf 16791892478100) (lf 17478947727390) (lf 16791892478100) (lf 16791892478100)) (node (lf 113307) (lf 14596228294734) (lf 113307) (lf 113307)) (node (lf 219437) (lf 16236078460936) (lf 219437) (lf 219437)))) (node (node (node (lf 43326085) (lf 211325) (lf 11291507836948) (lf 43326085)) (node (lf 5263725831013024772) (lf 7189177199251480) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 7473132551373956) (lf 17069854726184) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64872167) (lf 14523737596942) (lf 64872167) (lf 64872167))) (node (node (lf 10342375949) (lf 58803758) (lf 23664291888) (lf 10342375949)) (node (lf 5372024290913567754) (lf 15421656836120) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8318658068976780) (lf 34140091438) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 30729779) (lf 16383598451748) (lf 30729779) (lf 30729779))) (node (node (lf 21647137417) (lf 6414020422152208) (lf 25276477478) (lf 21647137417)) (node (lf 10699422554935312) (lf 27430787100) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 61017) (lf 14594346625078) (lf 61017) (lf 61017)) (node (lf 208137) (lf 31993158739) (lf 208137) (lf 208137))) (node (node (lf 21649239689) (lf 15417628191760) (lf 27944591416) (lf 21649239689)) (node (lf 7664855577) (lf 14182023470110) (lf 7664855577) (lf 7664855577)) (node (lf 47645) (lf 17070936860744) (lf 47645) (lf 47645)) (node (lf 201017) (lf 6906326220285964) (lf 201017) (lf 201017)))) (node (node (node (lf 52252295) (lf 33337188368) (lf 8385170444404756) (lf 52252295)) (node (lf 85543) (lf 12527360039960) (lf 85543) (lf 85543)) (node (lf 5912387943877872708) (lf 33331108908) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65920747) (lf 28358766612) (lf 65920747) (lf 65920747))) (node (node (lf 14041895736452) (lf 14044993460278) (lf 31993184366) (lf 14041895736452)) (node (lf 14642600461) (lf 34132737052) (lf 14642600461) (lf 14642600461)) (node (lf 8389164117101710) (lf 34145344558) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17075377129684) (lf 16795915839526) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 47000211) (lf 13763241588752) (lf 8597104265027626) (lf 47000211)) (node (lf 5516420955041973266) (lf 30120388636) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 126687) (lf 34150116406) (lf 126687) (lf 126687)) (node (lf 217369) (lf 16386966215788) (lf 217369) (lf 217369))) (node (node (lf 49102491) (lf 34141708304) (lf 16799258171496) (lf 49102491)) (node (lf 65895099) (lf 17483242711070) (lf 65895099) (lf 65895099)) (node (lf 15491736379552) (lf 33344825428) (lf 15491736379552) (lf 15491736379552)) (node (lf 211273) (lf 12941310052364) (lf 211273) (lf 211273))))) (node (node (node (node (lf 83589) (lf 218453) (lf 13494287108108) (lf 83589)) (node (lf 21650813585) (lf 12802238986264) (lf 21650813585) (lf 21650813585)) (node (lf 66945695) (lf 30108834856) (lf 66945695) (lf 66945695)) (node (lf 124651) (lf 15343538936844) (lf 124651) (lf 124651))) (node (node (lf 27022135941) (lf 65111580) (lf 16792824113172) (lf 27022135941)) (node (lf 14105727527) (lf 17066897730584) (lf 14105727527) (lf 14105727527)) (node (lf 105037) (lf 15420588333100) (lf 105037) (lf 105037)) (node (lf 122479) (lf 58554528) (lf 122479) (lf 122479))) (node (node (lf 14177456430726) (lf 58820288) (lf 12116654317604) (lf 14177456430726)) (node (lf 31859235469) (lf 24979725340) (lf 31859235469) (lf 31859235469)) (node (lf 30253879953) (lf 14044590282804) (lf 30253879953) (lf 30253879953)) (node (lf 33484826840) (lf 29976743984) (lf 33484826840) (lf 33484826840))) (node (node (lf 7471476828873860) (lf 7259544870211600) (lf 23649611824) (lf 7471476828873860)) (node (lf 25414690453) (lf 15416289679390) (lf 25414690453) (lf 25414690453)) (node (lf 63069) (lf 34150118458) (lf 63069) (lf 63069)) (node (lf 200999) (lf 6203875186985992) (lf 200999) (lf 200999)))) (node (node (node (lf 18092549) (lf 201065) (lf 12941579013134) (lf 18092549)) (node (lf 18979) (lf 7188490004479000) (lf 18979) (lf 18979)) (node (lf 101059) (lf 7471891276133416) (lf 101059) (lf 101059)) (node (lf 64346853) (lf 16385202773004) (lf 64346853) (lf 64346853))) (node (node (lf 40704651) (lf 34135426600) (lf 22322139174) (lf 40704651)) (node (lf 23800925833) (lf 34141712408) (lf 23800925833) (lf 23800925833)) (node (lf 31863445189) (lf 33333209134) (lf 31863445189) (lf 31863445189)) (node (lf 56913) (lf 14523743364132) (lf 56913) (lf 56913))) (node (node (lf 9575653213215752) (lf 30120445524) (lf 25275977764) (lf 9575653213215752)) (node (lf 14910508559) (lf 13768341875740) (lf 14910508559) (lf 14910508559)) (node (lf 6128138514200037396) (lf 17070931617844) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973423) (lf 55365688) (lf 66973423) (lf 66973423))) (node (node (lf 7656975893) (lf 13763241597968) (lf 16379155083314) (lf 7656975893)) (node (lf 7395364375) (lf 7471615056047134) (lf 7395364375) (lf 7395364375)) (node (lf 128723) (lf 33341669460) (lf 128723) (lf 128723)) (node (lf 201009) (lf 16243065149448) (lf 201009) (lf 201009)))) (node (node (node (lf 51726981) (lf 217469) (lf 21513662484) (lf 51726981)) (node (lf 23264053893) (lf 17065018675224) (lf 23264053893) (lf 23264053893)) (node (lf 20746823) (lf 17070928472104) (lf 20746823) (lf 20746823)) (node (lf 60657319) (lf 29967831054) (lf 60657319) (lf 60657319))) (node (node (lf 4830535838627795972) (lf 12806024623156) (lf 16378899782704) (lf 4830535838627795972)) (node (lf 16103487915146) (lf 34150101016) (lf 16103487915146) (lf 16103487915146)) (node (lf 14918915655) (lf 28504533038) (lf 14918915655) (lf 14918915655)) (node (lf 64349875) (lf 15347303863334) (lf 64349875) (lf 64349875))) (node (node (lf 28093784717) (lf 7188076613873680) (lf 14318927650854) (lf 28093784717)) (node (lf 25950507665) (lf 65110044) (lf 25950507665) (lf 25950507665)) (node (lf 36375) (lf 7191380249055286) (lf 36375) (lf 36375)) (node (lf 206095) (lf 14527778299972) (lf 206095) (lf 206095))) (node (node (lf 11015690987656) (lf 7049675586696208) (lf 16381591477316) (lf 11015690987656)) (node (lf 21448141334568) (lf 34141715486) (lf 21448141334568) (lf 21448141334568)) (node (lf 48719) (lf 17070132599884) (lf 48719) (lf 48719)) (node (lf 212283) (lf 8384069859026956) (lf 212283) (lf 212283)))) (node (node (node (lf 9808650761) (lf 11565290770456) (lf 12942117458964) (lf 9808650761)) (node (lf 5299825134215644166) (lf 14588952206360) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 28104297097) (lf 6556823253969964) (lf 28104297097) (lf 28104297097)) (node (lf 61707947) (lf 28358791188) (lf 61707947) (lf 61707947))) (node (node (lf 10611335695) (lf 33337207862) (lf 16245755795536) (lf 10611335695)) (node (lf 23801976461) (lf 12529507520540) (lf 23801976461) (lf 23801976461)) (node (lf 10892384785) (lf 65126446) (lf 10892384785) (lf 10892384785)) (node (lf 16868812368052) (lf 28364533802) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 7121154581) (lf 33323759632) (lf 25277526058) (lf 7121154581)) (node (lf 8527149196461202) (lf 66699292) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8670640303869078) (lf 14182030810170) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 217373) (lf 5216926054750216) (lf 217373) (lf 217373))) (node (node (lf 3899402765) (lf 7473125005498384) (lf 3899402765) (lf 3899402765)) (node (lf 49108635) (lf 6345029288220712) (lf 49108635) (lf 49108635)) (node (lf 58981) (lf 28364553770) (lf 58981) (lf 58981)) (node (lf 218441) (lf 8385306809617420) (lf 218441) (lf 218441))))) (node (node (node (node (lf 83591) (lf 217431) (lf 16380505152524) (lf 83591)) (node (lf 30241275537) (lf 14176633763864) (lf 30241275537) (lf 30241275537)) (node (lf 66940575) (lf 7049266491058216) (lf 66940575) (lf 66940575)) (node (lf 124579) (lf 15346760174604) (lf 124579) (lf 124579))) (node (node (lf 27022144137) (lf 13425303909406) (lf 11704364717092) (lf 27022144137)) (node (lf 7663276581) (lf 7190414149841944) (lf 7663276581) (lf 7663276581)) (node (lf 14651005509) (lf 15420856769580) (lf 14651005509) (lf 14651005509)) (node (lf 34288291535) (lf 55394408) (lf 34288291535) (lf 34288291535))) (node (node (lf 6581132813) (lf 66684608) (lf 8315628480913444) (lf 6581132813)) (node (lf 8316454742348940) (lf 28476202012) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 15421267873936) (lf 33336420404) (lf 15421267873936) (lf 15421267873936)) (node (lf 63035) (lf 28366630962) (lf 63035) (lf 63035))) (node (node (lf 8139287) (lf 17477333438480) (lf 25279123504) (lf 8139287)) (node (lf 32930883221) (lf 30106213406) (lf 32930883221) (lf 32930883221)) (node (lf 42523) (lf 14595422988360) (lf 42523) (lf 42523)) (node (lf 208167) (lf 12942114313224) (lf 208167) (lf 208167)))) (node (node (node (lf 9710085) (lf 218023) (lf 25270185998) (lf 9710085)) (node (lf 84643) (lf 17475993353240) (lf 84643) (lf 84643)) (node (lf 11428729413) (lf 14182026091560) (lf 11428729413) (lf 11428729413)) (node (lf 64342693) (lf 14521858541582) (lf 64342693) (lf 64342693))) (node (node (lf 44899979) (lf 34142509100) (lf 12254925841450) (lf 44899979)) (node (lf 12117354301576) (lf 17069313658904) (lf 12117354301576) (lf 12117354301576)) (node (lf 31867642573) (lf 14592978742318) (lf 31867642573) (lf 31867642573)) (node (lf 28627505) (lf 28369307684) (lf 28627505) (lf 28627505))) (node (node (lf 23794622093) (lf 66699427) (lf 8388196248887332) (lf 23794622093)) (node (lf 6589012521) (lf 25818592284) (lf 6589012521) (lf 6589012521)) (node (lf 32941386389) (lf 34156406836) (lf 32941386389) (lf 32941386389)) (node (lf 201987) (lf 32804497464) (lf 201987) (lf 201987))) (node (node (lf 9855475836790792) (lf 34129075216) (lf 16380515114034) (lf 9855475836790792)) (node (lf 10915271776429078) (lf 13219145479198) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 128667) (lf 66711744) (lf 128667) (lf 128667)) (node (lf 199987) (lf 8388192490790920) (lf 199987) (lf 199987)))) (node (node (node (lf 6036999) (lf 13420736819216) (lf 16789066016788) (lf 6036999)) (node (lf 30780246661) (lf 6556133374842904) (lf 30780246661) (lf 30780246661)) (node (lf 60661447) (lf 12392604916780) (lf 60661447) (lf 60661447)) (node (lf 120427) (lf 16385203297294) (lf 120427) (lf 120427))) (node (node (lf 27560057483) (lf 26222880820) (lf 49365048) (lf 27560057483)) (node (lf 6588487205) (lf 12390725860380) (lf 6588487205) (lf 6588487205)) (node (lf 6020685853485730830) (lf 14595394670638) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 30714421) (lf 29974097958) (lf 30714421) (lf 30714421))) (node (node (lf 28097979017) (lf 17062869086224) (lf 16792828831782) (lf 28097979017)) (node (lf 25816289424) (lf 33338462236) (lf 25816289424) (lf 25816289424)) (node (lf 114393) (lf 17482175256630) (lf 114393) (lf 114393)) (node (lf 216337) (lf 28374519888) (lf 216337) (lf 216337))) (node (node (lf 14864921996424) (lf 17067432506384) (lf 31724722280) (lf 14864921996424)) (node (lf 95803) (lf 7473126884546590) (lf 95803) (lf 95803)) (node (lf 130783) (lf 17483254769740) (lf 130783) (lf 130783)) (node (lf 220475) (lf 25274947596) (lf 220475) (lf 220475)))) (node (node (node (lf 4758337233296296964) (lf 14182424550424) (lf 12942922768404) (lf 4758337233296296964)) (node (lf 12529537205382) (lf 6556683130660888) (lf 12529537205382) (lf 12529537205382)) (node (lf 14320680929416) (lf 7190416834196524) (lf 14320680929416) (lf 14320680929416)) (node (lf 55885) (lf 29973626916) (lf 55885) (lf 55885))) (node (node (lf 4866634042318787590) (lf 14182433463354) (lf 16799269709932) (lf 4866634042318787590)) (node (lf 31855040165) (lf 14178781253660) (lf 31855040165) (lf 31855040165)) (node (lf 21273161) (lf 15417637628980) (lf 21273161) (lf 21273161)) (node (lf 66974455) (lf 28364558378) (lf 66974455) (lf 66974455))) (node (node (lf 4974933052512019460) (lf 6414432739015696) (lf 25277550634) (lf 4974933052512019460)) (node (lf 7664330277) (lf 6344753068134430) (lf 7664330277) (lf 7664330277)) (node (lf 23368217) (lf 34141729850) (lf 23368217) (lf 23368217)) (node (lf 213279) (lf 12938356202504) (lf 213279) (lf 213279))) (node (node (lf 19528687039500) (lf 17482433731600) (lf 19528687039500) (lf 19528687039500)) (node (lf 25953662637) (lf 7048716735240232) (lf 25953662637) (lf 25953662637)) (node (lf 54851) (lf 14519709476872) (lf 54851) (lf 54851)) (node (lf 216397) (lf 12942115361804) (lf 216397) (lf 216397)))))) (node (node (node (node (node (lf 5639) (lf 215375) (lf 12942920671244) (lf 5639)) (node (lf 19666394952726) (lf 34150096912) (lf 19666394952726) (lf 19666394952726)) (node (lf 25416001708) (lf 17477876602920) (lf 25416001708) (lf 25416001708)) (node (lf 124645) (lf 28369293320) (lf 124645) (lf 124645))) (node (node (lf 27015844487) (lf 26213891100) (lf 8597238751192084) (lf 27015844487)) (node (lf 86569) (lf 17478946154520) (lf 86569) (lf 86569)) (node (lf 20748875) (lf 33336416300) (lf 20748875) (lf 20748875)) (node (lf 31869737645) (lf 28366159920) (lf 31869737645) (lf 31869737645))) (node (node (lf 27824824975) (lf 26894762056) (lf 11429472128036) (lf 27824824975)) (node (lf 31856089765) (lf 12804923349020) (lf 31856089765) (lf 31856089765)) (node (lf 30253883085) (lf 7190417907938356) (lf 30253883085) (lf 30253883085)) (node (lf 66973415) (lf 16795916888106) (lf 66973415) (lf 66973415))) (node (node (lf 24333593221) (lf 6063276210278416) (lf 8601227433662506) (lf 24333593221)) (node (lf 15717393941) (lf 15415752806430) (lf 15717393941) (lf 15717393941)) (node (lf 59093705) (lf 17482176305210) (lf 59093705) (lf 59093705)) (node (lf 198949) (lf 11703821554696) (lf 198949) (lf 198949)))) (node (node (node (lf 83603) (lf 217435) (lf 8601223407130636) (lf 83603)) (node (lf 30249665169) (lf 5921852599843864) (lf 30249665169) (lf 30249665169)) (node (lf 34140155038) (lf 17478950348840) (lf 34140155038) (lf 34140155038)) (node (lf 30724709) (lf 28356669452) (lf 30724709) (lf 30724709))) (node (node (lf 7048439728771718) (lf 14182426123294) (lf 22053703716) (lf 7048439728771718)) (node (lf 14103628297) (lf 17479751463960) (lf 14103628297) (lf 14103628297)) (node (lf 5984585725245949964) (lf 17483246381100) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 34154073294) (lf 32804520052) (lf 34154073294) (lf 34154073294))) (node (node (lf 6581131785) (lf 33339573836) (lf 8597240898675748) (lf 6581131785)) (node (lf 14911036971) (lf 25817016348) (lf 14911036971) (lf 14911036971)) (node (lf 124627) (lf 7473129837336628) (lf 124627) (lf 124627)) (node (lf 65918651) (lf 16246163167282) (lf 65918651) (lf 65918651))) (node (node (lf 40185479) (lf 15416286009360) (lf 14317300785200) (lf 40185479)) (node (lf 12943601780884) (lf 7190002638284830) (lf 12943601780884) (lf 12943601780884)) (node (lf 113363) (lf 30118346828) (lf 113363) (lf 113363)) (node (lf 207147) (lf 12943188059144) (lf 207147) (lf 207147)))) (node (node (node (lf 43324037) (lf 215971) (lf 16380505676814) (lf 43324037)) (node (lf 7125357093) (lf 6555858496933912) (lf 7125357093) (lf 7125357093)) (node (lf 30791801541) (lf 17069317853224) (lf 30791801541) (lf 30791801541)) (node (lf 29150759) (lf 15347297571854) (lf 29150759) (lf 29150759))) (node (node (lf 3896777227) (lf 50415150) (lf 16240655521834) (lf 3896777227)) (node (lf 7931189803) (lf 7473263518194712) (lf 7931189803) (lf 7931189803)) (node (lf 8318658068976836) (lf 14593515615278) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 53809) (lf 29973598244) (lf 53809) (lf 53809))) (node (node (lf 23798817423) (lf 5921439209238544) (lf 12116935335974) (lf 23798817423)) (node (lf 12869137) (lf 33334785052) (lf 12869137) (lf 12869137)) (node (lf 8599858840176788) (lf 13769712898102) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 207763) (lf 31724722259) (lf 207763) (lf 207763))) (node (node (lf 9857679021582344) (lf 17066627196944) (lf 31724722232) (lf 9857679021582344)) (node (lf 64843431) (lf 17479753036830) (lf 64843431) (lf 64843431)) (node (lf 24422941) (lf 17070131551304) (lf 24422941) (lf 24422941)) (node (lf 219445) (lf 5991532539160588) (lf 219445) (lf 219445)))) (node (node (node (lf 52236935) (lf 26222862352) (lf 12941312149524) (lf 52236935)) (node (lf 8033879178167428) (lf 15416288106520) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 14114132549) (lf 14179318127660) (lf 14114132549) (lf 14114132549)) (node (lf 65919723) (lf 14522665423892) (lf 65919723) (lf 65919723))) (node (node (lf 14038137640068) (lf 34142513204) (lf 27966652496) (lf 14038137640068)) (node (lf 14641550861) (lf 14589757504540) (lf 14641550861) (lf 14641550861)) (node (lf 8389164252632262) (lf 33339512878) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33484556981) (lf 29974122534) (lf 33484556981) (lf 33484556981))) (node (node (lf 13380115) (lf 12526286288912) (lf 12117459623978) (lf 13380115)) (node (lf 5514450355327091730) (lf 14596199980060) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 126675) (lf 17070932142134) (lf 126675) (lf 126675)) (node (lf 211225) (lf 31999188072) (lf 211225) (lf 211225))) (node (node (lf 15480339) (lf 14594336663568) (lf 8390124689217604) (lf 15480339)) (node (lf 49641139) (lf 17482437401630) (lf 49641139) (lf 49641139)) (node (lf 15491736383696) (lf 17483255294030) (lf 15491736383696) (lf 15491736383696)) (node (lf 204101) (lf 5992632050796556) (lf 204101) (lf 204101))))) (node (node (node (node (lf 69253) (lf 212309) (lf 8315762698642444) (lf 69253)) (node (lf 42286743) (lf 20413167640) (lf 42286743) (lf 42286743)) (node (lf 66945723) (lf 25813867560) (lf 66945723) (lf 66945723)) (node (lf 124647) (lf 28355645448) (lf 124647) (lf 124647))) (node (node (lf 20573393541) (lf 27431573532) (lf 16787446984724) (lf 20573393541)) (node (lf 14103629349) (lf 7190139271932952) (lf 14103629349) (lf 14103629349)) (node (lf 54367883) (lf 17069318901804) (lf 54367883) (lf 54367883)) (node (lf 31871047852) (lf 58540088) (lf 31871047852) (lf 31871047852))) (node (node (lf 7258857692533894) (lf 27700068430) (lf 12942121653284) (lf 7258857692533894)) (node (lf 25412586125) (lf 34136414236) (lf 25412586125) (lf 25412586125)) (node (lf 30253882057) (lf 17067441943604) (lf 30253882057) (lf 30253882057)) (node (lf 33484826840) (lf 28369313840) (lf 33484826840) (lf 33484826840))) (node (node (lf 12389946041476) (lf 6555857423192080) (lf 8315767530480688) (lf 12389946041476)) (node (lf 15717386773) (lf 6556134180149278) (lf 15717386773) (lf 15717386773)) (node (lf 56988313) (lf 17070933190714) (lf 56988313) (lf 56988313)) (node (lf 207141) (lf 16239307053064) (lf 207141) (lf 207141)))) (node (node (node (lf 3412485) (lf 220075) (lf 25274948622) (lf 3412485)) (node (lf 15418974878864) (lf 6555171302161432) (lf 15418974878864) (lf 15418974878864)) (node (lf 25953657505) (lf 7471616398224424) (lf 25953657505) (lf 25953657505)) (node (lf 28625445) (lf 29967306764) (lf 28625445) (lf 28625445))) (node (node (lf 11278859) (lf 34142501918) (lf 12116950016038) (lf 11278859)) (node (lf 14107824649) (lf 14594338760728) (lf 14107824649) (lf 14107824649)) (node (lf 28105348805) (lf 12805997094958) (lf 28105348805) (lf 28105348805)) (node (lf 29153841) (lf 14522669618212) (lf 29153841) (lf 29153841))) (node (node (lf 9575649051678728) (lf 33340098126) (lf 16239836557348) (lf 9575649051678728)) (node (lf 6319525391) (lf 34138515484) (lf 6319525391) (lf 6319525391)) (node (lf 15727897109) (lf 17070126308404) (lf 15727897109) (lf 15727897109)) (node (lf 26129806186588) (lf 55408696) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 48049799) (lf 12526286298128) (lf 8601228238968880) (lf 48049799)) (node (lf 16792832788628) (lf 6556821374921758) (lf 16792832788628) (lf 16792832788628)) (node (lf 128735) (lf 33340096590) (lf 128735) (lf 128735)) (node (lf 216367) (lf 13494286059528) (lf 216367) (lf 216367)))) (node (node (node (lf 51714693) (lf 212349) (lf 11703824700436) (lf 51714693)) (node (lf 5263726380768838660) (lf 7259545943953432) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8036082504795268) (lf 17482171586600) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770887) (lf 28357193742) (lf 62770887) (lf 62770887))) (node (node (lf 10346570253) (lf 58820142) (lf 25279152176) (lf 10346570253)) (node (lf 31590275755) (lf 17070924277784) (lf 31590275755) (lf 31590275755)) (node (lf 8318657665534092) (lf 26893914158) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32302643) (lf 16385209064484) (lf 32302643) (lf 32302643))) (node (node (lf 23794621065) (lf 6554757911556112) (lf 14315952304166) (lf 23794621065)) (node (lf 25950509737) (lf 27699223580) (lf 25950509737) (lf 25950509737)) (node (lf 45591) (lf 30115195958) (lf 45591) (lf 45591)) (node (lf 203021) (lf 31999228014) (lf 203021) (lf 203021))) (node (node (lf 21649238665) (lf 17066895633424) (lf 14320007159876) (lf 21649238665)) (node (lf 7664849433) (lf 14594340333598) (lf 7664849433) (lf 7664849433)) (node (lf 59095765) (lf 17483253721160) (lf 59095765) (lf 59095765)) (node (lf 202041) (lf 7328538688497676) (lf 202041) (lf 202041)))) (node (node (node (lf 70153) (lf 34142494736) (lf 8596276678510612) (lf 70153)) (node (lf 7394316839) (lf 12802238995480) (lf 7394316839) (lf 7394316839)) (node (lf 5911824443228325896) (lf 34136415276) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772939) (lf 28369299476) (lf 62772939) (lf 62772939))) (node (node (lf 14041896524420) (lf 14182432414774) (lf 32798490740) (lf 14041896524420)) (node (lf 14641547789) (lf 11842310131740) (lf 14641547789) (lf 14641547789)) (node (lf 107089) (lf 30120388654) (lf 107089) (lf 107089)) (node (lf 17075377129652) (lf 14523476500522) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 7400970914441363) (lf 14175560022032) (lf 12254898578474) (lf 7400970914441363)) (node (lf 25146780339) (lf 33341614108) (lf 25146780339) (lf 25146780339)) (node (lf 126663) (lf 34156407862) (lf 126663) (lf 126663)) (node (lf 211229) (lf 16386969361516) (lf 211229) (lf 211229))) (node (node (lf 49100435) (lf 15420044120080) (lf 16799526607976) (lf 49100435)) (node (lf 25416263339) (lf 33344797726) (lf 25416263339) (lf 25416263339)) (node (lf 15491735330976) (lf 34150131796) (lf 15491735330976) (lf 15491735330976)) (node (lf 213321) (lf 8314800625960972) (lf 213321) (lf 213321))))) (node (node (node (node (lf 99973) (lf 221525) (lf 14318920835084) (lf 99973)) (node (lf 25946308249) (lf 25809664024) (lf 25946308249) (lf 25946308249)) (node (lf 49114783) (lf 33330060328) (lf 49114783) (lf 49114783)) (node (lf 120515) (lf 14519710525452) (lf 120515) (lf 120515))) (node (node (lf 22722978441) (lf 66684444) (lf 8317825356701716) (lf 22722978441)) (node (lf 7661178377) (lf 17479214591000) (lf 7661178377) (lf 7661178377)) (node (lf 10891859525) (lf 17069855774764) (lf 10891859525) (lf 10891859525)) (node (lf 29150799) (lf 28371402820) (lf 29150799) (lf 29150799))) (node (node (lf 14177456166022) (lf 65110179) (lf 12942926962724) (lf 14177456166022)) (node (lf 6626779844921484) (lf 50355228) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14390073069712) (lf 14182029237300) (lf 14390073069712) (lf 14390073069712)) (node (lf 65400024) (lf 16246162642992) (lf 65400024) (lf 65400024))) (node (node (lf 14592727393412) (lf 7470651104317456) (lf 16241447170096) (lf 14592727393412)) (node (lf 32932981427) (lf 17065557121054) (lf 32932981427) (lf 32932981427)) (node (lf 47643) (lf 34156409914) (lf 47643) (lf 47643)) (node (lf 202023) (lf 11425701448712) (lf 202023) (lf 202023)))) (node (node (node (lf 5511685) (lf 207209) (lf 12942115886094) (lf 5511685)) (node (lf 20003) (lf 7469964983286808) (lf 20003) (lf 20003)) (node (lf 102083) (lf 15418171356200) (lf 102083) (lf 102083)) (node (lf 62245573) (lf 16795909023756) (lf 62245573) (lf 62245573))) (node (node (lf 44898955) (lf 14044990838828) (lf 16240118650918) (lf 44898955)) (node (lf 23800924809) (lf 7191376222523416) (lf 23800924809) (lf 23800924809)) (node (lf 31863445133) (lf 34138515502) (lf 31863445133) (lf 31863445133)) (node (lf 56881) (lf 28362960932) (lf 56881) (lf 56881))) (node (node (lf 9575653213214728) (lf 33341670996) (lf 16243072489508) (lf 9575653213214728)) (node (lf 10633245968061478) (lf 30112508956) (lf 10633245968061478) (lf 10633245968061478)) (node (lf 6128983214411523092) (lf 17483248478260) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17557085609182) (lf 58511416) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 7656975881) (lf 14587878464528) (lf 16791473516594) (lf 7656975881)) (node (lf 15986353703) (lf 15417631861790) (lf 15986353703) (lf 15986353703)) (node (lf 108187) (lf 34146975828) (lf 108187) (lf 108187)) (node (lf 203057) (lf 16380504103944) (lf 203057) (lf 203057)))) (node (node (node (lf 69127) (lf 219517) (lf 25274951700) (lf 69127)) (node (lf 30781297317) (lf 17477335535640) (lf 30781297317) (lf 30781297317)) (node (lf 54366919) (lf 33344802856) (lf 54366919) (lf 54366919)) (node (lf 16936995753126) (lf 16246153730062) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 4830535840238408708) (lf 25817016355) (lf 23932727346) (lf 4830535840238408708)) (node (lf 8245948021818506) (lf 34156392472) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 6020685853485732934) (lf 58818606) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64874163) (lf 15348109172774) (lf 64874163) (lf 64874163))) (node (node (lf 28097979021) (lf 7258445358575632) (lf 25276502054) (lf 28097979021)) (node (lf 25816291496) (lf 66682908) (lf 25816291496) (lf 25816291496)) (node (lf 60951) (lf 17069321523254) (lf 60951) (lf 60951)) (node (lf 211217) (lf 28371374148) (lf 211217) (lf 211217))) (node (node (lf 7610840062175368) (lf 7190413076100112) (lf 27966623824) (lf 7610840062175368)) (node (lf 21448141334552) (lf 7472852006637598) (lf 21448141334552) (lf 21448141334552)) (node (lf 48671) (lf 17482449460300) (lf 48671) (lf 48671)) (node (lf 215355) (lf 11291505739788) (lf 215355) (lf 215355)))) (node (node (node (lf 9808654857) (lf 25812611096) (lf 8315214016566292) (lf 9808654857)) (node (lf 5299825683971458054) (lf 30104640536) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 29180138121) (lf 7471616935095340) (lf 29180138121) (lf 29180138121)) (node (lf 8812479994762410) (lf 16246155302932) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10615529999) (lf 34142514230) (lf 31717382248) (lf 10615529999)) (node (lf 31856089771) (lf 12804386476060) (lf 31856089771) (lf 31856089771)) (node (lf 21274185) (lf 66699310) (lf 21274185) (lf 21274185)) (node (lf 17075373451444) (lf 28369310762) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 11416121877) (lf 34129066000) (lf 16240641863722) (lf 11416121877)) (node (lf 8527424074368146) (lf 66711580) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 111193) (lf 14594347673658) (lf 111193) (lf 111193)) (node (lf 218397) (lf 12938087766024) (lf 218397) (lf 218397))) (node (node (lf 19520230533132) (lf 17069848434704) (lf 19520230533132) (lf 19520230533132)) (node (lf 65894059) (lf 6415398032922664) (lf 65894059) (lf 65894059)) (node (lf 54887) (lf 31999188063) (lf 54887) (lf 54887)) (node (lf 211277) (lf 6204150601765900) (lf 211277) (lf 211277))))) (node (node (node (node (lf 99975) (lf 218455) (lf 16792822016012) (lf 99975)) (node (lf 30249665183) (lf 14588952197144) (lf 30249665183) (lf 30249665183)) (node (lf 25818655902) (lf 7190003980462120) (lf 25818655902) (lf 25818655902)) (node (lf 100003) (lf 14522663326732) (lf 100003) (lf 100003))) (node (node (lf 5921439234722948) (lf 25812614174) (lf 12116681580580) (lf 5921439234722948)) (node (lf 6587435529) (lf 7260782894543896) (lf 6587435529) (lf 6587435529)) (node (lf 10891856397) (lf 17070124211244) (lf 10891856397) (lf 10891856397)) (node (lf 17486886587598) (lf 58540136) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10876100109) (lf 33338525256) (lf 12254093272100) (lf 10876100109)) (node (lf 8316454338906252) (lf 58743836) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 108115) (lf 34141726772) (lf 108115) (lf 108115)) (node (lf 66975475) (lf 25279637042) (lf 66975475) (lf 66975475))) (node (node (lf 14430743) (lf 11839089432592) (lf 16243075635248) (lf 14430743)) (node (lf 25414683285) (lf 33327438878) (lf 25414683285) (lf 25414683285)) (node (lf 63051) (lf 33338523720) (lf 63051) (lf 63051)) (node (lf 197931) (lf 12112896221192) (lf 197931) (lf 197931)))) (node (node (node (lf 18098693) (lf 202101) (lf 13494287632398) (lf 18098693)) (node (lf 85667) (lf 6063277284020248) (lf 85667) (lf 85667)) (node (lf 5840188786643076100) (lf 14594342955048) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 60132005) (lf 15346492262414) (lf 60132005) (lf 60132005))) (node (node (lf 44906123) (lf 24201947182) (lf 22858985514) (lf 44906123)) (node (lf 22726396040) (lf 17481630519320) (lf 22726396040) (lf 22726396040)) (node (lf 29717011085) (lf 30112508974) (lf 29717011085) (lf 29717011085)) (node (lf 55889) (lf 29979920420) (lf 55889) (lf 55889))) (node (node (lf 28089589389) (lf 66699459) (lf 12942122177574) (lf 28089589389)) (node (lf 6589012497) (lf 13768878748700) (lf 6589012497) (lf 6589012497)) (node (lf 32939281045) (lf 13219151770678) (lf 32939281045) (lf 32939281045)) (node (lf 203659) (lf 28371417156) (lf 203659) (lf 203659))) (node (node (lf 9857674860046344) (lf 6556682056919056) (lf 16792831977522) (lf 9857674860046344)) (node (lf 10915271776422934) (lf 7190414955148318) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 8811378329097370) (lf 7473132521691208) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 202035) (lf 12938357251084) (lf 202035) (lf 202035)))) (node (node (node (lf 10231303) (lf 26210220048) (lf 5992633124538388) (lf 10231303)) (node (lf 24338844293) (lf 7048714587756568) (lf 24338844293) (lf 24338844293)) (node (lf 54365831) (lf 12530044394540) (lf 54365831) (lf 54365831)) (node (lf 28628523) (lf 16795909548046) (lf 28628523) (lf 28628523))) (node (node (lf 27552717445) (lf 14044992935988) (lf 41996344) (lf 27552717445)) (node (lf 6588487181) (lf 12528165338140) (lf 6588487181) (lf 6588487181)) (node (lf 32132931275) (lf 30117236782) (lf 32132931275) (lf 32132931275)) (node (lf 13096641922902068) (lf 28369308710) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 28097987217) (lf 17475185946640) (lf 8387371883595814) (lf 28097987217)) (node (lf 13217941246096) (lf 34143768604) (lf 13217941246096) (lf 13217941246096)) (node (lf 111303) (lf 7473267544726582) (lf 111303) (lf 111303)) (node (lf 220433) (lf 16385220598864) (lf 220433) (lf 220433))) (node (node (lf 14864921995400) (lf 17479749366800) (lf 31993158760) (lf 14864921995400)) (node (lf 7932237339) (lf 17069852104734) (lf 7932237339) (lf 7932237339)) (node (lf 114335) (lf 33344821324) (lf 114335) (lf 114335)) (node (lf 209815) (lf 13490529011724) (lf 209815) (lf 209815)))) (node (node (node (lf 4758337233298133510) (lf 14594741413912) (lf 8315626333429780) (lf 4758337233298133510)) (node (lf 15829951401634) (lf 13218338596888) (lf 15829951401634) (lf 15829951401634)) (node (lf 14870436743304) (lf 7471891813004332) (lf 14870436743304) (lf 14870436743304)) (node (lf 55853) (lf 28363538470) (lf 55853) (lf 55853))) (node (node (lf 4866635143709463558) (lf 30115984442) (lf 6203878945082404) (lf 4866635143709463558)) (node (lf 31859235499) (lf 30108831772) (lf 31859235499) (lf 31859235499)) (node (lf 10891858449) (lf 17066905070644) (lf 10891858449) (lf 10891858449)) (node (lf 65400551) (lf 16246161070122) (lf 65400551) (lf 65400551))) (node (node (lf 4974933053048890372) (lf 13215383698448) (lf 16243074062378) (lf 4974933053048890372)) (node (lf 7664330261) (lf 6555859302240286) (lf 7664330261) (lf 7664330261)) (node (lf 59093717) (lf 17069322571834) (lf 59093717) (lf 59093717)) (node (lf 215327) (lf 12939161511944) (lf 215327) (lf 215327))) (node (node (lf 9998687764228108) (lf 15421654738960) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25416264365) (lf 7189454224644136) (lf 25416264365) (lf 25416264365)) (node (lf 58947) (lf 14521856968712) (lf 58947) (lf 58947)) (node (lf 218445) (lf 8315212942824460) (lf 218445) (lf 218445)))))) (node (node (node (node (node (lf 9735) (lf 216399) (lf 7330462833860620) (lf 9735)) (node (lf 19666394952718) (lf 34156388368) (lf 19666394952718) (lf 19666394952718)) (node (lf 25819441324) (lf 12392068045864) (lf 25819441324) (lf 25819441324)) (node (lf 117443) (lf 29979906056) (lf 117443) (lf 117443))) (node (node (lf 22722974343) (lf 24201947164) (lf 25271758868) (lf 22722974343)) (node (lf 6587436581) (lf 6556820569615384) (lf 6587436581) (lf 6587436581)) (node (lf 54368971) (lf 34141722668) (lf 54368971) (lf 54368971)) (node (lf 31871060172) (lf 28366684210) (lf 31871060172) (lf 31871060172))) (node (node (lf 27824823947) (lf 27430831692) (lf 6204153822991396) (lf 27824823947)) (node (lf 25413638797) (lf 14041878648860) (lf 25413638797) (lf 25413638797)) (node (lf 28105874065) (lf 7260786652640308) (lf 28105874065) (lf 28105874065)) (node (lf 66973367) (lf 28366106672) (lf 66973367) (lf 66973367))) (node (node (lf 28628560517) (lf 11564211523600) (lf 12255703884848) (lf 28628560517)) (node (lf 7664323093) (lf 17065020248094) (lf 7664323093) (lf 7664323093)) (node (lf 65389273) (lf 17070127881274) (lf 65389273) (lf 65389273)) (node (lf 199973) (lf 12116138418184) (lf 199973) (lf 199973)))) (node (node (node (lf 99987) (lf 218459) (lf 11015017736206) (lf 99987)) (node (lf 13215790084240) (lf 6062590089247768) (lf 13215790084240) (lf 13215790084240)) (node (lf 50690737) (lf 6556822717099048) (lf 50690737) (lf 50690737)) (node (lf 27576901) (lf 28369295372) (lf 27576901) (lf 27576901))) (node (node (lf 7048439728771716) (lf 14594742986782) (lf 16239850215460) (lf 7048439728771716)) (node (lf 7663276553) (lf 13769705033752) (lf 7663276553) (lf 7663276553)) (node (lf 5984586550283113484) (lf 33344804908) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486886587598) (lf 32791128159) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10876099081) (lf 34144880204) (lf 25275953188) (lf 10876099081)) (node (lf 6589009423) (lf 13768073439260) (lf 6589009423) (lf 6589009423)) (node (lf 108179) (lf 15420590430260) (lf 108179) (lf 108179)) (node (lf 17488499299514) (lf 16383602121778) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 48050839) (lf 17065553451024) (lf 16241447194672) (lf 48050839)) (node (lf 16792832795812) (lf 15417363425310) (lf 16792832795812) (lf 16792832795812)) (node (lf 113355) (lf 33339572300) (lf 113355) (lf 113355)) (node (lf 211245) (lf 25268613128) (lf 211245) (lf 211245)))) (node (node (node (lf 51712645) (lf 199555) (lf 8387368662370318) (lf 51712645)) (node (lf 5262036981152760836) (lf 13216727978008) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 28642216581) (lf 17481634713640) (lf 28642216581) (lf 28642216581)) (node (lf 31247911) (lf 14523469160462) (lf 31247911) (lf 31247911))) (node (node (lf 3896777221) (lf 28496930862) (lf 16378094476330) (lf 3896777221)) (node (lf 5370334616419582986) (lf 17070118968344) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 7754883078391948) (lf 30113559598) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 27566641) (lf 16246159497252) (lf 27566641) (lf 27566641))) (node (node (lf 28093784719) (lf 6062176698642448) (lf 12254361707558) (lf 28093784719)) (node (lf 12868113) (lf 34140091420) (lf 12868113) (lf 12868113)) (node (lf 8600133718083732) (lf 14044590807094) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 198921) (lf 31730792556) (lf 198921) (lf 198921))) (node (node (lf 21649239701) (lf 17478944057360) (lf 31993158712) (lf 21649239701)) (node (lf 16929599868054) (lf 13769706606622) (lf 16929599868054) (lf 16929599868054)) (node (lf 47693) (lf 17482448411720) (lf 47693) (lf 47693)) (node (lf 213303) (lf 6202638773266444) (lf 213303) (lf 213303)))) (node (node (node (lf 43851399) (lf 14044983498768) (lf 7329639273875476) (lf 43851399)) (node (lf 8034428933981316) (lf 17065555548184) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 14112033289) (lf 14591636560940) (lf 14112033289) (lf 14112033289)) (node (lf 62248651) (lf 14523470733332) (lf 62248651) (lf 62248651))) (node (node (lf 7189451020506244) (lf 25817597494) (lf 49365096) (lf 7189451020506244)) (node (lf 6588484109) (lf 30106205212) (lf 6588484109) (lf 6588484109)) (node (lf 7825252091006094) (lf 34144819246) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33484548789) (lf 16246160021542) (lf 33484548789) (lf 33484548789))) (node (node (lf 39660179) (lf 12801165244432) (lf 12942928535594) (lf 39660179)) (node (lf 5516420955310679586) (lf 33340038172) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108183) (lf 17483249002550) (lf 108183) (lf 108183)) (node (lf 213273) (lf 32002333800) (lf 213273) (lf 213273))) (node (node (lf 41760403) (lf 30115176464) (lf 8390126299830352) (lf 41760403)) (node (lf 49641131) (lf 15421658408990) (lf 49641131) (lf 49641131)) (node (lf 7931769028452512) (lf 33344822350) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 206149) (lf 6203738284902412) (lf 206149) (lf 206149))))) (node (node (node (node (lf 71301) (lf 214357) (lf 25269661708) (lf 71301)) (node (lf 42286735) (lf 12389920552984) (lf 42286735) (lf 42286735)) (node (lf 50687647) (lf 13766462823464) (lf 50687647) (lf 50687647)) (node (lf 118467) (lf 16385201724424) (lf 118467) (lf 118467))) (node (node (lf 22720877189) (lf 27700010012) (lf 25271783444) (lf 22720877189)) (node (lf 7663276583) (lf 7471614250740760) (lf 7663276583) (lf 7663276583)) (node (lf 61707915) (lf 17481635762220) (lf 61707915) (lf 61707915)) (node (lf 16317982808236) (lf 49365075) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14175577117830) (lf 28505374804) (lf 8315216164049956) (lf 14175577117830)) (node (lf 31859235493) (lf 24172846108) (lf 31859235493) (lf 31859235493)) (node (lf 28105347729) (lf 17479758804020) (lf 28105347729) (lf 28105347729)) (node (lf 65400052) (lf 29979926576) (lf 65400052) (lf 65400052))) (node (node (lf 14588969297028) (lf 7048438636105744) (lf 25279098928) (lf 14588969297028)) (node (lf 10844765592773652) (lf 7189452882466846) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 65385113) (lf 17483250051130) (lf 65385113) (lf 65385113)) (node (lf 208165) (lf 11288262494216) (lf 208165) (lf 208165)))) (node (node (node (lf 5509637) (lf 202083) (lf 12941310576654) (lf 5509637)) (node (lf 7894515137982608) (lf 13215385795608) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 25953394848) (lf 15417634483240) (lf 25953394848) (lf 25953394848)) (node (lf 30722629) (lf 16246153205772) (lf 30722629) (lf 30722629))) (node (node (lf 11279883) (lf 12529536101416) (lf 22322114598) (lf 11279883)) (node (lf 23800925861) (lf 30115180568) (lf 23800925861) (lf 23800925861)) (node (lf 31864494795) (lf 25817016366) (lf 31864494795) (lf 31864494795)) (node (lf 56937) (lf 15347303339044) (lf 56937) (lf 56937))) (node (node (lf 4902734445166467080) (lf 34145404494) (lf 16789594468388) (lf 4902734445166467080)) (node (lf 14910510631) (lf 12806265531420) (lf 14910510631) (lf 14910510631)) (node (lf 15725791765) (lf 17482443168820) (lf 15725791765) (lf 15725791765)) (node (lf 66975479) (lf 58554424) (lf 66975479) (lf 66975479))) (node (node (lf 6414433838244998) (lf 12801165253648) (lf 25279623218) (lf 6414433838244998)) (node (lf 93751) (lf 13218608606238) (lf 93751) (lf 93751)) (node (lf 114331) (lf 34145402958) (lf 114331) (lf 114331)) (node (lf 220463) (lf 14318919786504) (lf 220463) (lf 220463)))) (node (node (node (lf 43330181) (lf 213919) (lf 12116141563924) (lf 43330181)) (node (lf 5263726381305709572) (lf 7470652178059288) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8036632260609156) (lf 15420855721000) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 28369296398) (lf 62770855) (lf 62770855))) (node (node (lf 10346576397) (lf 66668078) (lf 23664316464) (lf 10346576397)) (node (lf 12804953031818) (lf 17483241138200) (lf 12804953031818) (lf 12804953031818)) (node (lf 8318658068973708) (lf 27430787118) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 64875251) (lf 16795915315236) (lf 64875251) (lf 64875251))) (node (node (lf 28089588361) (lf 13214578389008) (lf 22307434534) (lf 28089588361)) (node (lf 23801975441) (lf 28504533020) (lf 23801975441) (lf 23801975441)) (node (lf 42567) (lf 33336421430) (lf 42567) (lf 42567)) (node (lf 206093) (lf 32798468179) (lf 206093) (lf 206093))) (node (node (lf 29165431433) (lf 17479212493840) (lf 26356011076) (lf 29165431433)) (node (lf 7664325145) (lf 30115183646) (lf 7664325145) (lf 7664325145)) (node (lf 59095757) (lf 34156417096) (lf 59095757) (lf 59095757)) (node (lf 205113) (lf 10189300312076) (lf 205113) (lf 205113)))) (node (node (node (lf 5509489161) (lf 26212317208) (lf 12941580586004) (lf 5509489161)) (node (lf 5298136284355380230) (lf 25809673240) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5912387943877872648) (lf 15417367095340) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772907) (lf 14526155098132) (lf 62772907) (lf 62772907))) (node (node (lf 73231) (lf 30112564790) (lf 16244145182788) (lf 73231)) (node (lf 10562739784406028) (lf 22560657436) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 10892384841) (lf 33341614126) (lf 10892384841) (lf 10892384841)) (node (lf 17075377121460) (lf 15348110221354) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 76309) (lf 14587878455312) (lf 12943196972074) (lf 76309)) (node (lf 6556824359486610) (lf 34146920476) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 102039) (lf 13769713946682) (lf 102039) (lf 102039)) (node (lf 212253) (lf 16799283079276) (lf 212253) (lf 212253))) (node (node (lf 49100427) (lf 17069311561744) (lf 8601373730987116) (lf 49100427)) (node (lf 49112747) (lf 34150104094) (lf 49112747) (lf 49112747)) (node (lf 52837) (lf 34156423252) (lf 52837) (lf 52837)) (node (lf 214345) (lf 6203875723856908) (lf 214345) (lf 214345))))) (node (node (node (node (lf 71303) (lf 210263) (lf 25269686284) (lf 71303)) (node (lf 30241275545) (lf 13764315330584) (lf 30241275545) (lf 30241275545)) (node (lf 66942647) (lf 34135366696) (lf 66942647) (lf 66942647)) (node (lf 120483) (lf 15346491738124) (lf 120483) (lf 120483))) (node (node (lf 27017945737) (lf 11566791020574) (lf 8390118246766612) (lf 27017945737)) (node (lf 14107824679) (lf 13219143906328) (lf 14107824679) (lf 14107824679)) (node (lf 14649955909) (lf 17482172635180) (lf 14649955909) (lf 14649955909)) (node (lf 29138479) (lf 28374548560) (lf 29138479) (lf 29138479))) (node (node (lf 74257) (lf 65111744) (lf 7330466055086116) (lf 74257)) (node (lf 8316454742348964) (lf 27400363036) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 15421268400272) (lf 14594346100788) (lf 15421268400272) (lf 15421268400272)) (node (lf 65399000) (lf 16385212210224) (lf 65399000) (lf 65399000))) (node (node (lf 14592728181380) (lf 15415749136400) (lf 13494296545328) (lf 14592728181380)) (node (lf 24340417173) (lf 17477873981470) (lf 24340417173) (lf 24340417173)) (node (lf 48715) (lf 14045667170376) (lf 48715) (lf 48715)) (node (lf 204071) (lf 12941577440264) (lf 204071) (lf 204071)))) (node (node (node (lf 9705989) (lf 209257) (lf 12942921195534) (lf 9705989)) (node (lf 22051) (lf 15414409051160) (lf 22051) (lf 22051)) (node (lf 104131) (lf 17067438797864) (lf 104131) (lf 104131)) (node (lf 62245541) (lf 14519711049742) (lf 62245541) (lf 62245541))) (node (node (lf 53287563) (lf 30109943340) (lf 16377557605414) (lf 53287563)) (node (lf 12117354301576) (lf 7261744967225368) (lf 12117354301576) (lf 12117354301576)) (node (lf 31864494789) (lf 12806265531438) (lf 31864494789) (lf 31864494789)) (node (lf 55913) (lf 29973573668) (lf 55913) (lf 55913))) (node (node (lf 19499129481) (lf 34146977364) (lf 16380511444004) (lf 19499129481)) (node (lf 10633245968059406) (lf 33333734428) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 6128983214008076308) (lf 33344809012) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 197891) (lf 31730751544) (lf 197891) (lf 197891))) (node (node (lf 7656974857) (lf 30102543376) (lf 25279647794) (lf 7656974857)) (node (lf 10911011033336854) (lf 17066899303454) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 128715) (lf 65126592) (lf 128715) (lf 128715)) (node (lf 204081) (lf 16792820967432) (lf 204081) (lf 204081)))) (node (node (node (lf 3936775) (lf 221565) (lf 21513687060) (lf 3936775)) (node (lf 24337795717) (lf 11840163174424) (lf 24337795717) (lf 24337795717)) (node (lf 60658375) (lf 34150109224) (lf 60658375) (lf 60658375)) (node (lf 27562537) (lf 16247764342798) (lf 27562537) (lf 27562537))) (node (node (lf 23257750155) (lf 25817073204) (lf 25279676466) (lf 23257750155)) (node (lf 16105366963338) (lf 11566088993820) (lf 16105366963338) (lf 16105366963338)) (node (lf 6020121941324106766) (lf 65110062) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 125557) (lf 14523743888422) (lf 125557) (lf 125557))) (node (node (lf 23798817417) (lf 7469551592681488) (lf 16243073013798) (lf 23798817417)) (node (lf 23801712784) (lf 14595394670620) (lf 23801712784) (lf 23801712784)) (node (lf 6165082517612825622) (lf 17481638383670) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 213265) (lf 16246167885892) (lf 213265) (lf 213265))) (node (node (lf 14864921996436) (lf 7471888054907920) (lf 16245763135568) (lf 14864921996436)) (node (lf 21448141328408) (lf 17069315231774) (lf 21448141328408) (lf 21448141328408)) (node (lf 115423) (lf 15421670467660) (lf 115423) (lf 115423)) (node (lf 217403) (lf 11703822603276) (lf 217403) (lf 217403)))) (node (node (node (lf 4757210232804084740) (lf 26222866456) (lf 6274932737073172) (lf 4757210232804084740)) (node (lf 24606232199) (lf 33325866008) (lf 24606232199) (lf 24606232199)) (node (lf 14871377054916) (lf 15417635531820) (lf 14871377054916) (lf 14871377054916)) (node (lf 121453) (lf 16383594257428) (lf 121453) (lf 121453))) (node (node (lf 10615537167) (lf 25818646074) (lf 31985818728) (lf 10615537167)) (node (lf 25412589221) (lf 13766462820380) (lf 25412589221) (lf 25412589221)) (node (lf 10892382737) (lf 66711598) (lf 10892382737) (lf 10892382737)) (node (lf 126583) (lf 14526160865322) (lf 126583) (lf 126583))) (node (node (lf 11422413333) (lf 5921851526102032) (lf 13494294972458) (lf 11422413333)) (node (lf 8527424342803602) (lf 6063278089326622) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 23374409) (lf 30115198010) (lf 23374409) (lf 23374409)) (node (lf 220445) (lf 8383519566338056) (lf 220445) (lf 220445))) (node (node (lf 9998687764228108) (lf 17482165295120) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8809037429298330) (lf 6556135522326568) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58983) (lf 15343269451784) (lf 58983) (lf 58983)) (node (lf 212301) (lf 6274519346467852) (lf 212301) (lf 212301))))) (node (node (node (node (lf 75403) (lf 210267) (lf 8316999649232908) (lf 75403)) (node (lf 25946305169) (lf 30104631320) (lf 25946305169) (lf 25946305169)) (node (lf 34141729974) (lf 7471478959269928) (lf 34141729974) (lf 34141729974)) (node (lf 8530729332999330) (lf 15347297047564) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7047339141565572) (lf 26222869534) (lf 12254120535076) (lf 7047339141565572)) (node (lf 14105727525) (lf 7471889128649752) (lf 14105727525) (lf 14105727525)) (node (lf 14651005453) (lf 17482441071660) (lf 14651005453) (lf 14651005453)) (node (lf 34154075366) (lf 31730778220) (lf 34154075366) (lf 34154075366))) (node (node (lf 6581132809) (lf 34143831624) (lf 12943195399204) (lf 6581132809)) (node (lf 8316454742345868) (lf 65035292) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 43603) (lf 15420053557300) (lf 43603) (lf 43603)) (node (lf 66975467) (lf 28369314866) (lf 66975467) (lf 66975467))) (node (node (lf 14433815) (lf 6556132301101072) (lf 16380514589744) (lf 14433815)) (node (lf 32932981413) (lf 34132745246) (lf 32932981413) (lf 32932981413)) (node (lf 38427) (lf 34143830088) (lf 38427) (lf 38427)) (node (lf 199979) (lf 12942919622664) (lf 199979) (lf 199979)))) (node (node (node (lf 18106885) (lf 205173) (lf 14318921359374) (lf 18106885)) (node (lf 87715) (lf 11565285265432) (lf 87715) (lf 87715)) (node (lf 5840189336398889988) (lf 30115188776) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16799287838884) (lf 14522126978062) (lf 16799287838884) (lf 16799287838884))) (node (node (lf 53302923) (lf 24445217838) (lf 25277579306) (lf 53302923)) (node (lf 23666707592) (lf 7473126079240216) (lf 23666707592) (lf 23666707592)) (node (lf 31864494733) (lf 33333734446) (lf 31864494733) (lf 31864494733)) (node (lf 55857) (lf 14527769911332) (lf 55857) (lf 55857))) (node (node (lf 21647138441) (lf 66711747) (lf 12116922753062) (lf 21647138441)) (node (lf 12869165) (lf 14043757704220) (lf 12869165) (lf 12869165)) (node (lf 8600134121530564) (lf 15418175026230) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 204035) (lf 28374562896) (lf 204035) (lf 204035))) (node (node (lf 9857679021583380) (lf 13218336499728) (lf 26355992632) (lf 9857679021583380)) (node (lf 48064167) (lf 7471889933956126) (lf 48064167) (lf 48064167)) (node (lf 113245) (lf 15420595673160) (lf 113245) (lf 113245)) (node (lf 205107) (lf 8383657542163468) (lf 205107) (lf 205107)))) (node (node (node (lf 37556871) (lf 13421542128656) (lf 6203739358644244) (lf 37556871)) (node (lf 30783396517) (lf 7189452077160472) (lf 30783396517) (lf 30783396517)) (node (lf 8106588688450694) (lf 12804923350060) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29152811) (lf 28361959444) (lf 29152811) (lf 29152811))) (node (node (lf 27560059533) (lf 30112040500) (lf 31717382200) (lf 27560059533)) (node (lf 14642600491) (lf 12803044293660) (lf 14642600491) (lf 14642600491)) (node (lf 32132931271) (lf 33338462254) (lf 32132931271) (lf 32132931271)) (node (lf 33484564181) (lf 14526159816742) (lf 33484564181) (lf 33484564181))) (node (node (lf 6203464102779016) (lf 11564209944592) (lf 14315958607910) (lf 6203464102779016)) (node (lf 91699) (lf 14595931543580) (lf 91699) (lf 91699)) (node (lf 126681) (lf 17070126832694) (lf 126681) (lf 126681)) (node (lf 202005) (lf 16795926849616) (lf 202005) (lf 202005))) (node (node (lf 8141339) (lf 13769702936592) (lf 16386960186476) (lf 8141339)) (node (lf 16524273195) (lf 17482168965150) (lf 16524273195) (lf 16524273195)) (node (lf 30257033937) (lf 34156419148) (lf 30257033937) (lf 30257033937)) (node (lf 222127) (lf 16239308101644) (lf 222127) (lf 222127)))) (node (node (node (lf 4758337233298133508) (lf 30115967000) (lf 12251945788436) (lf 4758337233298133508)) (node (lf 15828072088710) (lf 7049264343574552) (lf 15828072088710) (lf 15828072088710)) (node (lf 14871377054856) (lf 15418172404780) (lf 14871377054856) (lf 14871377054856)) (node (lf 28613165) (lf 29974151206) (lf 28613165) (lf 28613165))) (node (node (lf 21378702987) (lf 33337209914) (lf 11429459545124) (lf 21378702987)) (node (lf 31855040141) (lf 33330057244) (lf 31855040141) (lf 31855040141)) (node (lf 21273105) (lf 17479221931060) (lf 21273105) (lf 21273105)) (node (lf 65400503) (lf 16247771682858) (lf 65400503) (lf 65400503))) (node (node (lf 4974933053049678340) (lf 7469963909544976) (lf 16380513016874) (lf 4974933053049678340)) (node (lf 15718443571) (lf 7048440515153950) (lf 15718443571) (lf 15718443571)) (node (lf 56994505) (lf 17481639432250) (lf 56994505) (lf 56994505)) (node (lf 217375) (lf 6906325683415048) (lf 217375) (lf 217375))) (node (node (lf 19528687036428) (lf 17070922180624) (lf 19528687036428) (lf 19528687036428)) (node (lf 25953659565) (lf 7470929203451944) (lf 25953659565) (lf 25953659565)) (node (lf 6381115388755739682) (lf 14522662278152) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 221517) (lf 8596687921632268) (lf 221517) (lf 221517)))))) (node (node (node (node (node (lf 9739) (lf 221519) (lf 8315625259687948) (lf 9739)) (node (lf 19666394950670) (lf 10878086297624) (lf 19666394950670) (lf 19666394950670)) (node (lf 50689719) (lf 12529507523624) (lf 50689719) (lf 50689719)) (node (lf 117411) (lf 14526151952392) (lf 117411) (lf 117411))) (node (node (lf 27017941639) (lf 50415132) (lf 14313536385044) (lf 27017941639)) (node (lf 7661178405) (lf 13218607033368) (lf 7661178405) (lf 7661178405)) (node (lf 61709003) (lf 7472853885685804) (lf 61709003) (lf 61709003)) (node (lf 31871060140) (lf 29977296946) (lf 31871060140) (lf 31871060140))) (node (node (lf 27824823943) (lf 27431632972) (lf 6274522567693348) (lf 27824823943)) (node (lf 31859237549) (lf 30109882396) (lf 31859237549) (lf 31859237549)) (node (lf 30253883081) (lf 7471892886746164) (lf 30253883081) (lf 30253883081)) (node (lf 64868023) (lf 29976719408) (lf 64868023) (lf 64868023))) (node (node (lf 28635902613) (lf 6344751189086224) (lf 12943198544944) (lf 28635902613)) (node (lf 15718443557) (lf 17477337108510) (lf 15718443557) (lf 15718443557)) (node (lf 59093657) (lf 17482444741690) (lf 59093657) (lf 59093657)) (node (lf 202021) (lf 21510516744) (lf 202021) (lf 202021)))) (node (node (node (lf 6836920372497540) (lf 221531) (lf 12939163084814) (lf 6836920372497540)) (node (lf 15414813339792) (lf 10878090492952) (lf 15414813339792) (lf 15414813339792)) (node (lf 50690721) (lf 13218611227688) (lf 50690721) (lf 50690721)) (node (lf 27576869) (lf 14526153000972) (lf 27576869) (lf 27576869))) (node (node (lf 71179) (lf 30115970078) (lf 16789606033444) (lf 71179)) (node (lf 14107828777) (lf 14044582942744) (lf 14107828777) (lf 14107828777)) (node (lf 5984586549879670796) (lf 34150111276) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 29153897) (lf 14522132745252) (lf 29153897) (lf 29153897))) (node (node (lf 10884489741) (lf 14596229081166) (lf 14315683868708) (lf 10884489741)) (node (lf 14911036967) (lf 30111983644) (lf 14911036967) (lf 14911036967)) (node (lf 109141) (lf 17069857871924) (lf 109141) (lf 109141)) (node (lf 63085) (lf 16795918985266) (lf 63085) (lf 63085))) (node (node (lf 41758355) (lf 17477870311440) (lf 16378886672432) (lf 41758355)) (node (lf 16792832795796) (lf 17066630866974) (lf 16792832795796) (lf 16792832795796)) (node (lf 128733) (lf 34144878668) (lf 128733) (lf 128733)) (node (lf 216365) (lf 18280902664) (lf 216365) (lf 216365)))) (node (node (node (lf 39131781) (lf 201607) (lf 8388193296097294) (lf 39131781)) (node (lf 5263726381306497570) (lf 7048439709847576) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8036632798268098) (lf 7473128226723880) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27037223) (lf 15348102881294) (lf 27037223) (lf 27037223))) (node (node (lf 6047408653) (lf 28505319470) (lf 16790411339818) (lf 6047408653)) (node (lf 5372023466279846922) (lf 17482435828760) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8317833031813260) (lf 33334785070) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 41521) (lf 16247770109988) (lf 41521) (lf 41521))) (node (node (lf 28097979023) (lf 10464699887632) (lf 12943195923494) (lf 28097979023)) (node (lf 12866065) (lf 26893914140) (lf 12866065) (lf 12866065)) (node (lf 45639) (lf 14182029761590) (lf 45639) (lf 45639)) (node (lf 206089) (lf 31733938284) (lf 206089) (lf 206089))) (node (node (lf 20574972553) (lf 7471613176998928) (lf 32798468152) (lf 20574972553)) (node (lf 7664855593) (lf 14044584515614) (lf 7664855593) (lf 7664855593)) (node (lf 24418845) (lf 15421669419080) (lf 24418845) (lf 24418845)) (node (lf 214327) (lf 12939162560524) (lf 214327) (lf 214327)))) (node (node (node (lf 43855495) (lf 30115962896) (lf 8314801699702804) (lf 43855495)) (node (lf 8034429470852228) (lf 17477872408600) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132489) (lf 30109883436) (lf 14114132489) (lf 14114132489)) (node (lf 62248619) (lf 14523739169812) (lf 62248619) (lf 62248619))) (node (node (lf 14041896524426) (lf 26222881846) (lf 31724748908) (lf 14041896524426)) (node (lf 14642600485) (lf 33327430684) (lf 14642600485) (lf 14642600485)) (node (lf 8389164252632206) (lf 33340038190) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32943483573) (lf 16383598976038) (lf 32943483573) (lf 32943483573))) (node (node (lf 40708755) (lf 25807566864) (lf 8315629286219818) (lf 40708755)) (node (lf 5516420680164066322) (lf 34145344540) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 114375) (lf 33344810038) (lf 114375) (lf 114375)) (node (lf 214297) (lf 32804497512) (lf 214297) (lf 214297))) (node (node (lf 41760395) (lf 33336401936) (lf 16386939738216) (lf 41760395)) (node (lf 49641115) (lf 17070925850654) (lf 49641115) (lf 49641115)) (node (lf 15491736383648) (lf 34156420174) (lf 15491736383648) (lf 15491736383648)) (node (lf 209221) (lf 11288799365132) (lf 209221) (lf 209221))))) (node (node (node (node (lf 75397) (lf 217429) (lf 16236615331852) (lf 75397)) (node (lf 7821947101064334) (lf 12527360030744) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 66945719) (lf 14178781256744) (lf 66945719) (lf 66945719)) (node (lf 118435) (lf 16795907975176) (lf 118435) (lf 118435))) (node (node (lf 22722974341) (lf 58820124) (lf 16243068295188) (lf 22722974341)) (node (lf 6587436553) (lf 15417630288920) (lf 6587436553) (lf 6587436553)) (node (lf 8247326714725514) (lf 7473128763594796) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31869474988) (lf 55408800) (lf 31869474988) (lf 31869474988))) (node (node (lf 14177456430730) (lf 58818723) (lf 6274934884556836) (lf 14177456430730)) (node (lf 31855037069) (lf 24441805852) (lf 31855037069) (lf 31855037069)) (node (lf 30253882001) (lf 13769712373812) (lf 30253882001) (lf 30253882001)) (node (lf 33484826840) (lf 14526162438192) (lf 33484826840) (lf 33484826840))) (node (node (lf 14592728181394) (lf 7189176125509648) (lf 14317294481456) (lf 14592728181394)) (node (lf 25414690469) (lf 7470927861274654) (lf 25414690469) (lf 25414690469)) (node (lf 47691) (lf 33344812090) (lf 47691) (lf 47691)) (node (lf 197927) (lf 12941309003784) (lf 197927) (lf 197927)))) (node (node (node (lf 9703941) (lf 199017) (lf 6203875992292366) (lf 9703941)) (node (lf 15418974875792) (lf 7047752515075096) (lf 15418974875792) (lf 15418974875792)) (node (lf 35395) (lf 7190416297325608) (lf 35395) (lf 35395)) (node (lf 26511909) (lf 16247763818508) (lf 26511909) (lf 26511909))) (node (node (lf 37558923) (lf 12804414010408) (lf 25276530726) (lf 37558923)) (node (lf 22726658697) (lf 33336406040) (lf 22726658697) (lf 22726658697)) (node (lf 28105348749) (lf 30111983662) (lf 28105348749) (lf 28105348749)) (node (lf 29151793) (lf 15348108648484) (lf 29151793) (lf 29151793))) (node (node (lf 9575653213215756) (lf 30120429140) (lf 14318927126564) (lf 9575653213215756)) (node (lf 14910510607) (lf 25817541660) (lf 14910510607) (lf 14910510607)) (node (lf 6128983214411523140) (lf 15421664176180) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66975471) (lf 28371355704) (lf 66975471) (lf 66975471))) (node (node (lf 78361) (lf 25807576080) (lf 14317562916914) (lf 78361)) (node (lf 7664854567) (lf 7190140077239326) (lf 7664854567) (lf 7664854567)) (node (lf 108235) (lf 30120443988) (lf 108235) (lf 108235)) (node (lf 198961) (lf 25268637704) (lf 198961) (lf 198961)))) (node (node (node (lf 51718789) (lf 215421) (lf 12253580518420) (lf 51718789)) (node (lf 24338846373) (lf 15415751233560) (lf 24338846373) (lf 24338846373)) (node (lf 8036632797480068) (lf 15421661030440) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 28357218318) (lf 64868007) (lf 64868007))) (node (node (lf 4829408839209325572) (lf 66684462) (lf 16241460828208) (lf 4829408839209325572)) (node (lf 16105367230114) (lf 33344794648) (lf 16105367230114) (lf 16105367230114)) (node (lf 106063) (lf 27699223598) (lf 106063) (lf 106063)) (node (lf 65923827) (lf 14522670142502) (lf 65923827) (lf 65923827))) (node (node (lf 23798817421) (lf 7047339124469776) (lf 16240104992806) (lf 23798817421)) (node (lf 25950509713) (lf 58818588) (lf 25950509713) (lf 25950509713)) (node (lf 48711) (lf 34141727798) (lf 48711) (lf 48711)) (node (lf 197903) (lf 32804534388) (lf 197903) (lf 197903))) (node (node (lf 29167530633) (lf 13219141809168) (lf 16244152522820) (lf 29167530633)) (node (lf 10981448363298840) (lf 33336409118) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 58043085) (lf 7473270497516620) (lf 58043085) (lf 58043085)) (node (lf 210235) (lf 8313701114325004) (lf 210235) (lf 210235)))) (node (node (node (lf 9804456457) (lf 13421544225816) (lf 6204151675507732) (lf 9804456457)) (node (lf 5299825684777029154) (lf 13764315339800) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5912387943877871624) (lf 17478951397420) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65918635) (lf 14527765717012) (lf 65918635) (lf 65918635))) (node (node (lf 6316368399) (lf 30115982390) (lf 16793901000772) (lf 6316368399)) (node (lf 23801976485) (lf 12392068042780) (lf 23801976485) (lf 23801976485)) (node (lf 21274189) (lf 34146920494) (lf 21274189) (lf 21274189)) (node (lf 8742593090398388) (lf 14523744937002) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 11422411283) (lf 30102534160) (lf 8315766725174314) (lf 11422411283)) (node (lf 8527424343074466) (lf 65126428) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 126615) (lf 14044591855674) (lf 126615) (lf 126615)) (node (lf 215325) (lf 16799551514734) (lf 215325) (lf 215325))) (node (node (lf 12803069781130) (lf 17481628422160) (lf 12803069781130) (lf 12803069781130)) (node (lf 49112731) (lf 34156395550) (lf 49112731) (lf 49112731)) (node (lf 54885) (lf 66711776) (lf 54885) (lf 54885)) (node (lf 216393) (lf 12941578488844) (lf 216393) (lf 216393))))) (node (node (node (node (lf 75399) (lf 214359) (lf 16243066198028) (lf 75399)) (node (lf 25946308241) (lf 14039194286104) (lf 25946308241) (lf 25946308241)) (node (lf 66942623) (lf 6556685278144552) (lf 66942623) (lf 66942623)) (node (lf 124611) (lf 14522126453772) (lf 124611) (lf 124611))) (node (node (lf 27022140041) (lf 12391424747550) (lf 11429486808100) (lf 27022140041)) (node (lf 14103629321) (lf 7049676660438040) (lf 14103629321) (lf 14103629321)) (node (lf 10354461197) (lf 7473266202549292) (lf 10354461197) (lf 10354461197)) (node (lf 34288293583) (lf 29985161296) (lf 34288293583) (lf 34288293583))) (node (node (lf 2285640201) (lf 66683043) (lf 12116666900516) (lf 2285640201)) (node (lf 8315629705185420) (lf 27669322780) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 15421268398224) (lf 30115194932) (lf 15421268398224) (lf 15421268398224)) (node (lf 128635) (lf 16795918460976) (lf 128635) (lf 128635))) (node (node (lf 77335) (lf 17065016578064) (lf 14318930272304) (lf 77335)) (node (lf 32930883237) (lf 25811246110) (lf 32930883237) (lf 32930883237)) (node (lf 42571) (lf 14183106124872) (lf 42571) (lf 42571)) (node (lf 207143) (lf 11425714031624) (lf 207143) (lf 207143)))) (node (node (node (lf 18094597) (lf 205711) (lf 12943189632014) (lf 18094597)) (node (lf 26147) (lf 17063676492824) (lf 26147) (lf 26147)) (node (lf 100933) (lf 14044587137064) (lf 100933) (lf 100933)) (node (lf 64342725) (lf 28361956366) (lf 64342725) (lf 64342725))) (node (node (lf 40705675) (lf 30115977260) (lf 12117486886954) (lf 40705675)) (node (lf 23666707620) (lf 7472851201331224) (lf 23666707620) (lf 23666707620)) (node (lf 28105345677) (lf 25817541678) (lf 28105345677) (lf 28105345677)) (node (lf 28627537) (lf 25275967012) (lf 28627537) (lf 28627537))) (node (node (lf 21647138445) (lf 65126595) (lf 16792828307492) (lf 21647138445)) (node (lf 90673) (lf 34139040796) (lf 90673) (lf 90673)) (node (lf 32940337813) (lf 34150115380) (lf 32940337813) (lf 32940337813)) (node (lf 199939) (lf 31999188024) (lf 199939) (lf 199939))) (node (node (lf 11960332821) (lf 33323768848) (lf 16243076159538) (lf 11960332821)) (node (lf 10915271776429094) (lf 17479216163870) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 104091) (lf 66699456) (lf 104091) (lf 104091)) (node (lf 197939) (lf 8387367857063944) (lf 197939) (lf 197939)))) (node (node (node (lf 10228231) (lf 211867) (lf 16239310198804) (lf 10228231)) (node (lf 30783394469) (lf 6415395885439000) (lf 30783394469) (lf 30783394469)) (node (lf 52792967) (lf 34156400680) (lf 52792967) (lf 52792967)) (node (lf 12673603213496360) (lf 16383592684558) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27552717451) (lf 25817024052) (lf 16241729263666) (lf 27552717451)) (node (lf 88621) (lf 21218475036) (lf 88621) (lf 88621)) (node (lf 6020685853485732878) (lf 66682926) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 30722645) (lf 28363485222) (lf 30722645) (lf 30722645))) (node (node (lf 28093784713) (lf 15413601644560) (lf 16380511968294) (lf 28093784713)) (node (lf 25816291472) (lf 30117236764) (lf 25816291472) (lf 25816291472)) (node (lf 111315) (lf 17069858396214) (lf 111315) (lf 111315)) (node (lf 215313) (lf 16383606840388) (lf 215313) (lf 215313))) (node (node (lf 14863981684872) (lf 15418165064720) (lf 16383202090064) (lf 14863981684872)) (node (lf 21448140804120) (lf 17481632092190) (lf 21448140804120) (lf 21448140804120)) (node (lf 114383) (lf 17070937909324) (lf 114383) (lf 114383)) (node (lf 219451) (lf 12116139466764) (lf 219451) (lf 219451)))) (node (node (node (lf 4758337232222555140) (lf 14044985595928) (lf 12114506833940) (lf 4758337232222555140)) (node (lf 31052353159) (lf 34131172376) (lf 31052353159) (lf 31052353159)) (node (lf 7614145052117128) (lf 17066902973484) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 55909) (lf 16795911120916) (lf 55909) (lf 55909))) (node (node (lf 4865508142411944966) (lf 26222883898) (lf 16386952846444) (lf 4865508142411944966)) (node (lf 23264578189) (lf 14041341775900) (lf 23264578189) (lf 23264578189)) (node (lf 21274129) (lf 13218614373428) (lf 21274129) (lf 21274129)) (node (lf 65400563) (lf 14527771484202) (lf 65400563) (lf 65400563))) (node (node (lf 11422415381) (lf 10877016751120) (lf 14318928699434) (lf 11422415381)) (node (lf 92725) (lf 11566090571806) (lf 92725) (lf 92725)) (node (lf 23374361) (lf 33336423482) (lf 23374361) (lf 23374361)) (node (lf 210207) (lf 6202225919532040) (lf 210207) (lf 210207))) (node (node (lf 19528687039508) (lf 17070116871184) (lf 19528687039508) (lf 19528687039508)) (node (lf 25953662645) (lf 13217269045288) (lf 25953662645) (lf 25953662645)) (node (lf 58987) (lf 14518904167432) (lf 58987) (lf 58987)) (node (lf 215373) (lf 11701116228620) (lf 215373) (lf 215373))))) (node (node (node (node (lf 83595) (lf 212315) (lf 8317824282959884) (lf 83595)) (node (lf 30241272465) (lf 33325856792) (lf 30241272465) (lf 30241272465)) (node (lf 34141729950) (lf 15417366046760) (lf 34141729950) (lf 34141729950)) (node (lf 117349) (lf 14523468636172) (lf 117349) (lf 117349))) (node (node (lf 7048438653193348) (lf 13770109259806) (lf 22053679140) (lf 7048438653193348)) (node (lf 7661177353) (lf 15418167161880) (lf 7661177353) (lf 7661177353)) (node (lf 14649952781) (lf 15421662079020) (lf 14649952781) (lf 14649952781)) (node (lf 32139496654) (lf 31999213678) (lf 32139496654) (lf 32139496654))) (node (node (lf 10876100105) (lf 14595952257100) (lf 7330603494040612) (lf 10876100105)) (node (lf 6589011495) (lf 66608156) (lf 6589011495) (lf 6589011495)) (node (lf 109267) (lf 17069320998964) (lf 109267) (lf 109267)) (node (lf 66975419) (lf 14526162962482) (lf 66975419) (lf 66975419))) (node (node (lf 40185491) (lf 7048713514014736) (lf 16792831453232) (lf 40185491)) (node (lf 32932981397) (lf 6556683935967262) (lf 32932981397) (lf 32932981397)) (node (lf 63003) (lf 14183642995788) (lf 63003) (lf 63003)) (node (lf 203051) (lf 7330462296989704) (lf 203051) (lf 203051)))) (node (node (node (lf 37032581) (lf 207221) (lf 25270210574) (lf 37032581)) (node (lf 91811) (lf 6344752262828056) (lf 91811) (lf 91811)) (node (lf 5840189336935760900) (lf 33336414248) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118375) (lf 15346760698894) (lf 118375) (lf 118375))) (node (node (lf 7118946179815563) (lf 25007256622) (lf 13491876431914) (lf 7118946179815563)) (node (lf 23666706568) (lf 17069850531864) (lf 23666706568) (lf 23666706568)) (node (lf 31863442061) (lf 34139040814) (lf 31863442061) (lf 31863442061)) (node (lf 28615217) (lf 15352403632164) (lf 28615217) (lf 28615217))) (node (node (lf 23794622089) (lf 10464695169040) (lf 12942927487014) (lf 23794622089)) (node (lf 6589010449) (lf 14593515615260) (lf 6589010449) (lf 6589010449)) (node (lf 7755433910044820) (lf 17067442467894) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 205711) (lf 55408744) (lf 205711) (lf 205711))) (node (node (lf 5047131659050690568) (lf 7471475738044432) (lf 27966611512) (lf 5047131659050690568)) (node (lf 64843443) (lf 15418168734750) (lf 64843443) (lf 64843443)) (node (lf 24422989) (lf 17069863114824) (lf 24422989) (lf 24422989)) (node (lf 207155) (lf 11015017211916) (lf 207155) (lf 207155)))) (node (node (node (lf 39654023) (lf 12391421077520) (lf 6274108103346196) (lf 39654023)) (node (lf 6345029317903492) (lf 7259820821862424) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 102985) (lf 13766999694380) (lf 102985) (lf 102985)) (node (lf 28087851) (lf 14521860114452) (lf 28087851) (lf 28087851))) (node (node (lf 27560057477) (lf 30115981364) (lf 32791128120) (lf 27560057477)) (node (lf 6051088909) (lf 25811237916) (lf 6051088909) (lf 6051088909)) (node (lf 28105870991) (lf 34143768622) (lf 28105870991) (lf 28105870991)) (node (lf 33484564149) (lf 15352404156454) (lf 33484564149) (lf 33484564149))) (node (node (lf 7330463521249416) (lf 19339425808) (lf 8388196517322790) (lf 7330463521249416)) (node (lf 7933291059) (lf 33339512860) (lf 7933291059) (lf 7933291059)) (node (lf 111255) (lf 17482443693110) (lf 111255) (lf 111255)) (node (lf 205077) (lf 31730751592) (lf 205077) (lf 205077))) (node (node (lf 15481371) (lf 14044580845584) (lf 16799277049964) (lf 15481371)) (node (lf 21594305750042) (lf 7473264323501086) (lf 21594305750042) (lf 21594305750042)) (node (lf 30257029793) (lf 15421670991950) (lf 30257029793) (lf 30257029793)) (node (lf 198981) (lf 16376747056140) (lf 198981) (lf 198981)))) (node (node (node (lf 20573393543) (lf 33337192472) (lf 12943191204884) (lf 20573393543)) (node (lf 8104935117636742) (lf 15417361852440) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14871377053832) (lf 17067439846444) (lf 14871377053832) (lf 14871377053832)) (node (lf 28613165) (lf 28364587050) (lf 28613165) (lf 28613165))) (node (node (lf 27821153931) (lf 34142516282) (lf 12941584780324) (lf 27821153931)) (node (lf 25413638821) (lf 34135363612) (lf 25413638821) (lf 25413638821)) (node (lf 21271057) (lf 13219151246388) (lf 21271057) (lf 21271057)) (node (lf 66973427) (lf 16383600024618) (lf 66973427) (lf 66973427))) (node (node (lf 24333593235) (lf 17063674395664) (lf 16792829880362) (lf 24333593235)) (node (lf 7126927893) (lf 7189178004557854) (lf 7126927893) (lf 7126927893)) (node (lf 65385173) (lf 7473130642643002) (lf 65385173) (lf 65385173)) (node (lf 218399) (lf 7328538151626760) (lf 218399) (lf 218399))) (node (node (lf 81439) (lf 17483239041040) (lf 81439) (lf 81439)) (node (lf 25819444404) (lf 15416292300840) (lf 25819444404) (lf 25819444404)) (node (lf 118501) (lf 14523736024072) (lf 118501) (lf 118501)) (node (lf 210255) (lf 6274931663331340) (lf 210255) (lf 210255)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b283793b3c3762e381923b3a4160fa65e70efa5a9978c1920fa65df2428b75976cbaa97165d7270821d974c12a90965cf04580fe01347731dc8f8b1ef8f8a3e8d09a3e865cb28e887229765c72c38bcd40ad0ae40a8aa9970cdfe3818c39402d07240265bf0378381600c2e60de492f24b980196ec1927ee65b71af83b52a0c30e2a065b31c4837596bcdfa38765ab0b883ed601c0de0dd492f24b980593bca3e93b4f033ee8f01969e1b2875870e850658f2e68a1e2f24f8f4218f8d95fd0863b357ff37d8dee30e5077420907524bc92e37c8e1e2c297fd958ce3a38d8c398fec08e0c597fb00e81d15fdc65e8ce57ef28f8b9e2a04a7b28f8a81220c88229e490324089955faca3e29e46db0b486d95bac3ee3b2ceda3b255d70ee83329518405406e3fa0de414b0cca58d051c146005814924bc92e5fb4eff36f8dc630e492f24b8efe5ba84365ff4eff575901a5fe8dca3bf501b2e9892e36a901a5ff57e70b997e328ea5613bfd80620597ea38c97e20f08ba620797e68fa86be3bf83b64158fad24bd8062ec8daa5ff8b0a2f38b7a2e58b9a5fe97f657597ee205882295f97ea5ba83c238c8ba624b9056429a59f33c8e5595acb1a0ea57f31e4877151dcdea389504b2eaa59d29ac3ce07e841d24bca3a3b9902241283f62998a6a2d0892e2ba97f65ffa4065fc53072bb8a3a95a501b0ee8b8628e844695f84424c194762bb83322999016406909a4218ef23b28ede1008376968c22e0fa659f2bf8b962f3659b0f08e322e9833a1af87be3e8a5974268ef2101659322988f9425d09a425658f2e983c2101658b1af8719961cd16960c19233c9fb995fcb0a0b682e651da57b11083aa2b78e2595dc8de95cd0163f5d09a3f5655b2c6a55995bd086406656b299837a959d0164268ec9958ca66957d01a4218ede0fb655b10983420ea65570d283a9954c1e2098654f28f8dc23348c39952d0563bf4edb4268ed9951c3ee3bbceee42b8ed5246c91a2dd4d1f2ea8d1d950cdf294fcdca94ecafe387653722888d5124c07a12465332e7888229f652f3288c9e2b8652b3368d39949cc2a30480c213e652305981c1947cf6e3c1651b16b8d0d945cc6234365139368625943c1762dd650b333859d931c16616641d711fa4c5073c1ce00681d5941cc1234365032c683ad266cc9a336899a1406467301a46593fc47e93f4f3b31b8dd53c7ccba197815a1634bdb02d86561188f1e1388bda2f9848e937a4f53c7c4623c78f22422908e3c18f3a1238bde93d64ff0b4873291564fb1188c4e12387a23c2908e3e464f7056865616364f3106883593bcb962a064eb2c48e21939c17216864e3217893e21f64df3cd8f053f2d0523f264db25989822dd64d70b4a4d30238315933c85e2968879932c47e3048c22140802e1ba64c700a803a1408c161ba64c305482320674e2b0278a760c94cd70278cd5386ce1a2ae8e290f6ccc234343d70f683d601364bf3cf8e7691264bb2078d3992dcc2234e4e6b39a801192cccce16864af08c869192ac4661d786c9929cf5e1a44e6f39b8011928cc6a343497f3378b75227c86225f889d927c85e3168a5a21f649b11c809a1cd84cd3dbd08a3db64973dd90823cf6493218889d923c0d22b8507b3648e7f3f18e7e41e8db5922c0ca13e648713c84f600a8c1216a505b11c9059913c47291364834228f1d3c9c4720288c761324e7739d8f2591fcd0a91eccc63328b7591dc47231c8da2133801e1b864733c8a46f4238f39916c55a11ca46e1318bfe300a45991bc01600684fa30485a11b1c2c61b14f7b39f8f7991ac8620288c7622564673088d0d3b0c8620288c762264e873a18ec13cdd08a3cd64633168a5a36d4f734238f71917c46e00280a61b3875a13f645b13e899b00a85a1263c99a2d2898d3a6d0523a6645736886e5914c4720288c761314f0f4208f0d169cce205e85a5416cc7236886e600784cd2fece764168bf9913c6da1b7801e30184cd347cb962bd8bc9345cd163008d1d912c46a02d865613863d73a9822342b8eed087c21e00a82218f4e3d28f563db4e18db24fe63d38f68d528f463d78f6a3d5911c0ae32084e18f6cd6a356a3d9910c17233385a990fcc9a3308d493f7d0723f7643b2ea8a3e2bd8ae190dcbaa2c28bcd90ccbaa281890a2724e4705985e207047df3368d3d1dfcda611f877e1ba87da1f7817d390cbb221048ff3918e4230e48f323f8ab623c4cd72188a7631b889d334ccd63348b7590bc9122dd8cd2274642b2c583ad909cb160ec64234269015907cb8629883ea906d01a905d0863b764132ec8ae23968b75903cb062ea8a0e9028b4a2f14a032eb88a62428a02272640b2298baa28389c9901cbaa2858b9a2f164037c89f3614a9f41351ccda16a4d433518c1235063ff0e0a3fb3bb90ae3b163f72c683b10edc3be1ef43a30ed8abe0e863f32e983ba8fa63ef5579a9a1e49a318fac33a101416b058816a2dd63e70b486e18f8c46212463df02381c5) (ReplayFast.packedGroup 6 0x228a54d9dcc89a31989919dbc0ca140676b04983a19d9cdf2399676304983b19d7cc76924675b04ca4299d5cade0ec67530d083b19d3caa226a674b21ba4c59d1c3c28fa67432ce84019cfccc234464472bda4459cec0c215b67372e6a435961c1ce961657721c8b7e95d8a619cccdaa299672f0cc81e20dda72b95f90ad9c9c8a2078a72642b668b9a28a659c9cfda23667232c18bcd9c7cb820ba8db2299671b2da89959c5c08a04e67130fea70f252a70b3fc8ee19c1c0ba04e67032bc88720b9a64e2ce90719bfc13a9bec02e0c566f73998d2210389ae9bcd00a3be66ef07682559bac98602588999b9cb3a25366e302081399b7c03a0c566db3058dd195ce57229750af3bd900642b66d722889a99b4c08a22466cf3188e219b2c90e2dd66c72c28bc59b0c3320ee84019afceee100664f21c8a62250990b3fc901d641cb7e21ca64e298590364099053f5c8d23f58941640d90a64066bb0b3841d642cb0a64266b721ca1d99accc6e22566af36a8cea39566ab24289c5379cd2a26c4ddb3798c0637666a72c28bd50d3cb3a26a42d70d382d59a8cc9a140669f2c18bc5269cd4e269668b959837599ccb962bd8bc596ac0a231d84cd953c906269650b3ff89a593ecad638964f73728e19938c90a27264c72c488f62b58e21921c3ba98e645f2e68bc5911cb962f3642f020808a29f641f22197e95f9c9de33c89422698ffe3f955d736ea54d42bcba29a2509b2c0a671423cba6575508b2e197e541ec6fa41e5087150a4f9420c476917507328ea41d41bcb9296a506b2eba42d1dfc03a1df4e432ed8e41124cc5e124505711ea485414c5e2931504f11ea509411c46693d5043314a4e1266c47a26646c711b86c53eec52e911440b2e98409136c46613646cf11b86cd1b2c46e1b246d311b86d1138c46613844df11984dd163c46a163458b11a8589164c46a1644877217887521ec85e21e487f217887d123c462123449b118849926acba226a4a6728e8a65297ca3a29744032e98401103cba610349b32e889b1269cba226949af2e889ad125c462125448b11884893eccfba3ec4e7b4158e793b9d0563b94fe34158fe139cd08239c4ebb4208eb93e5d0823e54e6f4238e6d3f0d08e3f04f0b4238f093fcd0723fc4f4f41c8f4d3acd0723ac502f421902d3e0d0863e0503342690313fad09a3fa503742b90353e7d0ae3e74fb73ed90693f3cfb63f34ea34148ea13a3d0523a34f9b41b8f993afd06e3af4e6b4228e693a7d08a3a74b434138b4140fd0462d0503b4108b4140dd03a2d0503340f8b412aad0322aa502f40b8aa939ed0362aa401339e801139cce72004669b32084e711984e5101cba610148832be8b9e220658f2eaa58d9a5cb1a98d46db11f86d9927c0769274f1f11a8f1d939c47a939648b11da489910c47a910645711fa455416c72e41664771cba4751f7cc9a1f74d4711e8d45133c47213344cb11c84c9223c862223489b21888990b5ca4a0b544c311c84c1131c47213144bf11c84bd13fc47613f450311d8501166c47a1664bd32ea8bd12f3cbaa2f34bcb2ea8bc92f1cbaa2f144fb11d84f913dc47613d44f311d84f12a2ca3e2a24a7f28f8a7d2a1ca3e2a1491f21a891d224c86222448972188895272cbae2724bd72ea8bd522ec86622e45ab11e85a9167c47a16745a311e85a1273cbae27349c72eb89c5274cbae2744e672ec8e651b9c47e1b946eb11f86e91b8c47e1b846df11f86dd8f9c47e8f966930d2a3f5107cbb6107666b2c1a669169c47a169645b177a459901cb06901668f33ca1b922ac8aa2b8662733ca6259a2c4022ce89a99a1ccf224189419a0c90a264667f01f813599ec7121c5a24999dcfa23bc66730ea83b20c0a5cd29acbb629a65971e583364c150172bb83ba0cc8ba60b98a3a2e48a66965901599bca5a78b666b2ea8b9a2858bc9642d90a999cdf238966632e483be0fb665f36c97e13fdd0563fd665b36a8e193f5cfd63fa66570d283ad994cdaa387664f95c88d1992c16e0f757e32e497e10dcd6ea0dc664710a83a9990c90a98fcb9a281898598ecba60cc84053f6d0863f64eeb3ee8ee93ddd0823dd663737e8e25240ccea240663319f84d6855662f21c88dd06dc1b60134a6328e8a6198ac1920fc66272418949988d9362839915987cfda4218ead986c8a22364f5741c8f5619a66173ff8ea5978cb8e97866132c68e1d983c4721d257e30bb97e1982cdf238766070bb83ed980c74a980874d3a0c0124148e81980c09a13163eb2e9a3e997ecb8e06482660fe8eab3b68ea93b4cfde3b464b32e3a5f9408d0564084eb73ee8eb53ffd0ae3ff438711ea4b10dcc3862a58371971cbaa10aa5c51ddca962a48775220ca3e22065ff06489e2097653328fa53197ec1920fe65f72af8ade38758032bb980197ce2aa24e9fdd07ec3422ed842210783b20ea81fa97c64038a1855690065f30bfa5cd3d6cfba3d665ef41c8f5597ac2e60fb4a8328f8a81905cb920b8a5aa)) (q (ReplayFast.packedGroup 6 0x8f8691b03480ca27264e733385e693969173308c9a2708d3da44c06a8f858e3638858da43cfce3a4690b055863e163690738c8b920eea3ea3bc8eda3e890960fc87c21718e55a28cb0e10fa58d48fd24248f804d88fcb0e11083a9843cda21b860cb832a10e89386fe8d7621f01f826aa2861031c286f688760cb832a1021c2a23d832c6f21bda0c96dec9de2799b79a40ccc234268ff2c6a5ad9f1caea9f1416f0b3816e01368fb801a226175a335a3dc59e16a816618e64ab364a4a987be1ee8688d7287a68f317b809207468ef0a482ae26268eb008803e07068e78bca26216ca331a38c08205068df89785be80968db1d582d21ba68d729698a1a2be8d6a2b9ff21709fd1a2bc5c6a2b68d780ba26616fa2f5a34c69e10e9289a33c5c68ea58f3006803a0c65607005802e0c6533b4ce960606498f1a32c97a28a68c70e58135a30c03200da5c1a2fcc6a13168bb0648265a2dca062f168b331c84c14e9e8b2066818e4e968b34b2819659e68af175a215a21c09212f6367336859d891c11e042804d890c56612f620f5d3a8865da60fb83ea20e8c585b2890620f16e85c288760fb8b7a2c2173a20d82fe0fa8d9a2461c4a0bd8d9c70e1c2a10583ee36683e871688d68ab31a84c19dbc08e0c94b272e3819a0fd43fb326a76d0f9c3e62c983f9a29c096a28c15e0714a8b0268a89a27c09a0288a7d2cbcefa4028ef62e981e2228902e2cb89a9a25caf62e597eaa258a79a26cdd631b8a7da25c09e0c5689394b850194ccafa94c600b27e8192802688f023809629f4103046810201367bb024a7b922dc15e086420322d8202272688b86aa0a61bfa141a21c6be5e068839f688750b5c3ca0b5687f3a39065a1ec9c228a664f24189ad643c33664349a727c8906269a64da1acb9aa1a68770649f7da18c33a228a861a1cdbc634a99dda1bcb062888bd5a1aca1e2f453070ba9305a19c91e2dd686307aa833a0c84019f1cb7e21ca7c59cbc8a29cb4e973c38e953e1cf869626857a15a866a18a2c9a19c5b21729ff1a18c5be8016857889a856885685f16c85ce8bd685b170a335a15c5b67f468530b28359a09c09aa04cc72133501b0cc901a98e680f2df89066418d6a993672f037a72da01c9f295d67df2df894a6428a659eecc6a18784cd9afcbb62ec8845968c872298641700685a164bd09e395590f0cc97694c1cb824c158f7056864216258e717e8385408c69618e4f874088f85638e46e3d8571f0ef8b920fc54b3a0988e93b9c792905437b0b883790cacee63eb431f0ca801e0c753070cd8db24c1528ba0399029f7928a52c9945530d0963bc54b353084365c784464d094b26505717006813952ccb920ee8b0a205881e37c98f66398e329d18ef23be8eda4258eb20fc81926478e1e2e6a40636a8bc66438e562758a060378d7a954992d4a2d902a03a7de4a294b220794cd52cd902a03a7de4a2843611194b152fcb0a96b54bb0cc83ba2bb82e62e1a68a299901240982223baa5a210054b364094b2207972952cd90220394ba0cc8aee0b994b263f98e2998a4063b7991695f980552ed4b24d254b740d8ed552cc3ba2bb82e62e18b0a37e8e1e36a8a66404822298e54af2baa64d512c1e29af528b2e1843611197164a2944a0ee94ca5338b0a20594ae52c8ef23be8e323b6909640283f206494ba9828b9a9018daa2f194b639589d62818d52a0494bd5c5c4361118aee0b98b86a0d972a5c9881637c8b0a5c5673336aa6099c0c0de5bad6ea0dd66233b683ed638d34a0cc83ba2e18d16073992606489fa33ca7029eea62280f57175c5a732387571740490260888eea9989716638933a0cca805a13c8a29cb684ba008ed5a11c092070683f05c804d9f7e7de652683b1a182619f7d93e531a83e640a7de20697219f7e83e9f7a80e640972263a842e4d1a846a0e98f9a11c3360b98b860efa6624228ede36aa57e95b837629880d6037886e9319911a10ccce928683f64fa80ea0d94c5a0ec81665368370b98b8642368339bc89b14c1c7924c1682f2d28bc50dec7920de682b05985a1a09c08a924682321a8b75a07cc72374681b07a8401a05c0e2098681322881e226c680f58396122c2a666585680b1a181de09868079ffa74662e6803088a74552bc81652ca74620794ad9ffc1de10367fb9588e659fdc2228fa67f30f084099fbc09213367eb08881499f9cc623308c399d0c1e29d089ad9f8c1e210067df64f8aee53167db3f38f199f5cd3234b8c399eec9fa24181e21008ef23be8fea402894a35489ad0f3ce66348a7ba26c420b01383ce082841d9f4c3ba10167cf0648cf280b67cb22e8ae19f1ca5e64289519f0c8727ed67bf38c90359eed00e3c084099edcdda9eccdb20bba1219ebced60888ffe9d3e74e10067ab97f8d5625267a73058dd59e8cc6e223679f3678dd59e6c15e07067970d283b19e4c8a6271678f2cd89499e2c10a0d1a5019e1c90640d678302588919dfcade0ea677b0258c6e2266777) (ReplayFast.packedGroup 6 0x1d0a825a2fcc9634f683b0d2a23d98fc44291157e72418b8a5f9651f1d587463688dd190fc3d21076393037a8398dec4220d083b229aa5cd8d1ca422198b1a37c8ae18aee386806893e8de60d7218886a98f60772bd8b965fa5dfb21a8c262198c1a2849df97b5c86221a8b9a28789857b2c8622198b0628888e97b0c69e7adc7fa2165e672e68bcd796cdf27885e2b8e4a346146a2b9783c86230b8c0a2c08a7e5fa830e3755e033928b750e3c38e2b85dfb34e89c5776e0be84586f28355dc734e89d176fc5661315db334a919d769e8de8bb5da31a78859765c7e22dd5d8f27da7c5761dd7e8b985ce8b15d7f16c85c28c95d77a3d862946fce0a46f5d6b8caa076190a2e9756e00280785ba7fb5d230ef908949bcafe29f51df2c68a422198dfa46fc34a2b8514f0d0a56943ecc3a4888c3a43e926e47d9d2247791be966914e49d5d2330e881e49d526f7488c3943ed26e49d8df2788922243e914f208914d43ed0fa488881647d83c24478b92756a60a2bf9262757c2e64235d5b36a8dca4229261754c49e1a5857d750cb123895d372c6a609748c81649d5d0319ea2cd73ed20e21c9219245d24a48e887249a41ff07f89162725cb3a408d0a3318e65641c8a22e38af221c82e629899064048ffe2695cab2e58a7d5c6c18e0649719422caee4225ca305c8cda1685c8f07a84092d6cb5a7769e2a1979c8d227c096319889d715c59a167801a71558e705998e5721cce630e4fbb1198fb971fe51e1b45c770308135718c092a2f5c5730084c570ec1661665c3302484c570ae4dea495c230a1821d706cd921b45c0b02184c56facf163a380e96decc1234458e36389e0e757850e76958e36389d5214c9db1638c51a1429d69626c0c213f4f6732d858d06acbb22ed81aa1fe8f655bbc72a1fa4f633f6a619390cc9a13d4ab303284f115cd99e078935d06ac5727968e422ac81a928ac08204f41ab39081aa28a9d761509d3528ac1aa28a8ab21db82aa702853e75d4f1f03084f9352c0c213c4b5b70e9c2115cc1aa15c88527484ab306a85de15cde1a796854e7a041aba4e8ab215c81aa06085ae1bb849e1a586266388d4a2d69cb23599c8d2d6cb5a78686523619ec92d6cb5aa498f0a3d8a4ae7864d4b799817275685692d6dd967578d5e7614acf08b80aa03a4ab32ec8baa6db4a2b2ea8bb6115469302ba95917ec0c232684f906ac1aa15cc7f61fe8bb22ed883d06acbae2ec8f1ea4b8bae2ec8d4206a448f02b84e506ac5ae2d68f1e12386ee06a805e1228f069208f0a3d8a93e15c85fa71d4573035866e11885ae18a86267068d4a1a485722ac8cc22eb8bb22ea8d3631f96ee3ee8d8a76f897a73e82a228a4ab30358bae2b38baa2ac9beaa4c81ba09b827623e9d2e6de98996fac22a0948bb62eb815e08580a63308bb22ea8d3631f84e276f897aa1e46932eb8baa1a4822a0949be9352cbae2ed9c2a3529cb208e8691706cbae2ed9c32057822608780ca09b9cfa18f9d01123cf1e2d6866ea4f848e18a9c1a1895c332eb8bb2708a43e70c9c8618f9c7d70cc6421929da1708de021909cb1706e9567069caa2eb8baa7b28d8a6fae8ca7ad4d4b3308bae2ec8d49123cf1e2d681aa16b86ee72885fa7189bea7158c4e1238f069209d42708a94670c5c232eb8bb632084e202980b670881720895d432eb8bb22eda43e70c864a70881727505ca33c79ca22d65d5b2eb8bb6750c0ba0895cab0a49d41728e95671dded635c9ec95bbddc65bb9ca1717ccba1635c3b2eb8bb6191864e1949da27219c2b032815e0894f1f3598b5b06a86ee7868b5a3c1a4823c785e61789c5e70a9c32a518d527185c2b1788bae2ec9c2a708a92e02d8662a565c2b1788bae2ec8bb605c821e089869e0298842350875a7188c861394f1f78686ee06a8b5a3c18f362eb8bb22ed8e421a788520878f1e3509d413c7c5ae70a8f1e70886123549ca970adc3a1848d5277e58e3a51856d2d6c5ae1238c4e3158b595bbc0b61384b5b7b0861271541aba4f9c2a7638bb22ed81aa2d68bb22ed8f671fd883d390cbb22ed8b5b2d68e4106add5a2eb8bb22ed87fa06a869e1a5821e3509c76765865e5bb930906add5a16b8bae2ea8bb6757862aa559d9632e864606a821e71d815a6388242a329d7d06ac64632e85ae2eb8bb608a81aa6388692001815a3d99c7639d82260329d52a56cc8613869572eb8bb23504b5b2d6883da54d73a67481e24dc694f3408c39a52c15e0855d8fa4f9c2a1789d5e17ea94a76369472eb8bb2a51694b35c9d85a51ccda352694305c8d45607cf9a1eb4b5b2d68b56607693f127a93b2ec8baa62a581f1b587e95bbcbae2ed96ee078981d352cc9a35269373ed8f31a4ccbaa4ca692f3509c61638d8e21a4692b326a489a49c06a1225e672eb8bb605c80ca089476f1db9e66783853a75a5e232c68e252a9c70a89b476f1db9e221509d5d1dbc5321539d851dac76e2a98769a48cb122c6814129dc74a29d8745a47c05e))) (q (q (ReplayFast.packedGroup 6 0x2364a832c08a81a26e37689b86f28e35d2f74a9d2e2dd628b1e384d61afa2895fbcb022e7a89a5fb6b0b1358669ac1cde249b8dd5ac0c15206844e302d864a1386aff030855e0506253888a252148a1f9830e0c21c1a259a3eeafea3e85ca80b6aff17585ce8015fd38999fd2a3e67cb94ba7c9abeccde16765ff0b8908d26bc90627881e626ba61697f69afa6b9581aa4c2ce0c567ab28f8a46378639327fa3912afc13296449a32a689a240c42070818abe10c8b4a2d489ca2b6841d3fac90627881e22e381920ee8402aa48ef23be8fea3aca7a9abdce3e39969c70158c4224fa81f23288759d0c7da35157e30ef97e107ec1fa0f2a379338cce216865a30b9901962ee81e1d354c32c28bce9118b7a2e698ca630960233c99022088816207971262e98b638c9d5e52a9d3636a94c239564cb073a5b9472d1ca0d28dfa95c641f3ff82229d053a73708afe9074abf10c8abd258c962a714b172ba93a5254cb16968477b3388951075c77a1f681d693285a9269c8a2269680f279a80d2cbc9ea2cb4ee70cd8ee59a2caee9a259072779905abcce323956aef1cbaaeb3688de193ecab693e6ae736c9b15ab8c1e207799cdaa4c1e2aa489adab7ce3e9d94f573d58ef9ab6cc723785fd31749fd1ab5cdf63896ad302684cd96ccc62378438396c8381ab3d32e03798851b8ca4a29186e161cd81607a9871103ca0a0af440b03687960e0434f3ff8222078840e1028aa20d346673488665ab2cc923846823290a821a07e81e1d16ac7265898e2428a2da5ac47ea5a490321b8901977c10e90a49cf24289cd2ebcbae977488b2228a7dab0c97a25989c5aafcfc24186743078a7422a889b1aaec1de8e469670f0a9659d3c906078a74d9d5caba9d56ab70b98a65aaccc669246aaf170a179aaac09a0c966b329fa6b229e6aa702684bdaa8c4b61896a9f59582ea5b644ff03284fdaa6cc6631897e93b4c37e3b4a619aa5c08e0c66a934038f021006a7f27988a207aaa7daa3ccf68736a8b282a4e1aa1c33a1006a8330a8d0da9fcd2aa0c6a7b33a9d5a17185d28b14de72288de5a9dc3328ff8401a9ce6761f06a6f02e804d9dce7722626a6b04783060e86a6725ba781a98cb8e06683f1a97e3d60986a2ba8a8409a96cc4e1266a571b48be21266a5306383f19dde88e071556b276a7752f2ca062f252a72c38bc9221c88681d529f4a789ee27f95694a7d29e27992a53ceca7e3ce8a799ebc1e2241a7ae0fc6a3b064a70e98a4e0f3ad902526ac90626a48ab38388a9223cc662236a2f27e8196a8eaa2da93ccfa7ee6a1f2c1aa1d247cce224763978e5893e80954c3530a74526ac9e226a6a4b2b18e65a91cbfe34f64ef2bda4eda90cb062298a0e23b6a3f27d8265a8ec25e3ad8ff9a8dc2da72a6a332bda88ea73672b228a72952cca0e2298b0652ca591a8bc9fa0658cfa2526a2b8f5825da51cba6a516a273828e65a51c90607889e2a5184022a6aa2340c8ef1a87ca0e2f16a1b21b8daa81d6a170baa121a84c756318a51da83ce823cb664f27781ea9936a0b27781ea100a6f29936a0704b88f9953c9063ff90362a6a54da80c092a6067a72ffa7a5a7fc50222c8c9a27469bb2ffa9b9a7ecc1a30b8e12a4e5e0330b8c2621a9e01771cc1a2198c2621a9dc5a69c566a6969f702e8211a7cc696216675f028a75da7bccce16a69eb02684c91fac7321fa69e7026a985740c58633e9d01a78c49e1d568dba368749a77c15e08469db0b486e5a75e73a044857d366cd9a3758bfe38469d313c84f6033a52da73caf693ba6b272a4897238a42e2254b1f33e868a065a00d254c17a16a49472518b1e25450231279021a72c1de1a1825da71cc663328d09a70cc6a13269bf3338d09a6ecc1234248af22b811223d69b73008c22375679f07889a9392cd9e3928c029e769b302e8135a6bd59a21c9575a68e9a286e69ab3008c2237469a731c860270c69a382b836a7c5699f1de86e9a66c60634569970cca7e1a64c612345698f368a96da62cc063088d09a4bcba6a4b698731a84cda60cc72132697f36a86ba1d3697b13a804d9cee73a15f6117376a115a5ddd52127a73b9ce81399bbc0d69bb6973030813da5bcc72375696b11c8745a59c1de102696316187c1993cd2a993695f005801a08465932c18a0e964694724181e2100a6f226a678f2c8a78da4fdebe3579ed1a4ec8662908ae1a4ccaae2b283a99dfcaba9df657311f84761e2632b2b18a461b98789234e32a8cf8a5a83c40fb28e8b7e40c40f795c88d1000c0f600080f9a4bc3c29ef690b1d5874636886e9968c34604383a52afca122f28ab62af89ca2db841d4e9cb7e968533b4e9933998acb8e98a437b0cd8379a01caeaa0165772baa575a3dc5b6a4268c7020a8c592ac6fa92a4aa71c48aa5a16c5b2a1667ff0cea7fd8d1cbb28d168b72e6a8b5a3cc166a3c6243021a241a37cb0a982671f2bba71d124c462124505311e9051a32c5e6413504301b904172acaf672a6827) (ReplayFast.packedGroup 6 0x7eb85ae345a75e85fa1868608c521cea8b2141855a4c96937320875e232a935a71cc6aafe6937123a93632b542f0da92a34a88196066927d4a8d2a2063942d860c0d60e8a186825a18e85da17e0da893e2969579418c5ae015809a12f85061569326171a1e6876abea8598c8202b8cae41890663f08e8e21d819603b5327861a18285fa152a7188ca3209325affebeeafd9fa9afec73aafc6bf77eb85ae372abf6345aa69afdc84a2026bf3a6d8d19afbce1a7eadfaa06381965af6beb87988ca8766a6b87385c685e5fab4f9819a4b85fa7a9a9faa16c9fa5a9ac5ca16da1317ebdfaea0bc5ae34567db2968e0606381965ae642716b81cd7ebc5ae85b81ce7eb63f71cea81185be3f617485c685b63f786185b68675faf7eb9fba16e9fa90bfc1268fd420b0d0aa6a90983b20ea8a2604282fe08267932c18a0ea0ba791855cb1298d487b317887a9f6849184de15684d85127c26bd7af58b152a2c0a22a26be70658cfe25142bb1a881260ae6be322889ea26c6bdf2d8a7657b1cd5635c9ec5298c2e62986bdb2bfa609af5d0123ff9569af4c44690d6bcf2e1aab5af2c02a07143eb2e182e60fa6bc72c284362f56bc3088a7d107ecb1a07e6bbf10fab89973e77e7884a833728a810f2c3421088a6a0f2a5cd9ebc3ba06489e29eb6bbb9d38ed5aede9663bb971daecc1260eb6bab2c4a665ad7c1967ee6b170cfa569a29c96ea296ae72708d41a07cc72ac5400f312a81d001c00e001875e1b38bea1396abf8bca2a6195a07d909c13290968bf19fab09a17c33e0bfa5698d1e34648c685b05881c5a0ceae6685668b4f3868666a650736c9bad882d74e635cdb25f351bf2ec91bd4f6ccaa4f658c3630a135633c5c688258c72ffa505630e16e16f9fad62fe9aa94558b36d88db268c54c32b88cd2a2f4ecf6338ece52a94c211099013b3d8ce3b39901580cdfa94f53372288ba22bc8a3a0b98b869a2837636a8ec640a8dea3884ecf0d794c211184364a293365c4960299c833262f98d262c835e530928a99c960210d97120ee833211193362c28af203798c62818ece63058b3580835e530928a0b682e293b8dca62c58c74cd8af20cc98c69f894762cb58bf62f8a0e28598c63fa98c1530d8d253098d59aec82a99eeafa8d98e6588ee23aa17a85a8b2623b889a26616ea2154fde23a4fd6607063ab5d88ee23a679637b0d083b28de827e9ae623b678a23a79694e588ee67a678a60621288521e58792608995e1a58dc66338cf688ea1cd99ec84a214a1b18ffc0da2bba3fe052660738699e1907c01e1ba63e71499f118e3e2a2143a25d88ecd0e3318cc2678a7666795c23842a67a8e353ff4ff86fa1c3a2394ffe24a1c0a3594fec2d28f9880e1b953f765d881e67953c722889ea078a8314eacb86981538f27ba41d4dfc42aae253671069c214d0c05a31188ca296887a4c9eabe32b52fb17fa2414b6cc56175a9112f2cb9a2f252ab3788e21381d3c638188164ff4e074ff93c64df93421fe93f6381a9f211092da4aa4e074f192fa2d3881e4c9936639084f63818e654d9d3c6207938e4df93421fe9366135abaa8a452fb4fd93c6ad392aa4b6a4364fe52db4f1881e4e393aa38c88224be83c24df93421fe88529d192da3bc8b924238eda3e890960b6971e1f087be06085821aea6af18ca6ae1d36baf36a8e554d0d3424fe53e3052a676a5853434d093f64ea93c64b693e210d92fa4ffa8de2078daaa41938d4f8d3f64b68b0a4d08bce2e693e20738cfe0669fba2c28bce2e68d154dfd37e4f1881e4ff537f4e3937e4eaabae96692f9aebd3c620893fda58c3bea586bab1e593fa79692a9ae9ce32a5843b738c83b5ae8c49e15b6b9f9b28c39ae6c6321cd862dae5c0d213e6b932c2a66592fc346043a42571fcaca2ab83ad411cb9690ba9cd06cc1b206f804d2f7e4be411449b2f78bee71f8499721ca422918b5e2d89c85ae3e0a6875871286c6b8b2c38bd539fca5a39fa4cda95cf3e3c38f76a956b8732d85911adc60e1ad63778dda0c689b870688e63778dda0fe1c0a1218ddc7161bfa375ae0c02a0068135adfc2c60bc6b7b36486cdaddcc4e125690f1d7a90dadcc50e1256b6fa29a21e23b6b6b10ca86d9a7ca229a76b6710fa5d996fcaf296f6b631938769ad7c32a0fd6b5b02e88b5ad5c3420eca37a0f2c2820f2841dad4cd5a3f56b4f110a5d99d3cffe08883ba9d342072848205072c04200981c9ad2c7328f96b472c48b0a28c6b4300b803a0866b2f0ceab2d254c01600b83262546b3f0b383ddaceccf25bf456b11c847615a6b3734f8e659c2c94a9c283f56aedaba6c2a59a6956b3305c85a9acbc3baa826b2b1fc8859ac9c57e15b80c2140690f9208f6e1238bea1b3400331288ca000a90e21d416f0ec83aa02e808205b6b2305c8599ac7ca4a28f8325ac6cda21b76a870f0aa85ac5c742a7a6b1302a805608b80ed3eecc4a3ee88763f08f21ac3c2467c468fb00682197f4e8fa7f44aa32a58aa2)) (q (ReplayFast.packedGroup 6 0x458d4a3849182ad5a37a462918e603518b462980a463e0daa608e19462e35e60a51830128325384c3420ec8d4a65a91826559812ad5a37a1e3a31e8a5852278a4c1f20899e929ac82246648bb10b88ba29aa446a1b99b129ac8ba10b834297499b522ec42e0d08a6a22e9192465909a67548bb22f8bb6208881a10b83422c3918e08183b203f83ca3078c3246288ba90e904a384518f463904aa7e43cb10b83422c383b20f2abbd807c82267989d64df42ff0d082fd7edc50e8c8593700684cd5fcc3361af97f1645cdca93b58073f989495fec08e5fe83193b3c1ce7ed49a72698ecd40bc1e242b8e2637a8b2e40b8b329f8534b0eeabba9784f572bc98053b3d9526408ece2698f56645934a111a86a345a68e64959172698f5620897263b3a01e2e6ab4e9f694ca281993694da4066456537078833227fa72a96f601f08a89a63b38d166498cf258481ce064a01d64ce4ce9b483a163fc33207799321004ecf2698f56208972663fa446650a9363b394caa9aab4eae299365848b9a96858ff269881e63b8f56208972620598fe0f08446110928a9d196124d294ca99c8af63bc8ef62e489d63b68fda423a62a0b6836e0da992672aa406a2d886e645a53664d6a772ae8e65a9ac9a63d588225c9a446650881620798fe63b83c20cea936a8294caa799925968c9d696869e72e6ab4da4de836584684f284abbda01e89ea0467db3d5a6724a28bd19f2caf29c9c0de9c966b711d847215b65eb2e1a5e9985cb0ea2d65a328499266379349269c9a664064cb106821d8a0e48e9f240f72ba887227688a203d593b20b8801383c2e60378b16383a8b9269cf5638689a6110ab4e98f8b9a796994664a96163d58cf234598ea4d3a86e646a7a29ad58eb08aa4c9637c3ba07798e9269cf562c2a66626954cf33caaf1269cf562c298de2f38b9a2dea4463868daa58594ce64a99462bb82e6aad90124098ffe3ba89a692c934d269cf5691199460b98aee2c28bce2e6992a2dea6a6a1b8a12646993a269a281637ce1a36a8f5611184364a2a67237289d6968a61658594ce4d3972a637992a0ee8b92064906e9d8cee23ba8ff242a8cf29bfe78e39565a33d5928a99c89d63868dca10d84462c2a406a2da5a2985eb923d565a358594ce4d3972a637991a64e8af203782e2a1362833d58b0a9a9a4462f399462e682e664aa80664180de64e8a124d3624f3bb840588acb829684da3368ab49858e162150a12d880c73aa2c60db836a31e8a5850a89360db836a22a146a201836c50e14ca2813d5cf566534ecb3b283757c6df367c9850a7c65f0f7c38d4a8565d5f020a6fd64ce3d68e459133b29801003c06200358fb10ea76163ac686064aa293d5cf566525347372831545ac036012835aa4e4f8736c82ea9c787923e14f573868df23d59d426444f573b3a7da5318f564d19902205916a63e58db03788a207989ea098a61626c516b64089fe20897220f0aaba8f5a6393d5cdf23d58bfe305916a583cde245bcafe389516b640a7da372993e2e094c62089722757960d3d5cece45b916aa4d892e6368dc636fa5629d999021a08d229f58822207881664c972263a98fa07a84d63d5aa85636e93624b8ece636990220598faa79881e63a84f683669e7640881620169c78a6853a89e69376408df29f686a23898afe4a2885a207ab261cea812005811aa43c50215e687fa0d960d9f6de5a65265a32ba8a658d7c6be1e3a35d936ca1a264644f89fa06a195a2c98accbb2390abdea7460db13586be8a386de1b6a44e368a0da87f87168ac64cf027889186ec3ba2bba5a1102c3361024f8b2e4a5fd1dacf8a1da61af010804a0f7a821863c3ba997617f03683710dfe5660df61770f0aa754cdcb8e9eb501b03793352a4c3ba40647732a4877185cc6faade47d31f387d29366133330a515825c36a01680f17ebc2a625b81cd7c5cdea40a4e8741e8e8621f5f0735aa1c9706c076933542f0b1a90d4c9c02a070507f1d686e93a1c9220734db70b19c19314ea6a7ec4c3faaba1cd01bc06e50b85be16b932501bcc527eb85ae3a1aa6a41f8086159a24276fa3f691486ee1cd871e30f806e171a18e85fa09685ca176296907a410406f876a1f282ba1ae86e806e36d507f7c585c67c14e87afb85ae7eb8c6a76f8c527c4a9c6afda7d936dca5a36482c641e8db621f907e0668e860bd5dbf0219dbd50bc5ae84c85c6a1f4c5316b8c5250b85c616fa87f345a14950bc5ae314a1324c9c5d6345a185418e17a16fa141314dfae16babfe9d78c52a9aa1c231a9062026a826a7984c6875872a141855a316a1aa86ca15ea4da1c9418cc52035a0a686c83a250b4c53314abfe9d79fae16b906234593259f6cc6a1ce8d1a859cc223785327171a75e01580d616ba1da4c9873aa2ca9a2879abea141855a312a16632080ae860ccaea1f80f14c9c5c682ba75e876a7da87c506316b9061314ebfe9d79fae16ba17a3149063926873630f8c6a4184c5385eabfe) (ReplayFast.packedGroup 6 0x2e691be49191e2241aa229d151d328e8b920ef8e322e882e69988ed6088903642e8906434924646dc446a1a5167218a4464759caa11190fe0b690d29988ed608890b9452c1ba34351470cca3fd450c432a1aa446245513f10ca869445cb8ea8e510724189da2e3aa62066a70d43ddcaaa09a07543bc3c2a9f50df03e9229436c0de4368b1248150db218886603580de23d9205432cffeaf850bb0f0a99542dc8620b682e62a192691c0d14682f86fa1c0a0c140fe8ae269503b1c2a1a52a6e2368c285b28b540fb03ea31d277cdf23098c1aacd40fb43c8ba240e80fa2a690c6a28843e48389062778cf24448e320ef903e911921940fcb8a28e903e3fc894221ca86e4814a9b2a6913a0d0a3452a6cbaa47791ce078aa863be900a3bc83c238c90b648389062788b8a2a650b738c8baa47791ce078aa863bc90960ce83c28d18ade98491129018daa2e4920642cce5635493c503ed03a03eab4e2e69e5a49240fb2c2903a110ab8aad38b5242c8baa47790f22e8890642d9e5a38c91260ef80fa3bc91569d191e542de63e796926942cc04200d83429d4841e0a0821940ed0f242c90b6485903a452882249a503b43c90b242d90ca43689062488026485804a0c68baa1ec8ba20108a3a2df903a10d844644181c642e83be0b989e2064a5e27e58ed62ef903638ba1ad40ed0ca2df8a3a43c90b242d90da2418ba29a990de44183be0b98e322d0903a3baa56e98a8b1642e8a2244f50df43c90b242d90ca4368026485804a0c68822449882238c8b7e28e89062488ba23098c0a0ef8b4240e8eea95b8d0a0b98b7e2bb8a620efa71e0fd8b2624f89a684787fa47150db437882244050cb43c90b242d921643d90ca43b90da43750f74529242436c4369cd50cb43c90b242d92164368026012831a1ec90ca2e6a43610d9e0d432caee2c28026010914244590ca07184360d483be0b99f7e4748ee606391b645987fa82950db2c284469639142208924942dcb0a44e90ea0d4921644491ce48690b648390da431843296350db2bb83360b983be218a6624228ede36aa57e3d5837648180d6931501b406920542dd2164868a3a43a91120b98b860ef804a009831a2e8890642d90c6978a7be3b550b724882e63098c0a34289de33c99068498a2248150b343c90b6776921648e9e0243d90b24368b829eb5e0348e8baa8969e01496c9da496625b0ff9169780c04201283fe1ec83de0f08a4238c9e022de923e435523b48583fe111a86e45a923a440516b2c28baa45a523b449926a6419239776cba20f0890643a9dda3bca639776ce3203e9216486523f0cca94542dc3c20ff87b243c90b6078923e78390ea0cc89ee9f88efa4028eb29019dd9783cb9a2c28baa290804a01083de780916b37c881e45a523f42d83c2009804a010803643b83329f892164458ef248f93472e482e698850b70098c260128042302803642d90ee783a4460c69116342923e0b99016394a0ad42dcb0a2e690b64d190c542dcb9a0ff8b0a2ea87b2290804a010a43611183de48590b642c8e06780a7324055e0f48384464325ddb48188a203789b235982614d1ca1e2f1525b2e28a3a21c8aeaa4b84233f990122508e5229742ff10882fd495c6be83f4a9b2e890322a6a79d494d08a493cdaaa37521721880260129caa4d1a075446cdfa4464a872bf8dca2a150f343c921547cc82a20b91690f4cbb60f4a821475cb9678350f343c9255408c7fa408514782f9dda1bd86fe896511b2ea8b0aa4e4c3f30fa14143ce37a493911a496914647592522ea94be4778daa40590f1475d25a451a53647c91d6446a37a493a83643c833a0ef84063bc8eda99882da95e9251496c822496657b2c6a57994dc816496637b218a37a372a076494435337e83518dee31e8d7c862009804a72aa63e0c543532ed8352a4e631f30ba29730d8c0a3098c1a43e60db2baa65d2d5cb622d58ae1807db5a34a99ad800c7fa2695fef17fa2017f3c3329f25e2b1fc8d15674c19a06393e966dc2a207359b3026873612f599331188ca70657e722888725f9596b31caaed606c85a09e841aa7d54df32da8f5463c8224638436679519302684c5463c3ca20899e5307c7fa1d343cb46483ca2e6a66a90d99b90f2d19246383ca208937230799be67a99ca28ea6a638c8b8227e8cf258f8a0e0ef8192674919b2e8890640d9805464c3ca20891924dc89fe67aa43658f8b9a6728cf2064a65a9f151972818bd1464e44620899dd463c81220899910dfcaea0df8b15462c326005a8f9460e0027f385b27fb504b06681964af4e130ef8af221c81920b9907110bc42e51e80de606442f03680e253743cb20899e608183ca10b882258fa86a6748c1e38499066724e13a1b99bd307d9ea41299dd0f2c8220f294ed29ac7920b8a0a122ee60e98043cb20899e629a88ba0d0881a2088bb62c3a9fa0f248bb208919a22e882246781f922ec8ba293834210b8812206882229a8c1e0bf8b1a95aa01e0ec86da)))) (q (q (q (ReplayFast.packedGroup 6 0x3af889277a807a00142f728f8a4a02087320c940077799cfe035885e3f29be22918a36292884e0d99cc600187c61c886ea781875a9278a5a0f1819224d82fa0bd83620db800a139a69a3238c8a2aa8fde2369249001c4d22b18aca1e29dde1d780060b186c63a087b202da4f272047232918a4a1f187261b943c728fa49e296893638182ae77b436728f8a4a0209f8503ac0522249dea01e8f163a38f063dba4821439be228d8a3e6fe80ae7f19bea03a80ee731835e2bc83662309de60c7873e1c89e06777875e85ca4aa13983c63228e7a3eb8e321f048933c58e8e2249c367f58a3e35b9ff66fe88e29b49df225a8d6a77d5ff701a850e28f8a4a02b9fc66fa80ea731835e0c65fc708b9fc57f5c50e022809e6fe9cc602b836a6fa80567f1c2467209cfe2109dd535bddee3609df1224cf1a3ed850e2249dee35b9df1224c09628f896e77c88923209fb722f8cad35bca3e2278d6e77d40530149f973139df1014eb72014805e01c9bfa7319f9673f46e31bb86f21b89ddd7e9c07e2908a4a057aa6d7e5ca3e2929f870e583197d3dcd60da9c056fac512017870a0da9beaadc542f50b8e897d0c5ae16e9ff29269f857cde33680185c68b25d5ba9e9d5a16da2e57cbea7a8c95f277c985ca17485b68865f277c69fd616c9ff57c6c5ba1739fc57b5cc629ea5e0f2ff8c0234e5e0300d804208447032a987c61c05dfb2baa5c94d9c2da2c548432148286106844a10682864d988521158b0ea2d88425a89ddb5e79dc766a93ce6379b49708cad639889c5210c84238958df27e98dd2a9dc222a9a0c61c3a1214ffd3fea2650f359490f269399624e198de5d35db300b803a0845d979758bc5718c836a89883d706c93e2b358c398584491a4ccba1968691210cdfa37c88411a4c69291c858d1f9c7e676554af15885f94e9c2d20c6518346093a688885b688453a717285be8b151d77e998c12a7ca9e8d38d6a8d44a9f3548d5a8d243d31a283d109dc15e09d89c20328219268ca9e2684fbb0188fb9000c062000511b22891d52b3c07a44640570158acd03dcb7e03d49172bc891521ec07a21e42bb10e82b9298caee29850472bd904549ece0a9ae51d329291d121fcc5e21f50ff16e90fd49bc5f2a1043cb10d83c936dc70636d526b09da8a5499caeeaf3524b3169c19490c086abf523b77180f948cddfa03e491f1879c6105ec17a2474ce305e8ce147fcb9e4e951fb83580f947dc696a5d4ed32bc8ed1479c68aa8b51e32e8a54d477c016a7551d72baa80d474caca8ca51cf2df94ad471cb96a8c487f01e887d46fceee98a519f9af8502033a48d45ccdf6788516b2ff8c1637d960d455c3329c951430eeaa5144ed5060b9965544cdfd218e89a5449c36a03c511b317a882124510320e918e21150ff190815a3d94e9743f8e964b650ff01a893a08d81a143cda4e27e938542de13643c90b684b50f3147851a7c6488b2e78889435ca267998a2d42dc532856509b42690b6900854e1529f2d42dd09a7c9a27a154a299426d09a42d851e1489f4d42dd09a7cd852e8c8509b146852a1499f4140ed09a40ea252146852a88b509b426a9c614c85428a1509b87ea1f6153a20540ec50a1459fb53facc028594c57315a91d2c8e1ee2c88d56357a1e52c8e19e353a1992a4c6fe40e464f193a16a191a151193c64e18fa18929fcb1a109a751277c326013834642647731af83c20ce879297f8a922c88771245c9ea9cb43d3063825d0d4d7ea1d08a7d03ec3d20d4891603e91322059155245c35244e83d327789160f49231245c9de43f88168c790b644990f23098c2e3028fea24587f21fba436af49172343a35e4718de221590d633d868a49a8db28d550b70cb833a44691e53fac9de43f88168c791260d490f2009804a0108036245abd2ad38216435910248581e242d831a81349172188c263028b962e6924a3428cf23fa90d6111a86e245a1d9406c446a1b49df03e91fe8c790fe03e91ee0d4916aad38b4e2774bbf2bb8b863bca422493aab50f4d0fe3098c1a37c8d3eabd435345090fe8c7835220890d60d48c0a309843690d8b9a342802601081c620891d296091250d4c0fa47b835246f90ea4318026012804200d9112485921a0c682e6086919d0d4d0c643c89ee2c2835247380fa47b8026012804210a90ea485831a444833648682e6406a406071920e0649f962ef83d238f9231406d0ea4318b0a406514343f80fa45091f62049221450c0fa2c2843296391d2450923220b91ed450c4323028c262c2a58e34290f22188c1a2088d36a1b914276c8cf28f151d3492882248351bf0d0804200d821a90f519f43ca04a20b81e646749b30988d5e26c516732aa619454cb9e49b50b70b890b6471514b8c7886221a8c263028a1e7b58b9a4528989448c3320eea81943fd22a03e91fa2059279437c44691140fb03e91222e483be38c90de43c8ba23098c2e2908c362198c1a30290fa49e882245491664998a3a47490fead38b0e) (ReplayFast.packedGroup 6 0x70d9df23129de201687221cd871e7319dde296907a0f19cfd016c0067559de61b99df2778805a775854e2ab8ac638880ae70d848e77a8b5e2d18c6a77d8996174893e62484a664947230019d56779819e1b99e067788aae2b18e2202b9c361239dea0218b5e2d184ce1869df626586e224f9dde1be9a4d1b9ca4628f8ac62ab8c721ce87210d9c0067558a4628f8ac62ab86e60d99e061cccc721c8ce2637743671239dea0679cfe0d99cc62968daa1b98a3e2b18aae7788e221c846e70679de60169dd602b9c3673f8366731848e77a9df231280067558a3e2b18aae1ce871e7819de23889dde296854e41e98a2927849e065994102bddf21239dea3128006755819e0219de6185a3f678180ae1cd871e1b99de27319dde08a8a5a01d8e851c8c71269846e70019d56067808677986168fd9e0677c848e77a8c4a28f86ee1cd871e7319dde29680763648e0639f829a2319ded123c006755819e0219de60169dd611c8a3e2b18aca2ab8ec231d88e277b86e61859fa69fb84c68fd9c821c7855e04b8e22090848d1b9ca3e0019d563b0819e2389dee31da75e0219de60169dd62d78ac62b28b462ab9c36264824e186a5aa131a3f61c7855e04b8e22123dde2777878a767875e4e5419f7789bfa77980067558aca2ab86e673183ae0da9df21c8848e70d809218581a6067a3f653e8712781448f1c89df20019d56779805a775873296a861a12347330169dd66fe82461c89df20019d5677986e6731836a2ab8aca0eb854a2b09dea23d8002232893e53e9df61c49ed678147236fe80067559de61b99cc60da8aae2b283ae0169dd61528a3e2b08ac61ce9e0638895965288a5a1279dea532a75e3b081a623e9c3625a85d277d46e728f8a4a02687360c946e32918a4a1f186e51adc49e26944e714684d31d7984d125c27aa6c436f09e817d069ca3e2b08aae23d88fa25ba75d02bc05a7758006755a7ba77d8d7277c406328f8a4aaaa405b0019d5612580067558062016a202779405b0db9bfa0019d56018a826731805a141855a7679de277c80ae32081a677a88ca4498e8a92084e61d6875e91d9ddd069c0ae0019d56a099cc60168a3e3b0a5aa22f86ee1cb912650b9ddd018c36e0019d562b18aae78184d206985061569d9e7789df23888c460188c769269de5018ddf23209bfa02b80067558ac22ab9dea23d80622328cae41790669208e8e13980f21e4875e68f872a77741a70019d566fe8ac22b18aae9149dea7789df238888f615581a5134dde20db9bfa731805a0019d5628f8aca2ab836a0eb84d2141855a7679df202b8c82311934277a8ec222fa181134c36e6fe836a0019d5628fa45277a8a5a526855677c436f0019d56159836e13499b277944d30018496755436f0019d560db849717f9de50dbdcc67788006755856628f8ac62ab9dbe9148bfe31c9df277a9e063888a5a628852a3c79d9d0d8cc82138419f28f836103ac8ca3ee40070019de1027c62626940070019de501cccc234f405325ea991001dcfe01c8006182829e21586ad001c07203a9c3601a80066fe853e77cab763c58e8e0279cc60da8056014409f77c9bfa02780530149c81027ca3e292ab1201588ca0d79dea0278319001c07273f82aa2159df20019d9e01c94ae77f856235386b677d407373f9dd601c9df20678d8a77b419f067848d0d8c8be23288ce77aaa6677b419f188897a66d407370d806a03a9dd614c85ca1228f123e687ae77c9dd614c80721208a3e2928ac22b18aae0d7819e6fe857e0da9cc61cf831a388809e77a88f6069c8ca621419f0d79c360019d9e11d8b662d78a4228f8a4a030819e0699dea022804e05f827a9c18e06238824e77b41a770d806a03a8532172848a3c58fca0019d9e28f887a41088c677d9dee0ab8e0608c9c82a458361067c366731835e01a80ea14c85ca1228f163a682e69309c8209e81a606743633579dfd069c41aa57419f01a80ea14c85ca1228f163a6a4c2720800676780c211d8a42292804e9c1814e06781a6357824e77f9dee238a91677a893e77d407303a8a3e2b18aae0d89cc601c836e3889a620b996510dbc36e775849677c42f718b89a501cc3620db9dd614c9cc601c80ea77c82f6add436f0db9bfa03a800676794ae1589dfe77c85421349ed63539df5134cac62ab8e2261044977b5848f35c9df50dbc36273180ea2b28aae035836a0eb836e2b18aae38895010dbded677d8d6a77c436303a8a3e0c7835e29283260209bfa14f809e77a8c5e0be9c3601a84960bdd81e3c440eb1bb870a1c386f27319e067779df215082fa70d8a4a38a82f677a80ea6fe42fb023ab1d03aded677d9df223285d6706400713480061bb86f21b891d277987c677740077e58005014c84273f4007001875e7778a461d68a4a1ba87c677940070019c360148f06920850e1209de61348ac62b29df2320a69a12380b66fe9c827e9826a95c915a15b884a18286ad001c0ea118850e0148f163c1a4823db8f12)) (q (ReplayFast.packedGroup 6 0x1ec801201a84821ae87461d486ee16d848e3c1a4823cd8f163a6815607b847602b858219b8182164874e74f459319083661ec801201a84821ae87461d486ee16d848e3c1a4823cd8f163a6815607b847602b858219b81821649cae1d3cc9a0bd86d32918a429f9459300484821ae874621383661ec8b621069c62126c41a2138aca2d18aae126827a0a283ae2f18451126c41a2d18aae765845507bc6ba2b18aca1e281ee18f86421b441ef1ae8ac62b2878a05585b602b8f661638be61649dce73d9dca31881ee08c86ca71e41ef16d81560688922a4040131bb81ee0049cbe0b1849a753863e1d788923de86ce2fb8beaa3da472164449b00481ee1ae849a1c8dd923579d81126c5b6160866e060849a03082f6136ccea3308879126dd821539cbe19b8aca2ab9bf60eb857e0daa92a51e864271c401307b86ba16d858219b81822918a422b28aae11c849a1368be2004874e7a58c723268c3a1ed8cc20eb9f4e18c94a9004c1ee12684da2f886ee2b28aae1ce80121c88c9a1ed83ae1eb47b71578f1d1ebc6ee2f8873a1c887ae1d685b61ed87ba230836a72e884e269849e60548c308c85b67079bf236482c61b38f6e92947bb153854a70547b752a87fa53647af16d8ac62ab8e421278e22634472308c85b60558a3e73a9ede0198d921c8858e3cf8f4641d8e9a06889229d7a4627ab472332d8721004c73a07b849a1368be20d987b61ee87b216d815628d8a3e0048c5e6f99cea7b782c6230875a85c8f7a3d08f661639d3e7b48cbe106861a5c498ca9fc8a56a8840131ce87b21ae85b6055846a71a9cae72d80660b18c9a1eb875a85c8f7a3d080123d9858e13a8cb221e4be311c83661ec86ba16d8156160846a0608b662d78a422928642230875a2f8873a322817e71a9cae72d80660b18c9a85c8f7a00484aaa5e401371a8aca2ab84fa3c780a60eb9bee004854a0da90e1322cb623179d3e213841a7184c5f16d86b6a4a4c5b10684512f8c4722918a421d39e9631c8c9a30e8cc2233de7e35c9e89230c7ae7a583fa72647af1eb83fa1b29d3d1ebdcae1ad8e41136c3661ec86ba2b18aca1e284da18f864276d86d371e9cf61b2c84e93c44db07b86ba2b18aca1e2849a1bb86ca146875e1b487ae2248f7aade800a0b184da7398f2291b94dd224cf2a3d088371648be6a3d47af1b4875e16d858219b81821bb87ae1ce863262d47af1d79cee7b682c65378f3e3dd8e761b38bea16446d31d784721ae85b61bb8a462908c6a1b487ae3308c3a31f85923c88f7291ba8f62fb86ce0b19cd61ce9ced1ebde961ce9edd1b4cdaa1d3861a36a8ac62ab8e2263b46cb16d9db62308d72770449b07b85b6055864602b8f3e39d849a1b29db62248d5677246cb146875e32184dd164c51a1d784dd12ec4ba34884721608ac22b18ca61b2861a721449b12686ca1868d5e3559ebd126c49a05585b602b8f463cf8cba24ba452153815611a86ee7389e7e7a980660b1873a1649ecd126c49e1579c7e12646cb3579e7d126c5b628f928a3579d3107bc5b6055846a1bb81ee759849a32e80ae3cf8f467349e5601982c61ce9e721ad8592797a4521868d5679a45933648f762178c5a3a08bfa31f9081126c49a16d815611a86ee7349e5679b80660b1873a3269e721ad84fa13d80a61d6ab7a3df8f7a3a08f422fc858d126c4762918a42191864279b9c96326a92a12b8c3a7988cc235c9e690f1cb62a9241ef75983661ec86ba16d81562b18aca795878a76b863e07b8f662249e6907bc63e79581563d18ea2744884e20d83fe1069c9608c80b607b436716d81560d983c61269d667349e5676b873a18f9e7236da496162449b0d985b605586ee01a849a0b19cd10f1c36616d81561bb83c67349d6601982c6126c49aa9585910f1c36673484820d986ba16d815601982c60f18f7a3d080ae2339e6d0f1c2c601985b6055846a1bb8db61b486c62fd8bee1648f3e39c83c612784aa795a3f679c43c71d680a613c43671ae85b6055846a1bb83661eb8f0612386ca01982c62338db61b486c62fd8bee1d6875e1648f3e39c80a69a883c5233c46a3df8f7a3d0ab86164858a32c8bf218f8e82029887a76d9d4e230ddca224c61a269487b2918a4211d8c9a13e8c3a12b87523189d891b2c6ee16d81560d987ae3c1848e2918a427359cbe11c873a1b28f7a3d0ab86164858a7398cb218f8c6a7308c9a30e46cb73b8d921bb85b605587ae3d7a4aa1b29cc21d683fa3909c6a141864292b47af3cd8f6e164858a63d8bee18f86ca1b4875a0b19c6a0fe9cc10d9c36616d81561bb9cea7a582c61eb9d921238f063cd8f6e1648bee1b447af16d81561ce9ede36d8f7a3d0ab861c8dd3e7b4861a2139901123c06a14c84890f1ddb6774873a753436716d815602b8d5e3cf8f763c386ee0d99ce279f9ece01982c61ce86d27608be214ca3e10d9cdb63579ce1067c5b626940af1919c5d016c39674740070019d56779819e1b99e060d9848e77a80ae) (ReplayFast.packedGroup 6 0xad846c738f968258886c620796591b1cb4e38f882256e8332af492ca37c87929ff8ef695fa5be75096751a4d64e38f9642591882256c83c22d385faaf492c2aea964a63f961917ed6525a888225a88e3e5a195ce966881e59a45f70ba969917ac3be2e391e23b5a5e5164cdda1ff98b2848458b10e885914ce52e46744e32c28e25137cdf245b831d136d85a1af98650cae6620ca83b50f8c3e28a944d32bd8f3912ecb023ce449b9a78449123ce267888b0a114448b195865e8ab4483189a856269446f31a8c622a94463198865a81bab328b644077ce852e8cc43e3151a1fd0dbca06242a6ea9a041ef10fa769053ccf2582409f1afa359019c41a0a28455002c00a01981ed002c09e00280060538d7a019a93d0d9c8e29b4409f027806617287210d8c0b6a8342f31749e89067dce67b68a5a7aa409f0278066a4f800a49b8005053c5f6269410317c89a502bc47a2918a423338c6a30e409f0199ec5022c5220d84067019800a001808a79585f635e9e69022c09e00280060199e5617a80ad019c00a0018cda2b18aca022848204085ae1749ca28d985a21f287da00a814e7359e8a7269e7e78e84da019854e11b82c676d878a19280b60d8875e45eaa0d040c08a0028006040815717a89a5040c08a269800a00185f223340b3146854e770408b02280b21d1800a1f6800502cc66e002800611e808a1d5809e060863a1b48c9a40e8c7e16b86ee292a942a42875a75c848e3c1a48202c84e276d40b34219c9d022c08a141851a152853275385fa6fd408b002800602785ae1fd808a1d48a4629286ea1d6a9421bb80b21e88f923e68f0a3da848e71c9d4e192a4ad02cc08a0d98751029c02a351408b002800602787f61fe85f616b808a19b86ee1c980a615b903a0408ac62b2878a001a9421238f063c5a4823a680b20548232068984e0559daa0d89e41055c92228f875e772893e76e8d4631b801a92440b32b18aca1e29c921349c79029c00a001872602787f6a5087fa17d85ae02286ee3268d4600a814e13e850214181020299ca635c9c9d029c48e3c58e9a0018cda11e8a422918c3a31b8232068815602c80a678f4157739893e73640b31238f163a6a4c23c48f9a3c18f6e118875a0018cda28f83e20b186c61b38bf63658e821f080b23eba54a1018d3a1e788320b99795040dd8a35c9d81027c00a001809e02bc7ca8d9409f002800619b87468d986d6266809e1729d71027c56e40e892d004c7f6640400b02b8012002871e0278d86760409f2ab87262b18e221c785b619b8532800836615b987d002c00a3619ce1002c09e02b800a004872e067849e2ab8ac63888a3e7a7810279f9e76153a8d5040ca3e9d7896a23340af3619e61027c5b6160809d002c01216d858219b81820bc871e00282f5022c06a0199cbd002c0120bc87261c7847e00285b6055858206086ee2d78a462908a3e2b18b462ab8cc2388848a01984ba7ac9d7a7ae849a14eaa5a3c58f1a3a68fca3ed9d2a0408246704836e7a88c6602b808a30ea77231f9fb50dbe49e29681925b541037ac80660608b662d78a4228f8a4a068892202b9ea2296999238198a2704836e04040af28f8ac22ab80ad12ec5b60558a3e2b08aae0938d8a7609e621238f163a681a2248893602b9ea5126cc4e3119d99122dcde3629ce10bcc2f279e409f19b818202742f33629e7d004c0123619e4102beab2223808a23e40a7248893e7918c62a40400b00485b605586ee28f8aca029848a07b871e1ce9e4a7339daa78c9e4e1918cba02b8066321851a3cf86922f78e763ae9bfe724a95a0029d0a213827a106844a0d782f22969e3e3b0a75a12e892d07bc1ee79f448b029801216d858219b81821bb849a122809d126c5b60559e4a76a9d6202b850a70a448b16d81561bb8a46292848a7649d66753864602b851a3218f3e39d84de1d687c61ba448b16d806a1268f061238592122449b16d81562918a4a9208f3602b9e6e773853218fa8f61628be61ec907e13740a700480a616d81561bb849a1b287ae1c99ede79c874e76647af16d81567a59e5675c874f02ba4de12346cb1cb871e7a7449b00480a6361849a1c79e7d126c01236a80a61d583672918a4a1f1a99d07bcd5e7a540a77928d5e7904013029801212086ba16d8156160866e06086ee73487521238f069208f3602b9cea07b9cc211d874d07bc63e20d40a7004806a16d81561bb81ee02980ae3cf8f0e122853a79840a707b80120d980a61ec86ba2b18aca1269e567449c961e286c9126c49a164c50a76b449b16d86ee2f69dad029c1ee0b180121bb8b5e79b85920299e56744849a7254593326850614d8f1e70040a719081da326806a16d815611aa9263c18f363db858e32c8bf22fb8e6a1b38d3e029875aa7f41ef0b1801201a84820d987b21ae85b6055846a1bb8a4628f8ac62ab848e1d187523c18f169208f363db8e9a02b81ee1648f661638bf22fb8e6a1b380a61d6a6a27b48c623898dd1164c366))) (q (q (ReplayFast.packedGroup 6 0x38d86de208946614c94520bb879e49544df17a8752061809e1238e3638f86d6137871a513946a437a4464a086861ee86de51486be213a30d1c6c71a1eec81e02747b753a98de4ac471b13785ea061809e17e848e9668b9238d8b4e534951e437929206282da1ed84d1137c09e20786d617a848e17e8b9238b84de9798ed63e7a5b63e29769137ce3e38d86de17e85ea0b886d61d48186027848e2e48e2eaf68daa1c6a5e63ba90aa3958d7a1e784de83c479f2d3884e90d471b1c68f8a5d9471b0b88b921af87921c68f824278e5635e8d6a8c445eb02788221e781860278b4e1ee85ea540abd253f47bb658abd265745eb397875217e848e0ef8e2e2d387ba17a814a3bc8fa21f088361918d8687a48378688d5a86647bb396809e1e785fa111974a69aa83645b9a5d1e7c18617e848e2d3879e1ee85eaae4844d1f6c84e18c47bb17e8186123879e0ef8b921ed995e4e094fe06298de63fa8360b69a4a68ea53269747b739684e11ebccf6269479f0ef9a6a658974e4e1950243c98fe9019a3d1d4c09e212809e39788521d4476b9458d0e31a93fd1d4e1d21d3cd5a87247272a9a9da4ff471f7da8e527d845eb17a974d1b5c82202746cb31cab251b1e79a00588b51b0d76236c90890e2c78e1af838917ae4365d2458f2cba7e114ccdda635946e0b8a20e8414463005a6f9105c2e21e6a17d0e2c4d61da418b0efa546a594187796848e027818a2d3ab4e208881e061418b0278b4ead39e5a69a41875f5a59a6b3409f105838a02781869a59a95061c416061838a0278e3e1ff848e38d875a1b7818a2c68df20d0875a38e8e3e2d88bb23978532118418b1238186105a59a5e641870e2809e2c6835e17e848e0ef8b9238b8b4e46b91a668ba5c6ad9a6965d0937a67ba7460ce8ef23be8eda3e89096402a6620fca62aa9487c20ed818a0619a221b0a406a2d9a1e68981e243babe232e8d261638f3e3ae8bfaadf8cee36b8e550f8c3e27ca409f02785ea67b94f60e28df238f87fe17e848e0ef8b4e1b2a4362c28bc64949a2a1b1883211282b62879a2272c8cf28ec8d868cd46cb68b85eb105955a17e809e1059a9620c8f8a5e64417ae48389027c38a38f87fe17e848e38d875a1b785ea1af809e96686d251684160c795560bba0fd105cb4e90d84324a690e643a8b0a37c8e3638e86ca30e8416554841a81b81e653646d30ef82e21e4906e3b78f821b4a8dd027c48e17a8e3e38d875a1b787fe02795591b4cdaa96245eb68b94f60e28df217e848e0ef8b0a17a9a2a994908917ac38a2c28b4e2f1a43646a91b237c8e3e1ff85fa12383be2e48e3638e86ca30e85ea4de844a1059a26397841a1b49959105cdf222c841690e45eb38b84322878a125d09cb26889a262e9a74633c89063c09e862d045930bb82e255544bb006a6dd118da9666986be8dc84628a3438b6da85fa12383be2d385922c3a5c6ad9a5da2f19a327768a1628185ea0e2979e9669a990e2cb4e38d84ba0e28e3e2d88bb238286d517adb368369b61164da3238f85fa12383be2d385922f189d617a8a12a2d8a0e557906e9a28ee24f39b366d28eb2037a8b917acb4e17aa4069a79b4a4f3871e6d545eb2d38e3e17e848e0ef85922f18bce1ff8e2e17a8a1e112955e0b8906e3b7a57e4f39b363d583361c8c8326a645eb2758a260ad955e0ef8b9241b8ed66d29b562e883be24185ea40d8d6678445932b98af699795560c782e2164471f2e8822a38f87fe17e848e0ef8b9238d8e2e278819298a89063b58ee240d8ff2746894a1128e5220c9e9a1b7a96e75b9e361bc9e511b5e28212ea9da1e246c72bf86c91a4cdb2405448f1238e3e67f8692208973d1a4c69238f848e67f85fa2e48b4e1b18b0aaf4937638f8b4ead394f22f183ba38b86d668198de65546d798e8efa3ac900a3bc83322758a16a2d9a026828af203793c607889a226c91551b1ce3e684848f1a486c61b58e3e0ff9aea2d3a43637c848d1b5c5fa1b183ba1a48b9238f8e2e2d386d6ad38b0aaf4881e2f18f8a54292960cea3ea3bc8eda42593aa98a953a54cabda285a8b636a952e42c95351b5c69279685fa1b18b9238fa5fe54f46c71b58e3e1b188225df46c71b585fa1a48e3e2d38822ad3a43620786c65d582e21e4884e1a484de84246d71a48df238d8e3a38f8b722da8b622d387fe47a91ee5dc9aea90d8b0a971843254a939e3978832105841a9049a7666093066b986ca30e88b26b886d334a81e682146cb3708e151a4ce3e6bb8e3e68585fa38f8b4e1a4ab4e6c746c720894551a4ce3e2da95426c782e220897820ee833241b8ed63b7822295fa56e100a71e0769b1643793b20788f566c2a40a6bd45fb1a485fa79696dd1a4c69250e85fb17e869238f8b4e208ab4e503941a508881e966941d1a4c69217ec5faae4969d1a4c69217e8df238d8e3e38b86c620786de397882213886c91b3c3c263f409f1e4809d1b2d63659995ca1e486be0f0a3628d687be2128fa68c28f8e) (ReplayFast.packedGroup 6 0x395866e1a28d866518aa20e09eb66994f5f8eca262175a0293d1c63a189aa9aa6f478705e87e51e0c7821e1a2810e9cb0e10a83420e94f4300880322c68b1204e4f2b72a892f25ba67117de856189892d164c59217d94253c4d84e1e494893c0cf028974cb332ca0f93c3c43a9da4cb30e686f632c41d3005802a07446538be86528194f038bb85b28cb4ebf219886a27180f93aee23a2694e7739d89a53a5c2ae15e4b7f2df9df93a1c022011831aa5a4e830ee833264483e939fc3be5df4e7b8cfa03616da2fd39ddf3639d8e7a16da02d39ee2f639dc5d216e9ff139cc03a00781d132ccc8632c8d57355a0b9192c64a89d4e6b1c4a14d357c8922694c8b47589a51dcc2e21dc439b3578c890e3c39aac7838d38bc02e0058325322cc8a8884e1712f99b20454ddf27c88722514dcf33d8dde373a19d377ccf68614dcf16ca149224df262244db7174a2c136be2d27fe85d28c14da736985b6171a0f5369df8a16e9f9d365c59e1668c0264d4d937569f2d35be8065fa48932248d6e17598cd35bdfca1709fe5357dd8688485ba8954d5732185ba8334d4f3538d5683b86fe8c24d571c286f283a4d4f888a10282e4d2700e801e0704cefaa48b7532fc5d27824cb316085b232c4cbb0f0aa729d14cb731ca7ed32ccc8a1c2a0de323c5c283d4c8b75fa2c5321e0e683785ce82d4c7f24191cd231e1e687688c68784c472ffa6d92fee6722e58af628f8baa90b813a285aa1e2389caa2fdc4baaa4a8652fccbf2858a1592fccbf286d850e8514bf3145852a84f4bbf86c9f12155a1c929aea76a7447c32ba80e232aa62d136c0da1e59f0d0eac3aa0cfa909132c4ca2fc881620788221a58a41132c4da2fc881620788221a5a4462fd8bbe1329702511970aa3795aa36a9d21132c6962fc84ca208881e20584da2fd8bbe9118a6a2fea83652087c25284bfb207869661598a21f0c7c22c2a2b12efe446604984a5bd9862521a7fe61a8bbe5794bf72fcab4e2e684da20588221a58bf660496f657998de6174bf72fcab4e2e684ca1fe84da20886962fd95aa5bfab3a3214bf71a584ca06a8bf2ad38b462078b0ea748b9a136869e29a87c26038bf6aed4a6bae495f91f0e7463bc8fa23b687fa99883b61f082daa5f44db13287fa2fc8816207882206a869e1a5930a29a93124ba93160cea7463bc8eda3e8932aad38b0e1368b464aea9d2311a6621f0a1ce0b68daa18187552fccbf213287fa1a786964cc8c7e62595fe2fe8c87064a1ce1849fb131fcb9a90d98ad31bc0de5be4bf31a598a92f7cd4278394b126bcd2a26b4a6b1a786964a1932a91186961a78e0629a92ea208933129ac6961a7932a4ae933220593160528bbe4cb46db0ceaa09136cb9a99a8bd24c68a0643b9321132c4da132880e212869660f86da29a8c86ae3801e8434a6b1b693fa3688c06a7aa5a5136c6961a7884a13684ca20388164cc98469118a6a2e6a5da90d831e376ab8d29ad70e57f98960ee98de2f7980d132c4da212869e1a584ca4c3980a60b96f20779846207a056a579db229a8a422fbe4460c94a6ba598efa3ac8a6aa0280d60e895de51f98deaae983660ca40660f4a6b27f89fa60c8bee60f44cb1b684ca969a4fe2fc44cb13286db86ca1aa1bc86fa1bda1d6850a81e82944db2128696204881a31b8c7e1b684da911831eae38daa86a8a6a61295e252098562bb97e129ac6be5218a6a57946db1b6ab1aae34c7f208869e1a58c7e62a4c87ae3a9822fc44db136a1a931fc342911ab8aad38b0e2d4a23e10783b21cd808202e8a0e04f4c6f20886966114c5f305a4b5311ccf24c74bfb33c98952fdd31206498512fce1b2850870a82944cb132ab8e915801e1c644cb026a9da30184c92fbe66a60d4beb2d1a9d1045c43a04583a12f9c3469774be32da8e5e2744bdf46fa3f1290ca425c14a7b3ec9025290d8a6616986657d987a29098aa2c6a2b229ea59a60f4a7b6089d3636a8e320ee8b9229e892e2f6eba633d8f9e2cbd0923954a7b1fea74699d87c338c83ba1f085820ed8b929d18ef23b690965c78e560608cea18c8852295e1b21d7a15d290d8aa5278f8aa0d983e950989d28dc1261a8857926cc6deac68da69844737ad0918907bc43e0498b0e63e86a207b833e15f809a91183261cd8859268e2460e848ef0eb83a20d08455230cb0aa2d48937c9a2328b385be803474b0c793a61d2487b1758e9520dcade2ae82b60ac83b11eecac633497fd1e7c42a45347539068b151c6c72ea6046d731a860676f896a23e8ec11b4cc4e151a3e11b0d41634a943117ecbfe6de45eb09c88b514cccf67eea18616fa149137cafe2b8448f2c488ed061cdce29e409f06184de17a809e12385fa14c881e3e286c296695191b0cb922d382ee1b0818a966951e4a4abd254846c396694d114cc09e2078186137831e17a809e17e848e1b5871a38f8e361b781860c7809e17e848e0ef882214c86d21b0471b20897ca3e197651b5c6d620894691b5ce3e)) (q (ReplayFast.packedGroup 6 0xee833a637aa0a3818a126f147bf1ef9bd93d2c3460ec47bf20582591aec44241d43cb2038259045c306045425b09686ba2089b19096c7da3dd8f4a38183821ae89fa06483be10983422e387bead388222d483ca6f6841e1a1a55a29f81da0b680d60fd8eaa0964f4b1ae87da3dd90061ef46cf0668cfa161867a1768f4a3d48f9e3fda78ea5846bb1f68f760e086ba38186ce5de98de66146cf3dd86ce5f498de67746cf3dd881e1b39e5a5f346cf06498de40b99711aec3821ae9b1a7969b151aec38210e8f6a1f68f761ae97d26779bd6a1b9b9627c9bdaae2a6962849acaa1ca8626f146bb0e0843a3da87da3dd86ba796ab8a2078a125f399da6f086da6b146bb0e08f6a1f68f7610e881e2e399d66b08e3233c9bd22c6a60a36a8e562f6909264f8f9e7b0a5b669743830e086ba20896d91aec3821ae967e0e088165b646bb41b83825718e060f08e321f68f762e2943648f96c60cc86ba27e86ce5aa8b06a878a0e2298b4a27281da1008efa3ac9632a0280d623e46cf0e095c650d86ce58c506f1ae84460e095c6a1b83821ae844650d83325aa963243b96c6284a6a65b54cbb005abc90e0c3822048cb9417c1922e389069d3980532eccba0e088165664cbb1f68f7632e8e06064838227e906e2a8905d41bc81667750672838bd52a8c1de2a8a9c932ec3821ae844632e8816a1b9b95417c8165f44cbb1ae84460e088166f6a6a62758a126f197d26778cba9bc8fb93dfc19aa9343831ae8f7e1f68f76208959a6c6900638184362089bdaaf189d641783826f1505f0ef890633c9115401ce320ef8436208881a2e38206a1b9bc63508ba22419aca6e599de34a956a4008fa240ca5b6ae99e928009a653dfcf6a1ae87da3dd900654e977a6c68f7e92199863bc98de3b68e06a98844646950073da86ba41790063818e321f68f762e3a62a3b58eea08890aa4198cf23958daaa379159419ce322e394be36aa59d401c6ba111a86e9a98a124019466566956e561881e546906e5385007111a6a62848b0a38c87da3dd8b8e41990e26f190063bc8cf2425a73239550e3111a86e4629b9633c910643891a77b089a5462c4469a989d6af48b4e2e3a76634891e24248cf22e3917b4938e55419c4469a98a12a1b881e5f49b966f1833243b99dd417cf6a1f68f764198e0698a8ed6088905e2079bd9419dbda56586ba1f68f76111a86e2079b9245e97ce6f08cf227c9066284a1e287187fa345517b5f3990e43b99d9456d7d29d19ac9453cdf241ee6ce72c502fa12971d401dab69d197bd3dac3ba0ef97791aed0761ae4cbb67791226f146bb5b49b1256487da3dd914e6b086ba5f287bf2089bd51aece320ef8b8e32ea59a9d1908e1609a5e3bc82da3b68fa2425a62a5c7aa621ef8e0606089a61ae869e1fea6ad307cb920efa606ae94bdb38c8bd91f6c7daa798c1e7969bd5307c7daa799bd11f6c7da3daa86a381a7369019bda2088c1d3dad0766f49b1256487da6f58df220897ca3da9d426e34f6b38c96d267593e23da89a63e28e061a79eb669747db40b87da41e88c245647db40b87da41e8b9a901844610d8e065e9915a205a6c62759005456e4066e451573868dee378502f40b87da41e88c2455502f1f6907a10d88165f4907a2e6915a9b189d62c287da20584463819bc640b9599456c7da455c8166f6507b1f690772059bd540bc3322bc8ba6228902d3adc1e222889ea0f347db1f6844638184363ada4062e69bda230a6c627597d2401d59a6e59bc641d8af203781e235688d93adc7da1118e0610da406ae48c1f56596d641e97cd1f6db126f49bd61f688225f248db27f88a2af890064038fda3ad88da36182611f6dbd65b483fe1138c1e6e3881e2c487da6b04c1f0ff844e6f596d22e48e320ef9592498925e2bc914e6b08ee69d19a5e4238ef20b68fa21ef86ba1f68ab64559bbe282a6aa6758d3234b93e23bf8c1e26951570cc90ee67547db9d18ef23b6971e060909638c8cba1608b929828daaa418e56269a8d233a87d9453c81e6f551270ce858d438da666b29b9642ccaf23b950871618cb9420ceaa099507fabea76541edb923da99d941dd59a6e59bc67f397d141bc33a43b50676b1a59a698505f6b1a7465f350430efaa513f7c8221134fcba078bf13eec1ea3794fb331c8e2106fc9d203e41b706faaa106bc1ae06d4f9325b86393dfc822205967e5de953a3e29a0d3dddbaa3dd97b26d088226ec4f773dd957a6eb9e5a6ec4f776eb8f7e6239b423dd8e06111a86e6dd80e62bca6a62758a1232a9b9e6eca61a2058fd29fa9afd3dfdbae6d08f7638184461a8885a0ccabd25ae8b4e2de83ba9f48f8a3bc9a466ec8eda7b087ee9d983f26478d168d9a16d3ddd6ba3dd99c13dec8567ee4f773da9bb26ddabaa6eb4f730b889153dbc18e7df4f6b27f81deaae8aa38f5a6c10e0c3826ec88c26f643830ef8e322e49bda9a989d62838a1233c9b963818af298a80de3b78ee23ba8fda95f8eb242aa8ba) (ReplayFast.packedGroup 1 0x26b43cb0969b610e0e64e9bc9121096c25a0f296da79683810f2d6d6096c38209687be0f286ba41da6a6096881620487da3dd97d26b299de))))) (ReplayFast.packedGroup 0 0x7bfa2e8eaa98a449b126a7211aec686))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1894190602793263113),(1,55399466),(2,14524141822477),(3,22279223282185),(4,13219555797548),(20,31864480397),(21,9291426235685385),(22,14525082708617),(24,28367211157),(25,15421264708239),(27,7189315729775117),(28,32140283086),(34,20217631886863),(39,66975412),(41,32126883463),(43,16317441463973),(44,14522104701481),(58,3699591022661129),(61,4088545417140809),(62,105667),(64,31854512684),(69,13287192601221),(81,13766483845257),(82,38401752601),(83,14041887299612),(85,25412061740),(90,8811378329066123),(91,1995748864155709680783),(94,27702433451),(97,8072368540183188),(98,1659403774809352209),(103,4403831274281687125),(105,14526830680712),(106,58550957),(107,3699788614818142854),(108,3699789372880132742),(109,3699578818289554565),(111,16382399448718),(114,14044990873741),(115,27425579149),(116,27425577607),(117,47011495),(123,15487830667921),(126,4492423457056567953),(127,14321486209675),(128,14321487258247),(129,30253334161),(130,267901344633604298373859193488),(135,27690344591),(136,211743),(150,55673428),(157,16452050296461),(174,6802217978109068),(181,23932512403),(188,8318036868356621),(189,8315629300946988),(190,28367202957),(191,17133874262673),(199,28501422229),(202,7931968020),(211,28391902035473),(212,7755433906367141),(216,2722085075703178204164),(217,14596634151561),(219,2180831015188402379464),(220,1659296984070367240),(222,9857678894709273),(223,785376304128700459016),(224,2784863111100953),(225,31854777994),(226,2199836282807144986),(227,2272955696431133692548),(230,8315629300903981),(232,21515020424),(233,15483263068296),(234,1021768511336910826844820),(237,42159858717),(241,66968787),(242,65120340),(243,1206513730503194565161998),(244,9575652813709838),(245,6838640511356036),(246,32140282028),(248,6626091433218598),(249,38125447180),(250,9998206727893516),(254,32125832847),(256,19657937923086),(257,6626774846820903),(258,9857678891561489),(259,3736205401867753608),(261,1659192255990739473),(263,11016497343630),(264,3801689705923696956484),(267,7048439703020041),(280,24199113351),(283,16317301205045),(288,12942928595084),(290,8386822111254031),(291,8775229331048584),(292,20075359784997),(293,5922058785329796),(294,7931629033045144),(302,24199113355),(303,12392635386500),(304,15692245061797),(305,15691170269828),(306,13286660980776),(307,15692245060228),(308,4476100939863124116),(310,1681685762941780505105),(311,4494255868762229910),(312,65400033),(313,3465179622076604967),(316,24471752326),(317,30917873831),(318,30914203270),(319,15829951401615),(320,30917873286),(332,8315216177731629),(346,23666706056),(348,7261194129260047),(354,13288138158737),(355,1089945952003782355985),(356,14594338744853),(358,25009673866),(359,31455795371),(360,31452124810),(361,27295045803),(362,31455794826),(378,14180006304390),(381,3392911074172934184),(382,31870261420),(402,3392699677059863567),(403,8385585190298159),(404,4294053208592244266),(409,10642110780560422),(420,5848277203481),(429,24337795628),(430,5439185762833),(432,14176642414616),(433,14179335478925),(434,8636007425073321),(435,2820049098005021),(436,10281058110280196),(437,2189837756013632381605),(438,2784864189038106),(439,16655125670067),(440,28369578163),(441,32938752677),(442,16655125669522),(448,16792694106165),(454,16860340898436),(455,16799277060104),(456,17556802977334),(457,4404040798632495157),(460,4440178863654398117),(461,7473267293364367),(466,4402985264509692548),(467,49365103),(468,19596479599124),(474,8354801822292021),(475,29976774697),(476,2079664646142489),(477,21314997874214),(478,53310635),(479,8704445302511755),(480,4006810752267677351),(481,4006951489757083307),(487,17141390455444),(491,88173),(493,4472928760856590872),(494,1178151740606210692957338),(495,1443864379843420680),(496,5911718890649702929),(500,4277237836005340813),(503,32132126375),(505,7826077127374507),(506,2310263164385349940373),(525,17001808736913),(528,46482063),(541,11406618723912196),(542,1966422125421795850),(543,22276404709925),(544,32805067465),(545,16798347274957),(546,14872049166469),(547,16315023724741),(548,8315629300946989),(549,2106899606564699736713),(550,15696547383940),(551,31865277069),(554,4169151857939541654),(555,14870436205191),(557,14175577119366),(558,4403548216751642792),(560,33479302861),(561,8317831812798537),(563,31730792497),(564,4402422316165802544),(566,1984685499427855368),(571,4042838305208869000),(572,27970078856),(575,8847113526539938),(576,7754668171368005),(581,2784586084132881),(582,4511883240118236299),(583,31853726349),(587,15490524482189),(593,11688643994617868),(596,7472923698868871),(600,62232261),(607,4241209726855632538),(611,16245767637132),(614,16448427742887),(616,1792384319381897815178),(617,88108),(618,11757019469455886),(620,8773714947696281),(625,16383207118022),(626,14321487285390),(627,16383207119502),(628,16383071587470),(631,469914741051359855680754820),(640,27836912270),(650,7048439326118534),(653,13285585400465),(656,7894105642318888),(661,12941583740467),(663,11970670340647492),(664,11969020128410137),(665,11970670340647444),(666,2356471858189852823719),(669,7507834272310436),(670,174907),(671,17137095488136),(672,17140733536921),(673,17139789556372),(674,16797136145029),(676,12253555608085),(678,3212767088512885805),(679,32005775408),(680,1442807680449389068),(681,16792828323893),(682,7642263195390348310),(684,24471752335),(687,15489718112921),(691,2678969353654309),(709,23376050819604),(711,8315625251559953),(712,32005775520),(713,9997659120350228),(715,28328829442140),(720,7786519121491432474),(725,17281662946454),(726,4295285077714737711),(735,23380213668425),(747,8811239547181722),(751,25274945577),(753,30256771280),(754,15490927663776),(755,30256771232),(756,30256767136),(757,30255718560),(758,4087717285354010),(759,8953284720171209),(760,17557209582734),(761,27017947271),(762,7826146646904999),(763,7928874739770500),(764,22323216425),(765,310051837503216046058445548164),(766,1182753950520361154056838),(775,2079113816057873),(783,8316453934678061),(785,33350340308),(788,8316453933619245),(789,10281332988987913),(790,15418974875791),(791,66709231),(795,1847706388204150333961),(799,1948551218833166868),(801,2179892327468521247764),(802,6204292097720460),(803,2179891545427051039252),(812,2179928567786264095277),(813,16860476164749),(814,27418237575),(815,7436011783084557),(820,8425243860378778),(821,32936921749),(824,53303467),(827,1182643179879888821758596),(837,62232748),(839,30254932128),(841,23124058253),(848,66707150),(849,32126883466),(850,24471752329),(851,6274934910249520),(853,2179892327468521244692),(855,8315629570967692),(859,3970782160059717797),(868,8315629294612525),(869,12806027040421),(870,8953906156891316),(872,32931145365),(873,4257600687010240020),(875,2254760379191422638634),(877,1644936745538219693069),(883,8315629300957229),(886,33350330548),(887,11688644665709068),(889,11757088458169870),(897,28491950096),(899,785430489233037210129),(900,1533938094405071377),(901,1783521869460581724817),(902,127732),(906,16862759955090),(907,28501420679),(912,32125833383),(913,12186336434820),(914,8954112449541300),(921,34291182830),(922,4401294476116772885),(923,7081983121665035268),(924,27425580685),(925,8316454742086796),(926,4402140015747983405),(927,7894102384851483),(928,2994524086612492),(929,14593809532568),(931,207625),(933,7365651120865937),(934,207629),(935,199439),(936,207631),(938,146193),(940,217873),(941,2356472129819516875793),(942,8316454742086820),(943,62496963),(944,28506688165),(946,10033596720490504),(947,3681845274126354444),(948,491865409691184547768328),(950,213789),(953,3100011436192793),(954,221981),(955,147229),(959,4494221511301360290),(960,3753621669412905005),(962,201509),(963,13285581990033),(964,3465179634828864040),(967,30914203273),(969,26488164517),(970,15490524457101),(973,199467),(974,4476100595728869524),(976,17140317757577),(977,1040916718848719933753484),(978,14864921989255),(979,217901),(981,9856644067895313),(982,221999),(983,8316453123051565),(984,7587727005261271560),(985,10492439491008010),(987,2887520675360417809),(988,1425709587712193041),(989,28507678796),(990,4258201643825289228),(991,8314525739932189),(992,215861),(993,5849088813593),(994,7121680921),(995,215863),(996,2180488036345503111844),(997,203577),(998,204601),(999,211771),(1000,213819),(1004,17144227410085),(1005,208745),(1006,11757088458169887),(1008,201541),(1010,8631738356017705),(1011,208709),(1013,261619953289292855430646852),(1014,215881),(1015,8987433991745680),(1016,219977),(1018,32945055924),(1020,217933),(1023,211791),(1026,217935),(1029,7982875949593),(1030,30251778705),(1032,8316799010820748),(1034,7444104811786046486),(1036,7516303143849202714),(1037,7444245549811274778),(1038,23665920041),(1039,8316454204688524),(1040,9998691795745297),(1041,7931148401453193),(1042,9905951496717),(1043,31858448555),(1044,25010984589),(1045,12806295212199),(1046,16861283309733),(1047,1948375227972729361),(1048,6626366317419021),(1049,15490927661728),(1050,4241138670512977038),(1052,1588262417285523468),(1054,8989159112159436),(1055,8989158025025707),(1056,10033050050369544),(1057,4296555238283807),(1058,7982875423769),(1059,6326360224276),(1061,213885),(1062,23665905705),(1067,7568867561991580686),(1068,2572245854860313),(1069,6203878974492713),(1070,10068167183053329),(1074,14538715437474318),(1077,7614214443188368),(1078,8774334724448777),(1079,30254924433),(1083,2784589848002070),(1084,8739767251968052),(1085,15490522110117),(1086,8530729333014690),(1087,20493046666767),(1088,34140154926),(1093,1948375090130596881),(1094,5851778945556),(1096,10068165572442649),(1097,1089945952007004894225),(1100,16243075664012),(1102,8949220439779349),(1103,30252809873),(1104,9998689913027089),(1105,1533303605060973073),(1106,53839505),(1107,17556949020876),(1108,17139791923348),(1109,17144361363636),(1113,5911824444034404872),(1114,33484558004),(1115,65400021),(1116,65392281),(1118,6854460589866539100),(1120,6204153847115821),(1123,50675246),(1124,15691170269845),(1125,15491464534688),(1126,577126495305366597022732),(1127,4439649310554549415),(1133,30252827281),(1137,7931148401453197),(1138,17136962318902),(1139,1948551218563944980),(1143,6204085130829959),(1145,3242263575798286),(1148,4602342260217837208),(1149,1848157566565825454212),(1150,31734471363),(1151,33480354509),(1157,17141404632728),(1164,34150385297),(1166,66684558),(1167,1126911498020117295633),(1168,13766353039497),(1171,34290909813),(1172,4602448001866413081),(1174,1534008740051973663),(1177,23380213643801),(1178,28103220877),(1179,62215845),(1182,34273581227),(1186,14591656800300),(1191,7261744984531480),(1192,7188076605747213),(1193,15491464773785),(1194,4494257245166610612),(1206,20080727443981),(1214,13012186778249),(1217,11422951961),(1225,11839114382980),(1229,5439181568529),(1230,7190416852022285),(1233,28667437921305),(1234,1443936741721647121),(1241,23384642853449),(1247,30253596313),(1251,28395928567313),(1258,19527753808410),(1270,8739487528276496),(1272,2199835731973388825),(1277,30115455534),(1279,16792832002101),(1298,10032979051555857),(1309,65384567),(1323,32124522121),(1325,5138402540597580826),(1326,4087232486191633),(1327,33484292791),(1328,1163910547654643625309334),(1331,26128994572859),(1397,603204246493442935081223322),(1408,33476144821),(1409,28494080647),(1411,8777846588295348),(1466,850136516596331980808),(1467,2309236308072142812309),(1477,7047339142091398),(1478,3680999869645070861),(1479,38133316108),(1528,4087445900257821),(1529,7570571696713),(1531,4476100113207472788),(1532,10915272179083801),(1533,4294053608292111887),(1534,7473128781458061),(1535,8777913827689634),(1536,9857472864203286),(1542,6803526734648457),(1564,7261197348912655),(1574,15829951401609),(1580,17070934812789),(1582,4476100042206569620),(1583,17075375810732),(1584,4060536942960655504),(1585,62246572),(1590,1984368424414622225),(1591,5297716083217),(1592,15348109232169),(1593,62215821),(1594,2180396800715292686865),(1596,28494080651),(1599,2571693145469457),(1600,50419756),(1601,2996110820129305),(1602,174925),(1603,17066899288599),(1605,17141404625556),(1611,28878585256028),(1612,7473132551356569),(1614,17549286004895),(1626,32939009701),(1644,13011110677141),(1652,8950868622981645),(1710,4474831617299356703),(1794,15691170269833),(1800,17556672978634),(1804,15691170269837),(1806,25009673869),(1813,12804953034917),(1821,5922471102452356),(1823,28360124552),(1827,19664385883674),(1832,32123213455),(1834,30254925972),(1836,17556546373836),(1854,7473131878912581),(1856,4257602190386683437),(1864,7982883289625),(1867,4511354510035203152),(1872,65400009),(1876,13287197856392),(1879,7049264363806857),(1882,3537448887293347887),(1885,4259644135578884772),(1891,2093475990794936844),(1896,13288137375889),(1897,3753621256284446765),(1900,21245010063),(1903,15691842407049),(1905,8739768858852893),(1910,8739768862580765),(1920,26213949583),(1923,66707173),(1928,65399961),(1930,16313947093691),(1942,66974361),(1945,30255717024),(1965,13287198644896),(1970,30251779729),(1973,32945579700),(1985,49365101),(1987,6415122081795080),(1989,7448643595785505814),(1990,3068227619003849228),(2000,1078270508649607589013516),(2003,7436841672274457),(2025,14521590422153),(2026,17069848418829),(2027,14388858017933),(2029,12680200686454824),(2036,8316454739974189),(2043,16861685436581),(2050,3753196970533992977),(2055,34145402991),(2077,32808217284),(2085,4758338403678032390),(2098,7330603511881781),(2102,5850967325210),(2115,16860746704530),(2117,4475042306634838036),(2124,32946117292),(2133,65376951),(2141,1587346799245663240),(2147,6058736369181),(2158,5848679856665),(2176,16861684125861),(2178,8740317007768094),(2183,27417975433),(2186,23380213666324),(2190,8316454741559341),(2191,15487826472084),(2192,12393307523721),(2195,38260192278),(2208,2272956331818542517910),(2210,3212407602299559465),(2213,63553731),(2220,8989155071185063),(2222,8317006100077112),(2247,114883),(2265,32126884011),(2269,8597929985124405),(2275,3753620981390799401),(2276,9575172044759566),(2277,3753903964982386765),(2292,32811636852),(2293,147217),(2294,8740317004098064),(2295,14038809516682),(2297,6625675337552423),(2298,38400704026),(2299,8738942892453945),(2300,38400704029),(2301,16861684124292),(2302,7190004537305741),(2305,59087561),(2306,15489718391438),(2307,30253355662),(2309,31452124805),(2310,174877),(2311,16655125669509),(2312,213845),(2313,27418237485),(2314,13833189533832),(2316,15489719176334),(2317,33479309472),(2318,16935246204054),(2320,31858448015),(2321,59091616),(2322,10351220562611727),(2323,3392911073898684463),(2324,26486067365),(2326,23801450149),(2327,30255718605),(2329,63822508),(2330,27432946341),(2333,16860746438821),(2334,8354875116201114),(2335,4277449768890374298),(2336,199463),(2337,38394411545),(2338,30914203279),(2344,31871031461),(2348,19526673770513),(2350,16455422280375),(2351,27019784839),(2354,27691131023),(2355,14595962014357),(2356,12389946041485),(2357,12393570708109),(2358,4259152724754768524),(2360,14321488071822),(2361,31856088719),(2362,33484826825),(2363,32808217236),(2365,65383093),(2366,127687),(2368,17131724417160),(2369,8740320218224693),(2370,14538715573294150),(2371,4511425704497862283),(2372,310059090965809306228620871834),(2373,32945591468),(2374,31871060013),(2375,4475607460997318804),(2376,11842739051140),(2377,31585291913),(2378,34154073259),(2379,8142874722520726),(2380,28642218644),(2382,33484826837),(2383,33484810933),(2384,34290903733),(2385,19734845469716),(2386,219935),(2388,4902736579635454472),(2389,14868010840724),(2390,17137095488148),(2391,23445697213460),(2392,8989294401258658),(2393,174873),(2394,17132664728724),(2395,215893),(2397,1876493624525727752),(2399,215833),(2401,3681000022397434385),(2402,5552520190062520852),(2404,30253355656),(2405,2092913037880341012),(2406,7933291039),(2407,26129806178381),(2410,26488166565),(2411,33484288183),(2412,16868814727348),(2413,11056284545346077),(2414,4257037183014418961),(2416,8989020060222626),(2417,30256742041),(2419,33462235796),(2421,16452047937679),(2422,30256742553),(2425,9998691797842457),(2426,19527747515417),(2427,217903),(2428,4258024136435341862),(2429,65398935),(2430,1443864379841847816),(2431,6329313540633),(2434,34290919640),(2436,33484826777),(2439,168721),(2441,11687544483518988),(2442,19526673773585),(2444,3176385745946169873),(2445,65384631),(2447,30254924441),(2448,16248049867460),(2449,7931348507765908),(2450,12803069781135),(2451,22962928639519),(2452,33484812405),(2453,14868009003144),(2454,127605),(2456,38133316116),(2457,66974424),(2458,30252831392),(2459,4402949244878872597),(2460,59091664),(2462,17556532975787),(2463,5921439235773062),(2464,8318658069502604),(2465,11687544483519044),(2466,33336401969),(2468,17135753573000),(2469,65367705),(2470,10351428197436934),(2471,30256763537),(2472,32125832838),(2473,33479303328),(2474,16383207119558),(2476,3970782161138690180),(2477,46224035),(2479,58553526),(2480,19657938711054),(2481,33479309520),(2482,4511883240118262426),(2483,17144229513944),(2484,14595962014345),(2485,11757088458445326),(2488,7047339814490758),(2489,5984586549878076940),(2491,9579994502144524),(2492,171807),(2493,1206513730503195102030862),(2495,3510866243131197659660),(2496,435270689236478630307857),(2497,7047339143139972),(2498,510865574243478872270860),(2499,5137909820337460236),(2500,997784324694294669324),(2501,7050432593597062),(2502,8847524772546700),(2503,45656336921),(2509,33479301792),(2510,3609083787027226756),(2511,16455824414892),(2512,32125048458),(2513,38401764895),(2514,17143951593541),(2516,14864923570824),(2517,33193800328),(2519,28507736741),(2520,10035529873660428),(2521,34291184366),(2522,11635106588817),(2523,14592727393421),(2524,2032968233056112547972),(2525,3970782161124006538),(2526,16864778488461),(2527,33193800340),(2528,14595962014349),(2529,3811453721503374023194),(2530,17133872687239),(2531,11689678545656332),(2532,32002907849),(2533,14868010840712),(2536,16864779538629),(2537,33350340276),(2538,32943220404),(2540,8597925937834525),(2541,2291221944675339627037),(2542,31856872077),(2544,3536461239548154380),(2545,2093475991198667276),(2547,8316449885272593),(2548,38394411542),(2549,4602202692574348450),(2551,548792224456107534854156),(2552,10068163423644689),(2555,15692245060237),(2556,38401752590),(2557,55446355482),(2558,4602343361617167522),(2559,19661164658193),(2560,55447416351),(2562,9575653082669576),(2564,16860476164740),(2565,4902736167321215502),(2567,32927468181),(2569,32928516757),(2570,31452124813),(2571,62232621),(2572,8740317818841658),(2573,11416648217),(2574,15487834337940),(2575,3500820990655270020),(2577,11841933744778),(2578,38267547167),(2579,30253331089),(2580,6414433838246534),(2581,6626779440683053),(2582,14039614823044),(2583,17135485137555),(2584,1016014860524095028762),(2586,30252810385),(2587,30251761809),(2589,2887520679655385105),(2590,8424486197076111),(2591,7893130517954073),(2593,12392635386509),(2594,6626916073285685),(2595,15147331820165),(2596,4006810749037784198),(2597,8600477307580562),(2599,15147331832453),(2600,30252806801),(2602,16310720352421),(2604,16860476166309),(2605,30255718093),(2606,4902736442195976712),(2607,5444222416683541006),(2608,17556679805063),(2609,5922058382938758),(2610,31858451115),(2611,4258729327643088397),(2614,4404040798633028260),(2615,34290919649),(2616,7048439730082438),(2617,6626779440664621),(2618,23128252557),(2619,3970394376047501961),(2620,27425327757),(2623,33484271257),(2624,32140282060),(2626,3393263744272378002),(2627,8104936191889542),(2628,10280714513697293),(2629,16455819415183),(2630,14321487269511),(2632,8775843361131652),(2634,32122162831),(2635,14537478889829919),(2636,28361962132),(2640,32126883471),(2642,7258857692535430),(2643,2236333553466789681826),(2644,8951007966944271),(2645,122591),(2647,21244223109),(2648,11056284543244829),(2649,19661701529105),(2652,7048441742037636),(2656,16860475116164),(2657,16310720350852),(2658,63822540),(2659,17075360851621),(2661,10068163423646225),(2662,31863169701),(2664,8314526829172761),(2665,16860071664265),(2666,33350342356),(2667,4583130353947937304),(2668,5921439236297348),(2669,33350342324),(2670,62246604),(2672,16310719302276),(2674,9575653082669580),(2675,7931148401453188),(2676,7825802244214951),(2679,10877042236038),(2680,8597930390147732),(2681,30252827289),(2683,31858448010),(2684,13288137380512),(2685,10877042234505),(2687,7297070828166278),(2688,16860475116173),(2689,7614145052103313),(2690,2784863111099414),(2692,4475924120346118292),(2693,4402138084340427289),(2694,30254885445),(2695,30256766665),(2698,1442842864416726028),(2701,30254925845),(2703,4902630614198654984),(2704,15489718126728),(2705,32139496142),(2707,8314525739932172),(2711,10103418794548232),(2712,19526677969434),(2720,31869458595),(2721,19661703626254),(2722,14252498297486),(2723,31724748845),(2724,12390349482628),(2725,14588969297037),(2726,16317309628629),(2727,8951423206175253),(2729,12392635386517),(2735,6626366581166127),(2736,8390194910039181),(2737,2180758780640098328716),(2738,8953906156134070),(2739,4474619268979241481),(2740,15692245060245),(2741,65392344),(2742,16868808157349),(2743,34290916539),(2744,17070087217679),(2745,34154062479),(2746,16866929109171),(2749,34290130107),(2750,33737496747),(2752,4830535838628321796),(2753,4422057950488651924),(2754,5444222416819343886),(2755,6625675335442957),(2756,9293627406424585),(2757,17132664727699),(2758,16861284100275),(2759,28367202948),(2760,25009673871),(2761,15829953499812),(2762,13288003951264),(2763,2784864189038109),(2764,31455794831),(2767,12803069782666),(2769,17140329846928),(2771,30256759449),(2772,268892397672912109059738692),(2774,14175577119369),(2775,4257037183014427153),(2777,30256738961),(2778,30251761297),(2779,1996002546301737705101),(2781,10281059184822788),(2784,11565311006345),(2786,30253596825),(2788,66974433),(2789,30922330279),(2790,4257778537478040204),(2791,310071218169265385156247110810),(2792,12461893046950),(2793,21585846884890),(2794,66974409),(2795,26146316539996),(2796,7611458537466001),(2797,2079111937008140),(2799,30253593233),(2800,55440062998),(2801,17141403320991),(2805,3876132708717076),(2808,11759150042456590),(2809,11686719444245009),(2812,4476207318684493996)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30779,get4 s30779 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30779 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec58cb242a919615c85230f581b7cc981a7d9503f40f98568e0850e89858b789a85c28be58a32ff84f9627df5a7b982367bc45eb03285e9623c8523144c4f8eca2f2171a02921ee3b2898887a80a4c433108c4e899588760ca3b1474d1d28154517850a15e145a1c961ac29e5de5857615903d603d80e8ea5863618a2627c785568925863618853e1509f5d618e3821519f49617e3b68bc865e81f585714a8516892585313d84f22ff8016131584f80c9fde1969ff1612c48a24ec842080493324ca3aa24ea02d605d05613c84f6165aaf62ffa8c10f8d8160f846638ed866281f45d78209f76175a05960dce66abdaaf941feade41f583389885c28bc5817605851614b9f1d60be9fe1408b6a3278e65607df327d9865e7bc581b1969f29605e2627d785128a944df28f84dd080c202857503f8a9a1fe150a29124ec9368e7463718d903d24ce39624e8932808448b122a2ae89d865e818448b605848a196a085605e2fa198a065603e2ee170a25d5ecd7b2603a33534bcd2e43e499b266a1565d558138c6875e89f580f35aa33153ed4fa801580b8cc852a8c658078c6a27e1d7a30d600c23e81a55f751080de5ad43930e783922b8414300a801a050478736ea53905ec17a1e195f55fde446378453b14e850a148a26114ee1fe14ea2a55facc9238957d312f84c65f3cdc638657cb20aa9415efc5ae16757b335e8d868ec57a745a8e195deea8e269527b0baa0a5266d5c69a59755192d27a266463f192a06618fa061192c64219257737bc86427cc5763816a06e1bfa04d094c2527d682427bc575715b8c9aac955c7571857d5cfc08671d572f24f954d47bd1ee2ada8b55c4c09202889955c0d60e6db56ff2ad8aba5becca69fe413702f81360e488593d4c42a3d456f70029c495bcdee67d8893e7d5423b08e9ee608c9ef139dc63239d423b08e82467dd560f386a76637c8e3658356db1469f49152c54a8a4445b1068459194de9e79d8a5a73545531549f5e152a381154c5521539f49191c652191864282156d78cc85428c656d3173a3b114dc5367c78552898453714e85367d756c72328acd094c25208ea0795aec2b24baaae620886b15aad2ea20baae55a6ccda178c5e2a0a567702e967541ad06a2dd8be234e567f31a860676f56770a0813d592c2b228c56474f2868e61e564301fa9b1029c0a69a8562f58986864b350672c190653d4c3423d4545f337ab3131bcc6e51780e25114c6f0368c6d15cd62e15c81de07a93c158bd2f65e481e65cb52d758b92d607a92bd58bc1de078962d58cd63e34a96cd586d6c221c96b557eccce1de95f794385a94e9d2ce078969541edb1e4e999e1355cdf2ad19079053ccf6053497f1de897d323ccf633c9921321db4a6cd99066d545b33558c8616c8c8d579cb0e0d0a645172c5ca8505257873925685055c701fa73956ec2e682955b316b8805565c4d67f65593284a03e9e0a3c14efc18e06693bd561e26a80c85be8be557b33fa7c555bcd1633e943550be5469b0518b28f942d182cb9a183860a462556bac39fb1478c3be478553b0b9875154dd34e1fc93b554cce326c9552f1a0ab09546ccf26d24203874865a85e41af2428a0a08081ad542c4a626954fb7ce822e81a54f30668cfa17654e3544887254554df2e18b8e3dd43a79b4a4ce0e954b30b991e152ac60a2694f533d4a5c5526c31e845504775790454d2c0de03894a5471caf62e5a88e07184ba47149e32789349522c5d27c6487b0548879521c28ea1e46d301786d1519c72ea634a632e18a61515c25a5a653432c093414bac28e975420b4ba820950dc92263a417305c981947ccbb247c5143318abf118ecb92450462b2e58af618e862a059a77550bc16a9dd541b96a90f54feeae25cd81e65f0426703789ea099488b0c4888906bc1ae0af462fa23a89e18b537724193754f1c69a26941bf219886a06f53a7161994913ae38a8b8865e81c43570d584ea1e2537b38ca5b54ddc9da9b553430c2888926acffe26a532328f91fe2e788feae7531f37d97fe23fa6c94c6c432911531728faa9a91f432b1af83294c4c9ca03e530f1af82e20ca530b91e8d0d478cb864784e0f27d8e0d4bac1269d452c32e8a785498c3ba0ef9781497cc6aac947530648751495c5d67ec47531d483e5257c95e0735253135924b782a9d289e508300a85010d1d08241040ff0d180fe0ec436f2e6836d237c9fa2ba80e232a8872a2ea61e23751ef281a6a93d8e52eae54eaf3d88ead47acb9a18d89962648a163b0513b0bb9139478e55e2c551d7a8293ed393ce4e25051d3857865685e51bf341a94d46bcaba2b7abb10f3c1ea22889e60f34fbb2798fb9469cb9a462ca069a0515b2e198029598a61446c5a200684c5441e0a68708a5a87550e381a97f68b25077ae689a5417c9e24174ebb18a8eb941bc8920bd502f0bb9119401e5629d9441f2d9841d3fde2a63dacd6a8aa4f532d4841d26bc3be49447db287a45d098c0de27a8261) (ReplayFast.packedGroup 6 0x178f163a39946633827682080f222f88ca28c896e8e740f302a80f20d7845e8734413074800e180a26616b806a6518c9a52b84fa7d886b232e892221fa3b225b85465b1a39d003c1d201a994600386c6820400f074806a651a3b21aa855a26985ee326850263a85061d694ae7d881ce2488d2602a98ce7eba39e00388ca3f18fce3e68e921e887aa82586ee0d7a4d217041d301a84126518c9a19886a20a9869e13e887e074466301a887a1568602198487b01a994652b841221e89776188f6521fcc9a13e98fa6328d4121ec9a635a9831198c2de70c802a628441301a994619884121b1c27663346630a998cd104c06a65194ae32686b21ab850615685ae6338d6a79fa2627d7a07e0178c5602a8f163a3841287246579a5917214045ef0059325146d18e4bb423b08e94f9124c36a847446705985eea1141772dd87e605d8d4507dc63e669406b01a97b1068d8028cb406b01a8ff5057e5022b79e2102dcdf26db406b01a98ce0ad997101ee2eea33a02501ac06a5ae8d6a3e5406b01e851a633994601a96aaa50406b65186ae17785ae5a698ce14199a6068a3b280ba0828998c8231080b601aa9123c18f163c6a4823a68e8e3eda69a1199f628e1875e32ba36e22fa74200a801a0578139068d9461ab85de16b969a633850635aa07e80aa26205492da01a8f163a68e8e1199f5e12481f60684493248893e59288e28e64467054822eac481a222f892228c415f6da9e2237d815d07dc50679f9e8281fa02a198887a872822e8e9845e1159f5e04c83420e78a2e26e8ae2324815f398a52901ec07a63399464ba89c228b8d42aea88226da407b146807a18d856605786962698c4e64d8d6a80ba0827d8822e4da415f146807a18d856664d81f680ba0820579f6107dc6361598d6a41aa07e80a815f08b935d01ec51a01e815e1a586c663389c2651415f01e815e0b7851a14181f689998ce651926a27094861aba39e28b892216b897507dc51a01e8d6a05781f60b7c602a1141f7141988689898ce651926a52189c226da39901ec51a1418e8a8eca2f68208c829128f223f081f61a581ce248807a15984927d8407b073892234989a68bda3b2320a0829128f223f08f0a19580b6056846689998ce7eba39e21780ea01e887e7d8ab7639b8a4e01f86ee0b7832617041f7141a2f68ec8c829128f223f081f615986027d881ce2488493003a39e7eb98cd07dc5068bda3b2320a44a3cc8fb63cb8ea23c88f0a19580b68998c426339fb68bd815a28b8a32267896e07da39e0ff99861244e8b35a8e8a5aec852872506b35a9f5d3a2cd6aaaf99a5015c22e054845e115835e0ff8e8a0154f97214a1cd3cfc29e8734e8b07c8e9e3a240ef3158f163a38e9a01780ee81588be28c8922ac09fb12b3cb1a6da49b72488a2e25dc8be2b3493312299a5092dfb208ba05508fc23e809822e81e423f092823e7dd4413a55845e115835e10480f222f8a2e28c89b626e897641a47a716b86ad18fc63e913471b021a981143de1a785850d146c51a61e98aa205854b20785232088a41146c71a146a27e35ea2a9146c71a6028522146a381142c50a889451f89f854a7ca450f0e4a195101c40614796d9142c50e142a3191c6c71a24c986a3cf96ba62387a618d8f6667647a71e98f95623d8a65aecf3e5ae82b263356bb3cf871a5ae8df279699595aecf3e40f86aa17799e263399465ae99353cfc71a24c986a3cf98ee1a789a662987a662358ef3cf89323e5c6aa3d9c8521324f3f66d89311e9cdf2205869e99e471b6f798aa63b893264899c202199da16b85de38699466478ff6a07a9821c68dca5ae852a84686ee8da825aaafa07e8eca2f21d796360568f660b98f3e3e587a5676ddbe675cc7238659c340f98a9441d10609659b7214a15e8f9a1b1664c9d228b58ef24c885263b58d77c49fb2092a1c5325cce2350a52a7288c9512fc4c212f8c0290549336359b6e6da8df224c8e265bccafe2c48ec124cc6b224c98d661a898e0a386a617799366694afb2d3a71924cdb6e6da8df261e98d661a89321ac82b22be9b465bca2ba1498cf28aa4afb9d7a46a2be8e2524cdb6a61e98d661a9b4624c8f269d796026699a96135a5f28a859738728d6a87354f716494f563be1c635da1cd635c6b261e997263b45170f882aa145586b664829e61a869e5de586b66482960a7986a18098d661e586b61a99931aa86b218098d1661c456aa359730ad82b263550833279082166594b3268e4265284f9656ce262c48145655c81e352594b00a882a351593764d8ff5414c8164145947644993d650df4e795593f8ec8d528ed5937aaf8d6a8bd865682059233fd991e14a85267d7591f8e18d6a8e059133568d6a8ee4a6b2078a6963ec81e39058f70a5807ea5c58ef63b8d76899a2aa143a38563be38e8df45c3838a0c6170a11d63ae2e28e185c289258d78579f12144a141325cc9627258d3214903e13246dfa3686dd633d8ce8ea8d6a8e958cf35d8d82)) (q (ReplayFast.packedGroup 6 0x21f86aa0038606634487f00382261a582023308d0e08c89a631a8816a32887d17dc00e08082261a78cc234385f61a8903e1b498a51f7cd163438a0aa9145f71a78cc292845532168822796844d14ee836096451b34983dd089c22617e424f4d69356146a59a4d4422708c800e080824e14e87de089895a25c897a208a5d6154850a17d982605d94021a19e15089c20214e8232a1e87de003824e205881e24c850a609863e6398d4600ea98a50086ea089985924cc20200388b33308c6a34241772ec8e5e05d47df14e800e0808232093856e208a5d6154d26e154453b14e8232205885a208881e0ab87dd14ece96216424f08c800e0809e5a093853a22c893224eebaa28b493325e89c22808146101823a4ca48b3355800d14ec24e08c800e080853a25c881637c8bb2003885a3898e5e0a282ae2ab840657e863e608453b003820209cccc222c424f08c9e5a216857a20882ae11342336db823214e824e216857a0ab85f908cc53a6f7824e00382023308d3a324823215e856e3899e220218b129c14233003853a093827215b4227089980608c8d8681f48b31b48d0921ec842635453b093800e0808cc27839b6e1a58d0d093c00e0808cc26f7853a670824e02e805e37d8d39093c24e10198a9193e1ca361a19517ec5fa3638d828cc45fb8cb8d868e9453b00399c2093827349b8539093c00e0808cc217ea4e6093827e0a1827219382421a7865a269464f62086a618183e117ec00e0808cc26db824e1a78d4234e88b2aa285f9093c00e0808cc26db824263486a9090cc6a1818d0d08dc2420938235167c86621a9311090c2427dd42030808245104ccce11ea5c2abda44108de06a08da32d080c64e003820233385e610488161674413003820219385e6104464f003820249b864e15b864e14298a9090e006090a025193c20200385e63339bde170c6d2343457700a9715093c24e08ca079089dfde806875e8044203080800e089967e09145377508139091c576193422708985c2003820231a83c62eca7662d38b724c28536208881e205824612287df1018a41170c7de101857a62a453b18f99e514dc226003820231a85c214e9b6e07d8bb20f1a7662d38b724c28df214d805f021805d14ec00e0808c6a0899b6e9d98b4e0f18bb22dc930a170840661e848b127809d0b0cc5a0b042471818c6a2ec83c69d98b4e2dc9309089c226091887a678863e122853921ec22667894021a185391e8d6f6785464f8ce8d5a8cc45773598d868ed424708982461939b6a21699e218f828a15d455318f99e1091c55219399e2613981a0919401193c22614e99e1154c202089800e18785526788686500455324c81ce25ea32d147df8e8088a5a80d4407101851d122c27a1934227003820231a8472181893a122828e3af85521a884c6005801a1e88822089887a332890a3444553154848924ec2026da800e12287a220583c62ec8c6a11c88220879db2780a99a242887a26f897224ea64a91e487b2719c2222ca7f9122c48a678457724c8879080c57615b820124ee5c25be49333588d8e8ce487b359a3ad15dc20215d86a21704577080800e1f785c21a5857621e893a678457708087de00381be1228576678487f214865921ee7661b48cc634347df1f7893a67947df12299e51e8c93a67a46c73608d628ed457737c85761b48e263d096fd080c7a240f86c6120820260847a31b1903e60887a214e47ab25e8d551e8d8221a193291b4cc6238646c740f984a6084663898a02a16fa2f1196d0627ec46470c7910507dc0ba07d420318f826e080453b89fa2ca196a339142c53a142a27d170c932154c93a66945472569991074c26e0744537127960d137d08260d42772ac8e4207c4253205881e415422f55aa19507cc646438400f00397b1074c0ca106a9dd068c5528cca31a1559f39054cd4a02a40ef5b5a22502ac5368899f3a151a33101ad7727ce405709481a27ce400f01a800e91681d215899465a687de326899e94a864a16b869a1a580ee015a2668ec9f6209da02e82086d202a83fe054822e3c18e9e07c40ef5f283f9015c1d201a800e6518c9a94a864a1a5869a16b87de267969a15885069168d6a633a02a7d7a07e89880aa08b805603b4493117824b0929f11104d07e6da423f08f989d09dc45687341d301a800e65180f3326994a94a40d39a59959003c06a003863615681d203c994639080d21a79b6a6dba69620c845287340d3074806a65194ae7d8800e80b8636156a92a820822e32684fa03380d200b80163909e8e500a69637e84de0c692ae124a385074c06a0038636156994639080f2074869e6da9b6e9a588321149f05074c00e18d806a1569946326a92a39084fa03480ce074a95600b801635aa02a81f822e5008dfa9a584de0c692ae8e0836a84641d301a994652b906903cc06a0038636156994632684fa00584c61a998fa783405fa488e25003c1d23cf81d201a800e16b8602899841214185621a5a3b27d886d2) (ReplayFast.packedGroup 6 0xe80ca1958246330a91634381ba0b040c36db80ab216803a0a285f901ac49e343403b05d80f201a803a15886b201a817600e856203c80a765580a66f7403b02a9b6a05d806a00e8f1e3278d4a03c80d102ac17601a803a3c78c9a35280f2003881e02999ea629940a07c867e09480ed029cf1e32780c2195995900ec06a05d80c203c800e01c80a66789bde5009b6a07c8bb20f1828e20788162168cce63985aa3288c9e60b882208d803a399839228b835a2398b55029c00e05d80f201a807203086560299b6e6698df29d9abaa07caaf6331857616a40a705d806a030865603c885a3f7817601aa4fa00386d203c807206f8476679940607c8cce63997fe3428236750854501cc55e3308c9a5d58d3a20a80722079b6901cd7569a5a156266857616a848101ac07201a80f200386b21aa860625d4073091806a03c800e01c80a650086aa1848405029d40202a98a501cc06a05d8c9a390800e33080f2029a4ba1ac406b050807205d806a156800e6789bde6da869620788162698d161378119050c17601aa4fa00386d201c81be03c84760508232aeaa7663048be23438a2e1a5861208f93c9050c07205d806a156800e6799b6e1a589a634581d6046d85e09c897a0a7407305d806a03c800e3308c9a01c8d3a0509b6a1a58d162428a0207d811aa46881ea7f41f701a81426da80f2500885209241430038cc205d8c9a01a8d3a03c86d237c8d0e788869618484924f2406b091800e01a80f233080a6500805625e81f615f40a705d800e03c80a60508df23268cc211d88161b4885a208881e9a8803630e8a464678b1a11340a705d8c9a0038cc234e406b03c8176003823a01a80a64f3940a4db881e20581f208084dd029c06a08e80f200380a6154935e07c907e080c5f215f40a708e80f2501406b08e80f24f2823a03c940200386d205d8c9a330823a03c94063438d3ea40881637c881e28080a6389975675496f20939d6a080806a23293d5101c23a1aa84066294203080a331101c6066184273356958507dcc6a1878d1906bc3be44540ab08e891e02a414303c800e6db93ca01587aa08e411b25e8a3103cc00e05d811a03c81420a5861224786a610185c2054d86262a4143003811a03c891e05d98e607d814207c99a6608881e0544143003811a03c891e05d84763308c9a34f8f1e13e802e00d81ae02a827262940f303c811a05d800e05084ee17086a666985e618185be61e84ea150985d170c3c62ec869e2078a6a13d8b4e2dc8bfe4c244ef13b9b6d16fc5be89a44ef13b9bdd16fe05a197a21513bc1421a780f2046817600386d207599e662a8d0e13a8c1294984fa607801614f8556131a261075ccce170414303c811a05099a607c85be6da8176075800e09481be11d907e1b48232aea981661e97029a584ee618a8e21d145bf0509b6d094ccce17c8c6a446414303c811a05d8142207825235281f20689821050c85a10e80f206f811a05d84760039bde67998aa1b481f20688cce35297fe389880e2c4814216a40f305d800e04680f2101800e05d86a618194ae103d86261e44073268cc263e8d3903cc176046800e33080f23268d3e3c7840d03cc0f222c84810a7c6c6356a3ad046c11a10182a60a78769101c11a1a689a61a88176156800e101851633385c26da45175618d5a198450b81985be8164407046869a2698176156800e3308c9a34f8d3a19286621018a0a3609da5101c11a1a68d1600342af7c79ef61bf9f45080e07e190a2f1046c20206f81f605d8476003811a6da99a637ca7661b4823207caaf6331917249b81d616a8e1a5838746006803a3728319046c00e05d81f6080885a0a38bfe3048c9ea6e8e662d38b6a0278d0e06e849e754848204b811a0aba8ee0758a769dc428f207881606f817611d800e08c8502678802aa7b81f108cc6d2401420307d81760038c9a33082026da86d2a408d3e282890a089e4fa27242033268cc211d881e34fa6a200b803603081ae4978d0907dc176003923a09184763308c9a7838c5e30e4177089817608086b207d420307d8176089987a00386a6181851507dc2320899b6a37c817661e800e142840649b81f60174177089800e0808cc26da828e05d8612170428f08c82266da8df2080817618f828e1939e221178769193c00e9398cc21a682862698d0e31a86590a3c28e270893918fc17608c82266da8df2003820218f864e3869e2284c85e61b799a5193ccc21a68d163438bfe9b380722ada4e118fc20208c82266da8176003863e66986ae1798df278886dd18fccc21a687dd05dc5fa05d82266da800e0808cc22708d3e2ff8d0eae897a505dc5fa0899b6a003820233085c2193800e08c82266da8d5625689720808cc234199a618f817621f8a2e34f8b125fa487f4878d3234b41772918175193c57a0ab864d1dae1c6360a1c91b7c45e47445f709aab59089c00e08985f61848202330a13238682323438c6a919881620786dea36876a69a45f708985f6))) (q (q (ReplayFast.packedGroup 6 0x836833a6d984023bc8efa3b6909640283eeaf8a6d60b68d522cdabae93b428f9a580110a2e6f2723427f2e68012971a9e65e842570048b0ea2d8b9a2f189d6a79ab66901825609f96a24b3968e5a593a637c828a59c8232589428b20a8e3e597833a3ad8b3a9bd427f004a9e65a942572e68012971a9e656f423f0f3935d004c012a1a87da1118b0a55780121f68b0a287a6720f287da2c2a86a10c844609e96a108ccfba9bca7f1034cb3e39540132e680d22c28bce213801108bc63a3aa83d106fc3ba078a7e28f583d1004cb9a0348b0a2f3844a00481be4a6a4065528b0aa2d95522288ba220b952a509883254387fe950955628e8aea536868608b41bf20b87fe95081be38192ce26b939d06fc82e1ffa5422c28832a2da40606f80de08c823e6a39ae26d4833605d423f037820e09583be09f833608f99a109fc83265b425720b9981083c68608342335a5962e589820f34a98d906fc7fe2c2968e6b683be982a54236a908a6cc401355880121ff8b9a0348b0a2f3844a2f189d6a2da4065a988266d693d26ce9a9e68d81be2288af203783360de8ee60b88ed23b18b3a356a509004d5622e680d22c28bce11296a64f48b922c2a8b690180120839b5a6ce9a9e0939b662e888a22bc80de0cd83765baa53e3b18b327c5420f5809b65004c2026ce9a9e037833605d82526bc818e004420337e88263878daa42283be6bc40d32e682020348a062138bd1034c2022e6a40608c80d256295724ac95a6208946e0ee89ea2e4820e02795022078eb6836952237f825a0ce84d29f882da951420f1fe94ca050c63a0d38ed5034c232080825620880d24bf827214e40d3080827208082562088232901825a03482e690187ee498a5ea3b7a57e0509b865f083323d541431fb926297a8ed608887fa2e1a406a6597aa05097825c989ea0834273213a445095c2566f342670ee833208f425708c82029018256502a44610d82661fb87fa49897de654863a3bba995099d7de69c8f726e642575028232080825a0b9a4060958dda0c780d210da0b2098cdb269c40d30b980d1095c25a0b987fa269818e0f98ee23ac9b9a1a28265034c0d29c790263baa5ea0f983ba498818e1fc972508cd43e080a4065ac92e25b28af203789ea22896e620895ce0cc81e224590ae0b68fda235886e72a825a0ba8a5229696521fb87fa0d396865848ea64248e3209882561748e55083c68a08c42032e6a4066dc8272281890aa2d8bd22ad844a90c882e083880218282029c593ce5579b369a289fe0379f3d09ce40609c844a91183ca55796a20b993ce6cd9b56245979d09cd55e6dc827220c96a290193ce6bb9b366d59a9a2e489fe0ef8af203788a20cd96ea05d82da0f29caa21b88d666a8fd20798d2a432427309c844a91183ca5a8955e09ee8365e7427320b9b7101ccb8201c40c742ea3d608d40c35608b8aa6b959a250990a03040bf02f80c690e426b0649add094caee0b98eca0f9424f0b682e66459b65091caee0b98375090c8e2a8d423f2bba5ea0b98ec908dc9ee9544233063834508bc1e634aabe2400900e4028fa23d683b619a87621d98aa9080c9861888989068c2e6068a0ad07dd9d27ee41d768887926a241d301b9fb906fda361e49a9d06acb0e9e541a35fe9fb905dcaee0b98eca99841736d89b3666a9b5603b9b49054d8b252641435ea80de4bf41375e7806a557411b5858d16073ab5d03cdaf66c59b0a66380ef34a97e5034d3865d39a3e2459a55032daaa6b28c7e6af40c336ca71e2df9575029c6ae867406b10a806901ccb8a3dd406b2c3a751017d34a622403b2b68f61003c17600e805e003827e15886b205d803a017800e09f8562029400f01c806a10380726da9b6e37c8bb201a803a017800e1418e261b48aae72c8922030a7662108b4e2dc930a16b869a18493ca635896a850a1ca7c496c687040c300380726da8176017803a386a91684c869a184887a4f2407301a817600e80722ac881e054407301a817600e805e032800e1a580726f798c6207850101ccd16269a4e6386a4fa84c8516ab085e901ac17600e805e003855a9228c12090405f05d803a003806a01ca48a9498bfe30680c2017a92a6da9b6e34380d21048625017e48a32780ca0179b69030e48a2ac80ca216827aa3180c23278ca22ff891e0219c0a5cfa9c2a5c81360e7850e06a96f622a40d309a96429a5826a590917213f407301a8072068987901cc17600e806a2ac881e06898a901ac17600e806a01c855e0309b6901cc07215f40ab2059bdd01cc1760038c6a01a803a0329b6a6f7881e01c85023048c9e343848a39940733308c9a34e881e0fe406b05d803a032800e01a855e19580aa0309b6e01c8df2aeaa766abd95c65178481030c17221681d212040ab01a803a0a085f901ac57e003817600e80aa03080ca1959b6e4f2806a140845a20ca9de08b40c3032885a106865611340ab02a80d2030406b1b48c1201a97a5034cdf200386d272c8176) (ReplayFast.packedGroup 6 0xf38aee0d7881aaf189d60048a0e07d831e0dd939a4fc938a2418db23e18cf29f793b606687f24d341f704682020f3843600487fa0738d1633c81f6269411b08083ce0d78436206a446096966e4b9833633c811a41996b657d849a595aa9e1e4837d126c0720808436911825a004961a4b987fa0d681ce5858493345819680e411b01c82020f392e633c8436206966e911825a2bbabc627596ce241811a595aa9e36c8f869f7968a06587f2585411b08083ce4b98cf210d80121fe81190f3c20210da446096835e20680125b09ab20b983ce0819ba66728d4234a84920c79a521e4a111124c7fa64a8d1633d867a212a3510f3c01208084362069ab25b0a446096930669487fa073992a6748d160f3448baf18a7e0a08f51116d43250a86c25f944074cf93a21b393610ddc1920b9845a0f984060dd445b0738f6e269440f0738d162698cf67e743fb0ef90350f3c2e60f99fba3b78e520fe437b38686ca378429f33ea709094c686668424f24181ad080d6a60048b926d382021ff9a3609397a20949b3a0de829e4f4a84ead9abbe6d68b962758cf22419b660bb91cd0a7c3ba06489f60fca0da3b88eea6d98ff242a8cf20a789450dec24e5e89a3697f9561094d7a26d3840e5e895621268b961a49b65093da360938f5297181da2e59b660bb82526ce8b16404901e3ff8ff24dd9b5aa1393d20648cf2377425368da5c62e59b660bb842a3d4937eada8a0e25493d2ab9873622d81928079fa1093d5620b8824e6d9a67291184324f482520648ede3b8a57e3fc83ce6ce8af20de88266a743cf2758a0e9899b59093d5620b8a71e4098eea093825392c93d1080d6a60049b4e2e480722c2a4f66d98a3a08097a22e982521039b3a2ba887211693d29a5a84e6a79b5a33c833a51d83cd116d7a20eea63698a9a9e3b5833aaf0440f33c840e4f48413288abbd103c3ba06489fa417a62a6d68ee22afa40e3ac9882076868e09742535e895629969015080c07293d9b660f196a655880126d38202093c206ada9b5a6419b39080d6a601c956209380126d38b0a4f4819208087520f9826a6a79b3a3b78daa0cda56e0948a62035a749101cdaa3b783fb95b926509ad2664098eea0b9908a0f983be4ef99021fd826a4e743cf24188a2276902a3f989410f1c3461e7435b9e88e190d1c73e38640730d19b725b98072437825a00494de406835a0f395a6aef89d60989b9a2dfa56e42783d226987f20f143d306695790f3c35a0d180125b99b7201c90de096844640687fa34583ce21c89a60668cfe569abbe2759932251a03a3fb829a95b93660e843cf4069b990d6c3466dc96e601c90de0968012537835a0989266405a56e5f7909e20483c754ca59d0d6c34600496e66dc807243794de096901a1fe835a269439f0668cfe9b98b250d6c19a0b99b9a21c835a2c58b3a4078ff233f894d01cc072502439329382e653d435b21c834f0b98a629068b250b0c90649640736dc827201c429f9e3aa1a395428f48f96cd01cdb7200480725b9825a28e829e11083460d38dda0b087f254c835a0a386229e08392498826287ca1de98a9d4a24a94b50e4c4422c380123d4834288783b10a3c35a6dc96e60d38346064829e110825a0048dda0a38e527f0435b5b9834e0d19b720a7844208a906609f97de4cd9bcd0b0d6e60d19b720a7844200482c10d3c0125b99b721fe83460a784420b043470049bb90a7db725b9825a004829e0c78dda0d1834e0d695a60ddc2e682ca876394862282b435b0b083450d3c84e6dc4347376831e096957e693a5060b98aee863a0b210d97b50a7db725b980121fe9bba0a782c308aa5850a7c0126dc96e61fb9bba096829e5699b263849b990a7db725b9825a00487ee6ee953201c8436498a62a28e8ed64b0822256997de6f3a6c2076a40d0a3cdda7f09fba36c888e9f09a3d09fcf520d0873688f42570648b8e28e8a622d092c221b89266d5a40e9bbaa4108fc0dea8f40132e68012ad9823ea7982564e7a5c62c3a8b690193ba4f092f64d7857208c42572e68012095a9e62c3a8b608f828e6b8a5c65e4829e6a3a7463bc90969088eda2e983be9019b2e6d5827e1ff8a822e48e325c79b52a37818228e8aea36a90322978902395429f004a9e62c3a8b60a3a6966d5428f09fab9208f8b9a004a5c6a79a4066bb9b365e781e208c99a908fc27e09580122c3a8b62e6a5c6a79ab669018e3e0a393ba4bd93c24f383ba37c823d0a3c27e38f82560048b0ea2d80fa2e68bc6275a5c6a79ab669018baa0a39b565e49b2e484a7660ee857266787ce1a1aa2a06399021fd9a26a37a0da45a95d66d4428f09fab929018012a798b9a9718b0e095827e38f882a2f189d66cd979e6a683ba050834e0ce8eb66408ed637a8dfe1fd858e2ba8b920f283ee0b697ed09fc012a798b9a971883e2e68012a79ab664f480122c3a8b6a799b5a095827e0ee8b9a0048b0e2f189d6a79a406078814264087f66dc828e6ce8b9268d9a9e)) (q (ReplayFast.packedGroup 6 0xa78b0a90da60a2d3884a36aa7668d98202269429f00481f61fe828e0538d1607389a67ea9fb9029c0121fd814e34587ee0a3962e02940d303496850a3c84e07d4203224873a8118dae4ce858641241f701cab925a840d35ac82c25b240c303080cbae48071030d5ce01c88225a840bb0049692004807202e80c22c280ca570a4362de87ee1fea60a59e960a36a962a0f08bd9032c8225a440c300496bd02ec84e004969101cc01201c820202e828e07da6a691189d609694de03080ca034829e0ee8346284834e69682ee36c8cf20ddcb16473a56e2cd992d0d3c87228e89063868daa2df901240792c23fc8e4d0d1c28e004807208080ba07d80c203280d2911825a0a7837e9a989d60d1938a4ad82ee36ca6962c583d24e690122698f9e1fc937a4ed43470ee819298a8ee233c8ff2377429f004807208080ba0a381f603080ca034a44609694de9a989d65d482ee36c8b160f4a56e5ca909e1fc94ce5e140d3911825a2ba97ba8639a51032c0c2080807207da446096828e9a989d61fe80ca0de89a5032c07207da6a60328a1208087fa1fba44609680c22ba80120a394de27580ba5ee9b0664a9ba638c8cf6a0d95823868daa1cf8e569da83a242998960358fe245940cb08087fa01c80c207da446096a6a6275828e03280d20de934d034c28e07d8202911825a03080ca21c88be0648375032c2021fe87ee03080120a381f691194de01c825a02e97ba4fa834e6c1992a56090429a58ed6a009ab1030c20201c81f6911825a9a989d60a380ba0048346034901a28497ae6e09a426e283ba33c82ee36c890640580c20a7a69664680ca1fca59a6be40d30d180120a381f691194de0808072096a6a627580ba0e380d20ee839e4f7938a41982ee36c93f240589064ad829e9a5934e4e687f296693b50e7c3ba27581924cd83f23b88eea3fc90aa0f190660e79a410f1da5a0e7ccf236ca6fd034c9d64c097ae5d4819241982ee36c97c633c89062528ffa3fc8eea42880d20fd438f5ee93ea6e09a520ee906686393aa6e98a965124347080807207da4460968a3a004828e537a6a627580ba1fb87fa26983464068a126e097ae6be9b8a0668cfe0ee835b38c91990d1c1f608087fa26987ee01ca4460968a3a004828e537a6a627580ba67483460d693024f793b60ee8cfe4198e3246693f10d6c1f608087fa26983460a3801255b434701c81f69a989d60a380ba00497ba4fa9b8241981426e9428f01c820200496c22e281f69a9a446275825a0a3965636c83465ad961a2df901e3fc835a4b98a129a196cd0d6c20201c81f6911825a0a3965636c80125b083465ad8b7e95b909e4078ff2586a6a62758b8aaf996161fc94ce5a2434708081f6911825a0a3965636c8a3a00496c22e280ba57490665b38cf224183461fc968a38ca92e2cb434708080ba574901a4b981f641996ce07880125b089062e291e6585428f080807207da446096a6a602e95d200496c21fb87fa5a2828e5ad835a586834628482c25b343475b0961633f92e607384910a3c07208080ba57487ee5a283c238c81f600496c22e2901a0d190664b9828e510429f2e3819a0a7437f0ee94b10dee65a0f44377911807208080121fe835a3b3434f02e820201c8b0a00480de0b982660d397761fc87ee5c697460f9a41a9c7434f09983be05d908a0cd8daa96b975d0d1c346973427f275a67209641f72138201046c3ba50b40bb01c820210da446096811a07d80ba4068206122957656380ee53b40bb0d381f6046820210d8072206a446096abc62758baa09f83760df839e29f8f52956808202e8a2a21289be0e38df637b83790e7d2b655d95060648db233ca7c50dfc20210d807209f834e07d811a91180121fe835a0738d1633c837e0d1a5590dfd2b6a6b819280e437709f820201c8436af18b0a435427f0d381f6046820201c8436911825a28ea4362deabc62758012283827e56392b633c8ba224181922528fe60dd95461fc87ee44e831e103437738c83f90d3c1f604680720808436911825aaf189d6004944229f8f52956918e12280d60d9884a0b692e6ab9868609f96b6586a576356a34109fc20201c848a9568f5210da446af18a0e0f1873507dc11a080843601c881a911825a00496c25609ab2204a55a463848a6c182da4fa8e32307992a1fe827e694906636ca5b66e08a7a88a411b080843601ca4362068b7a911825aaf189d6004835e0f3811a406820607d82e60d3831e0dd88722c5901e4098ff23ba839e26987f20df99066c38f86696437f33c80c90ddcd426aa9b8a66f9a4233c8d2a3e1a12a78a9af90d3c20201c8436911825a0f3811a406820607d82e6af189d61fb87fa33c837621c91ce2ce834e26943776be99be1b389a507dd6b65b396325f9411b01c82020f3835e10d881a911825aaf189d6004811a07d837e0c783764e693de4e28db23e183d254d437f1fb87fa0738d1633ca5ba4dc93b61b3934d07dc20201c8436911825a04682e6) (ReplayFast.packedGroup 6 0x6f298a628284d619989cd02ec0722079ace02ea84a18e40a701c96de1fe89a603080a5032c9069c340c31fb80726c7807238c99e24f880bb20897d5029d59e01cc0ca030814eaef89d601c80ba07ba84e00480a603c813620790de09694de406882205087f2034974e5ea902e5f040d333c80d203d82ee0dd9af69669aa503dda3e6109a5632a80f5034c0d2a0c414f01c80ba03080f243780a6207825a20881421fc814e5d3976a51b8f865e0414fa0d9502548a59a550414303c817104dd0de09694de406882269397b66dfa5060bb8aea4058a6655f9012a138ffe6e88fba67140f302e80a603090de096901a111807220880121fb87fa04d8142a13abbe27589a6498825a28e94de33f819a03c8e3246686ce67341432698cfa2698d1649894de06681a228e957207d887227c959104dc0ba1fb80a603090de096901a01c882200497b66c09b7ea0d957e053a84e0ce9ba243b99c5030c07202e88220298012030a63e2c384425378bd6207815204d81fe1fc81424bf93864eca59a4e5414333c81922089262275825a28e820288281429f18a0e5ea4203064882249889d64cd83f26ae8ee22838eb23fca9ca37799b907fc15205cc172201413705480ba03084422c38bd6275807220780a698f825a208801269397b66ab828e9668a0e6c087f204d417301c881602e415302e80c21108b0e2f589d6029a63e09680121fb87fa0548a0e64c81722698d160668cfa073a03a21c9436101417301c80ba1fe87ee20880a600499267ea99c64f997b6aed9b01054c01202980ba1fe81ce34580c21108b0e2f589d601c88222699faaa938135050d7c20d6978104dc1365ed40c302e827203041374f99ba20509925030c07202e88220298012096813620780c2054a8361ed415351b974e4c19769030c0c2693869255f413702e80a609687fa04d8172a0d815105cc0120738d1626992b2029819202e8cf63de8b1d054c13600480a602e87fa0738d160548f7e269415301c80ba208813600487fa0738d16215928a2c792fd04dc0ba029825a004807220897b6a0d957d02ec0a601c813602780122e4880a1ff882a05c882e054a7661f387ca34880baad9a84e104abbe2e589d608083ba08f81fe6a499a21b69b5107fc3ba33c824e36c82ee07f833a0dd9996a829b2d093da265f99a1d08fda8a6cf9b2aa189999080d78e5e597925f9978902ec09e9d98b0a4538b9202e820209383ba0e482520fb950e9fd8ed5054c152ad9a84e1048b960f29a326d29b3640b9b55054c82e20aa3ee05483ca99c8a225e783ba68c9a9a55790b26cd417301c80a604d87fe20a801205c882e796844a911820208f824f5558f8a68a4203516975a5d093065e54173029813600482027764153293839205441370298072004817204d843ead9a84e104abbe9118b4e275ab922e49b4a5469b566cd83ca24188a221c8aea5f991ce3f58d220b68caa39991ae61f413702980720048136ae49dc506be76298a413705c8072ae48b0e0d780a601c80126d292264f3979e48a8136064842a20c937e3d4820a352a68a66a86b26a6a21e565987d05cc0a62e4807206b817209382569509556029801201ca5423dd8cf20eea4863bc8eda425aa6264087f66b98e3245e425702980126d2955e0f2a6722849b560e099a9093c0a605c8072ae4824d094d24e405424fa0d955d05cc1ae05c80ca5e7931a0f2417301c801206b8a4eae4979eada820605c41af029801206b83fe0ee844a911823e3dd95563818332893a62908fc23ea0d929a63794d908fe83655341af0b081ae09380a601c825695095565e58e066cc882e0649ae65c78ee23ac825208f42574f3979e5579b36064882e6bba68a5c78eaa08f424f0b081ae33c80a601cab924f3979e0f289fa99c8a0e20b9b560939aed06bc2c2029807206b82564bd929a4ee882e0b991e24e7425706b82c233c80a601c81920a78256516954a20b8dde54a8ffa3ba971d0a7d55e54e9b3506bc07206b826bae493cd06bc1ae5e7825651641af02982c227e8cf201c829e64087f6ae481ad095c072029801209a41af064955e6bb81ae0ef8e325c78b2a3b58ede3b88eea95b8eb209542c30298072004954e6d2a5423dd826b49382690a7c07216b99390a3c3ba693a0da6df40c35d180c2518420301c882e1ff41ff6a3abd66a141f7550958a55c8e3233f89da466414f2079aad034cdb269582c268f40c34c1975d02ecbaa28fa6729118b962888a120ad8cd218b8bf69ac40a701c81f620580a62078822ae4965257396869669669029c28e91180ba01c8012029a86e0308b0a90da6a64538b4e9d981fe1fb87fa796825a982a366053873a1cf80d107fc0ba0a3a446029a86e01c80c29a98a1290d8b4e9d98d225a394565f99695034ca12116a9a20a682b235740c30a380a6a1ba44603080ba00496a21fb87fa0968d160348a122f58ab607f859a21296865849d0258e40a70a380ba01c801202981f61fe81ce345814e)))) (q (q (q (ReplayFast.packedGroup 6 0xa0d92f1148c0721e5a1b10cec8220ce94524a494d263795169cd95210cec0722058822ae492b251b94ea0cea7d20778ef23e895421908ab281544032058822100852259692c656d961e0f098fe59aabaa59845232058402911825a208879614884d60949f0e03992e2aea92d1148d2be56b91465884403208927e508941e50394160ce83c2077943e100a4363be8b4e97ba766348952d146c51a62a851a132ab2a148451b150851a6b4440f1039101150c51a06295a215d879686493f61358252501451b0628822163951e4e4976665d80da1508519163c18a15d882220584921e5a192150c84a003449354f84de163440f13582510ffdb1e5f5a59a69a418b06284ca18b83fe20798a90ffc18a0ff87f2290882262a43ff188818b0ffa69606283fe90d8b462ea8b1aa749e5a10388465798fca386440f0ff818a90d8b462ea80722c6a9d22d48b4e216a5ce2fc85de5bb8541062c3fe9a5818a6b483fe003818a2c687f2029857667984d6212a6be492878e69b418b103800e1fc80a60ff8b1a98288228ac8492ac6884a179818a17e9765062c5762e485c265d99f24e4818a0b68d4d170c5c2966a63265745c34daa28a4e045431248e19103d6e20ff840e2c6a2b200380a621289b21709636599a28a593440f20596e10ffc3fe182840ea0e82da206881e5b99b262e497de67a818a502440f6f7881e0ffc62601c862218983fe18e863e2089ad60ff862618e863e0d08b0e103918e01c84d68a4a2a6153854289fa1fe1818f6918fd2fe5da8b0e01c8baa18b9736ad384d6a798b465eda9d2184c19233c9fde184a2a918ec3fe57388225b946270ff97d62089bdd17ec3be5cc8e32003838a02997490ffc60a0ff85fa132862e29045fb18286262ea8b0e18ea9e6ad38b46a7485fa4e59aae637997917ec3ba01c85fa8fa8ef23e8863e190ca560ed463f66398de6c045fb0ce83ba01c936e17e84d641993da8a9463b189860a4b8966a5a1833a0f0a9e6ae2a4465af89d6096963aa8281de5b2aa864198ef65ac8fda1f0462f01c8859189c60a5b79b1e6b3940267884d62e4a59a0629a6a0b680a60e88d4a85746231328859182c60a2048625182c60a20586225b9453b4cc853a60a462720597dd188dbba50298de67a460ba7980a917ed3e6475936d17cdace1dc97d517ad74e67d9a4e69586da65845e74eb9a7a98c9989176c3ba1059a1912dc4b600680722bd8b9622284fd170d2ca588a63259645bf58f84d659b458f53fa59a51a45771a0868e4da45731a0868e4af42d30b48bed105cb92105451b19f81de7c2851a8144563096831e9ed442f038956631b98de10b455325a8f91151d44651e98de524453b6379895146eb82a7d450f1a0868e4d544ff9dd8f4513ede0248e44efa16931513ad84232a9a3d137c0a600344db84e86f684f44d32079bdd126c67e4944493a07871a0e8448b1c3a091116c0e2459441f1ba81f909cc01600b8271103cbb62ac841ea7444073058c460f143fb2ae8dfe3ce43f767ea5e66a042774158275053c68605343f3135868289f43d305885190f3c0925f441ff17481fd0f1c0a6a3643ab029a9090d9c8960d9439f02988b90e4c0a656c438f029a9e10dfc0a63a141b702981b50dec0a6450437715898f50d6c55e5cf434f37b87850d2c0a61d5434702988050bec0a620242c302987fd0aec0a67b5429f02982f90a3c0a64be42732778315095cac64c742531d684d9093e5560ea423f1a388dd004c01247a42330298e15080cad21ee41ff7d0948907ec0a662e41f7029aa1107bc0a694741a31b5a75d05ccb96134415345aa7a5053c68e51e414307a8231029c0a601c81426c887ee6db414302980726db80a601c9bde02980725b887fa653814e49c927605081521ec8845054e55a07e918e0b68c1e501414f02980726db80720299bde01c80a656896e20348e19050c34aa3f873e03cc84e95a40d336a8dca748825902ec0726db40a702980d279680b9034c0c279680a7054881e0348152029a54209687ee050817201c986654f9a7a5a0814e5df40d3054881e05481721fe80a6950825a034807203c951e539946a38c908503cce32029a5420968b8201c87fa0348cf60688daa7488e5659980f242441a338680a5034c07203494c505cc822054414f1e5a1b9050c1422078142030817201c979a55696020539b5d05cc832050c142054413701c8135050c0a6386873a37187fa37c8e262ab89a6050884a5d541432eca76641f8b4e2dc930a050415301c9b6a556a5426d78e1a36a81525e690165a7415301c9b6a3868daa9509b5e20b80726ba955a748969d053e8365a74143213884a37341375a0953e405977d03cce323e780f258d95ca03dc3c2ae940f33e78222a58a7465cc40d301ca87e5c840c301c9b6902ec7fa26980725b787ee01c9b1e38c80a61fe87ee01c8cf602e940220897d62079ace01c99e241e867aa588faa3eb8f4e97ba54a17694f2aa181826ed81da07a82ba) (ReplayFast.packedGroup 6 0x12d91f507bc0c6127869675491de571a6e207d9021048c0c612786962c1812212da406054cb9601c8baa18a84ee3d14123031849e01c8696754ab260488bfe311874a07b40cf540a8365d340bf0f0814a0ce843609180c61a588162ea8152128837228f8af60c3a7a6366832a11880bea73857aa2d80ce8a041530ce814a10d82460318696205856eac98c9e328815209d83710fcc86621888e90f0c14a0ce843609188160f08b96901aa1e5b997de56983ba3e285e90f0c14a0ce84360918072205a4065b9856243c437309696e65f7a836569433b0528072a7c80c50cac13aa43430f2bd8a3e2eaa89693b802e0b29d5ea24857909de89693b82ca90e42470918149093c10a3d2424701c80c61a58442216414b091881a093814a09180c61a5844e2079eb62e49a6e568a5fe5f6424f062a696091c4de09d824e052824620895a26b49b224c39a6d09dc24e0528246062a55a20882da6b49b220ca9a6d093c246052818a0318696093844e2118df221681373868e2636a8ae62bf825a04d9d225f894fd093c18a0919e5a21142471fc800d062c4de6f7881e0629bdd090dace6c79a6a17c8491062c81605dc8220ff9acd052d6e220896e257296de37c9d4220592de58d96820f096ae79698fe50e40d30c3824d031c14a03480c6062844210d817609094be36a881e091a4f609694a65c394ba4cc42472e494a65c3933260a984607782e2046424305280d220798ad05dc14a034881e57f414f94e8259052c0d2031818a10d8176053814a5c393320d7982a14e8246901805d05dc14e031818a10d814a034ab924cb98265c28246637aace9019891053c0c6062843605280d257895aa4ae95da077a7fe3be900a3aca39257aa40657b89fa993a80a57c80d6964414b03480c6052844210d94124a19446520947a151a7fe9018efa523900a3ee949623094a1052c0d2031814a290881662a414b109949d034c0c6052818a05d881e10d8442053824209d97de4c0978652f83be10580d25d4427720784e210242432038175053d5a64ad947253b8b0a05381de2039546aeda9660648efa5608eb2901a8b655d929ea054177031814a062849a090827610d84420ce837203683f25e181765db43f32e4a486a0d8ef20968eda93d83f6036817617643734c08f8aa0d85210ced40a0369b2605d9ad509dc44212595a5090c49a031818a0528276ae48436110833a03683725e0976a05dc3be2e480720cd879605d82410dcc0da10083ba0368b9201c879686e82430969f4a0dca67209081450cec4364bf93964db84d60ce8baa86e825a2bd88521a0924909dc18a01c849a0318436110814a09d8b0a8ac88520fc814e10b945253498de077951681a88c2087442f11080720fc814e10d842e132944d10bc44201c83f205383ba8fa8ef23e8842e53598120ed442f0eea3ea3bea5ee07784d6a2f8d2210b43f34a483f24a344cb135a27d09dd2b2548814e51b83ba214a3ea3bc8fa255083b68c6875e89f827653a449b031818a10d8baa05284ca2c28816125851a1e58852150849a143454314687964c0a1ba3e28523096a4f64e2451b4e6976e036824665f450f5ce83ba105a1ba096a4f665944972c284361108baa4ad814e51c94ee0779526135a3f23bea5ee19a8d22214842e2ac9c8aa74442f110814e10da05ea57821e12588c29e4842e7c844cb031818a10d8442052881656997de102d40a036824667a4403091997909fce1a426871a40e418b031884e003414b031840a1108402510827e062885210d95d24b980da15c8442203814a90188c2051a4ca4b59eed052c0da5a2963e5b0814a07789faa97418b031840a10d8442100818a4b9440b5b8840309fab920318fde796827f09f96e5062c18a59b427f20796de031843611088162ec88524b8943e036968615c966a58e95ce1e584d6077924a2b9a175091c332077a6c23bd8efa95f8eb2091827ea02433b1e59395094cdf6750418b510963e57485be1e5a7fe3bda57e3e3877610240c7062825203184ca2169eb6206881e01c983e52795fe3e29705031c252062833a20380c6100881a01c95a250180a669b84163e28e7d100c0c6094833a062881a003a446096840214384e337e84e1143e8365f7440356992b69cd8401031c33a094818a031840f01c96e1031c80e216881a19b94424b995d258f968a03696e20f098fe03196b641996cd0cec81e094c51a01c8622094833a1468542103850e911825a0b9939a0369ad69cda6a6275a5fa6ac440f15085220ce851a1e591021358576103940915dcbaa90d8b0a2faa159150c33a062952614882520ce851a01c8baa06295a64ad885a9cda4362c291022d1a9d213580721849581148c2520ce851a0628542148a44609688122e182e6423976d148c18a146833a0948522150d5a69cd88124ad840351c94ee6379581094c33a59b818a0ce94424b985be094433b146818a2088816911825a100833a1488542036ab9269f990e05d4543)) (q (ReplayFast.packedGroup 6 0xc9a37630c8c0e378404b012807246e819605e80be11c8046008803e11d847e15a81ca0708a360a683168328d8e35341cb11c80be2698c2a11e8c0e3438891065c19605e804a02f89a607281964588822205912a966915d072cc2a11e847211d8c0e11f84861e398e20e691822a6a2227598d1a1af86721f4917d065c04a02f81962038345065c04a01c91d905ec84a012c00e05e8c3211c8c0e11f804a21497f64ff404b02f89a630a847a11c802200f8c0ea15a23a0128d1905ec17a02f89a630a847a11c8c0e343a23a18d88520a991c29a991b905ed176065817a20491a1065d0be00f803244b821207780be2698c2a3038d0e061ccf6820417b02f89a616190be02f89a611e910aa3a818e7fc40fb009847aa0f402b10e80be1a88f0e049802a15e857e1408bfeab4402b009802a09c40430f1839e90784c500dc9220658cfe34581ce80b402700d80be2698cf63098c0a343a31e00980fa21880422849eca11188c648d40438c791fa01080be269807200981ca434819680b404b46d81c1010c026491403748a8027009914a8c7802603e8c2630280722848b0a48c859e3af8d0a37ca84e9a991f209b8286a508e75009c04205e90ea01090c600991120b688620b982e24868a8646c4027010817a03e802600d804a04e8b120fc8a0e488404b0108c2630b8c363068c0a43690fa010817a03e8862009804a485aa420c692067be89fe73e8a067bf404330280be3098d0e0618c0a02f8c2601085a200981c213380a608e84fa48e89a61068c51061cc2602f80421688c0a34380be009804207089a60618242215853108ecdf23898b0a8c7418702f89a60098c0a39d889202984cd05ec17a061823a09d80be2c680fa3098c0a01c8bca18b8d1a09099da0b3e756788427708e80be447817a09d800e0d1881613e42773098c0a02f8d0e26988124338346063824733da02d08ec18605e8b1a03e8c2630290c6444a31e01c8bca4838d0a9f3418708e8185090cc2601085a218d418703e886a30988660108c1a00d82122749e5a34e417b2c680fa009804207081c602f818605e823b30b842a8a5418700980422c681c603e8bca8c7417ba2d845505dc97a91741732ba83360b9a701054c8160d1414f2e69195052cd6635ea3cd04dc48a82841237f49c3a88e40d37f4a52288e40cf96a8d6d017c05e4cc40bf04880d2029807269b80d201c812205280be56882e22e4813603340bf04880d201c9bde9a580bd04dc81a02fc0be04d812203487f202980720529bde69b9ad26c8918e1af83be38c83b60e28fa662a8f823e382fe56887920b897f29628dea053414b048840e034413703487f22118123207814a03480a61fc80720548df2208813637c812245b8259053cdaa36c814d054c14a20880d21fc80a601c82425b7414b79680d21fc80a601c881e05d40d302f80d2111800d048d64e5a0943a3e19665034dda202f40cf568908e5f640c73058df64aa40bf031869605280ce02fa63e12784b6054a4069ce40bf05280be0338af698d814a033a63e031869602f880e207881a2bd8b9699c8a3e01c8baa03484a204884baaa4823a2eaa406a2d8185048c4a299c8af628f817293b8c223808d9e51983562fe817a2eaa406a2d8121034c07205480d21549ca908ee3de4c5863225f85a9061dd5e048417b05e8a0ea7341231e08579034c1520489d5e15f40cf02f814a01c80c61a5881e206885a11084e20dc40bf05280c602f80ce127823a034a67206183120318696127815290191f5061cb962bd849e01c869672a8186154836675440d32bd807211080d108ec0c6033849e02f814a1a59eb6110843608e824658188461a58df215f9d429b842471a59eb610d844212783aa211801e00b869637c853615f423b03380be031849e1018696ac940cf05280c61a58072216843602f80ceae48845033c14a031869601c885a10d80be21180be05280c61a5809e0338b9608e83fa05c9caa3998c16308a6722bd8d3ea2d8a0e91a815108ec09e01c80c61a5885a110846299c823a9e9a9b62fea90d08ecb962bd8a3e01c8baa93ba076a2582ce2dd877a258895608e40cf05280c61a580722168442096843609180ce59442470c78dda096856236caa1650f417b2e58af628f80722ea817293b8c22367a98a05e823b4628631054cb962bd8072054801a13f412328f80722eaa53222084baa6d8e4aacf85aa9449d7502fc14a031869602f81221278b0aab5ab25048c12205280be03197a61a5862e10d84422c288162ea84fa08e8a3e2e5a6720d382464118e1a289856a15f8dc223f8c3a128891233ba6b1091c34e1a588162ea88c247fab2635084724c891be23f8c3a2db87e2339423b05280c61a580be5e98b0aac984a607bd156389412305280be03197a61a5807218b84362c288162eaa40675084fa9adab263868dee12984a23788c3a23f8b96165918aa878632350a4ca4c583d6044823a07c937102fc14a09180be031869604881ee) (ReplayFast.packedGroup 6 0xc0804d158c0725a7417b029807205e9a2d00fc03e0b0455731aa519154c33a0b0454b31a83d9151c98e2628c6a243a51900dc5ae00d404316b80410f6c5ae0f641cb16b81c90abc5ae0ab454316ba885034c5ae034402700989a502fc0be269453b16b98c514dc5ae325453316ba8e914bc5ae17b452316b9835146c5ae702450f16b9c310f4c5ae0f4450716b895d140c5ae32344ff16ba46513ec5aeaa944f716baad10f3c5ae0f344f316b97f913bc5ae506438f0e389a5004c01226943170c589a5138c5ae4c2438716b8385136c5ae39c41b706d89a5135c5ae43d44d316b8cb5133c5aea1144cb16b8d95131c5ae34944c316b99b112fc5ae8fd437b16b837912ec5ae9cf44b716b9dbd129c5ae96a44a316ba8b1127c5ae62f449b16ba7ed125c5aeabe449316bab21122c5ae338448716ba81111fc5ae945447716ba985113c5ae413444b16b9c5510ec5ae8d9442f16ba241109c5aea2a441716ba825103c5ae8fe440b16ba451101c5ae169440316ba4750ffcd0226943fb18789a50fdc60626943f312889a50fbc5ae13343e317f89a50f5c61626943c318089a50edc596269439f16b84c10e6c5ae131438b16b86a50dcc5ae1aa436716b85990d7c5ae16842fb16b82f90d5e4060d1cbde9e4403708a803626941bb06e89a50cec82e6db40eb7e49f827b880ea7e6433739e88d214785b68388a5a8ba41b3234851e174a11e8e78a5a8ef402700981b10cac0265bf431700991bd095c026095431300993210c3c02626842030098201082c026082416f009816d0bfc0260f542d7009a7d50a1c0263bf427f00988fd06ac02630e404f009804d049cd5a7d740ff11180be03fa86a34540ff111807202f977900ac44618b400310e80021a880be269802a0e4885900ac00204986a215a843a21680a600a400306a80fe09f95fe40690de10ea8a264c80be3458072162abbe0ac82a6000427f06a80fe62a41ab03f843a02f81aa0128d1620888162078a4240690dead3862e0969932aefa84e2d382b220d82a639983a20008d220b695ee57aabd657c41ab205a8a203f8549054c0be0548859045c7ca1f18cb1000c0fe0d780be269822a33d9f6280ba39e06680028ec40ff10e80be141827e0a181162c6a69203fa7560e884f206a83e10abcc0eaa041ab3ec919104ecaae2b283b1045c11602f8d16a2882ad045c2ae045827e04e843a02f89a6aef82a6495411709f850610e80be26981aa0248116a2a84be31441ab02f85060a1827e10e84c631a81aa61482d506ac1aa13442d70b582fe8e08d6a14b9f510bfe29a35aa29d0b5c2d615585268a942d77d7852a7c042af09f800d0a1c13a09f82b2aef800d09fc84a04e427389896d28cc413b10e813a216423302fa82904ec50602f823201c89a602a834620388161f2813a0e6878e6b4412302f812226942433c4878e1e6950d070c1c20908afe009827231881c2029802236e827e33097ea30e427f02a80726db80aaab782c109cc27202a82fa18687020b0413704d827e1c28e6909fe1be1c5a13d09dc2762a484d909de09e82886f2824413704da0b1070c1c209c80aa0be861a18382c2029807220a870296c8dda305ab2613d827e61e427302a80a601c82720c78ace02a807209d9b6e02a807237c9b6909dc0aa01c8e266da40b702d916d09cc2422bf80aa09bc07202d8e25090c0aa03041c301c80aa6db40cf787a66e73240ab212824200f80aa02fa46602981c296c8afe0128b9e03382ba1b48d0e3338cc633081ca01c87ce1f499e62eb876e2d685f615f98a9090c1c202fa466029a5b202a86d23438cce212884e2bf80a602f804a2e780ce322423b94ea6120c740ab01c80a9084c60291441ff180855a70c41cf1f182d5072c0266318d0e30a8cc2401404b01280be1eb41c707181ca1bd81fe83741cb36d9fe9071cda616e85c61bd9ffd012c026213804a00c80a6008807202f81c2880a8268fd801a007808626881ca20581c5072c04a02f81c2a0980a632d817a00c905a21280be2698d9606541c7a6895a1070c07238680ab02a803d065cd9207086f606541c38c5a01616da2dd065cda6839404b012817b02f89a60e4881604ec0a601c9a6d012c03e20580be269804a121884a00c80726798672323a231012c03e1f2807200f804662a884a00c80a600880be2698892073804a00ac80e00a404b212803202f89a622480725b880a68fe85b20b895a1011c81600fc0be0d1403302f8d15008c04a11c847e48791aa01c817a008813a4ff804a44391360ee90c246a8c3211c803e303847e00c8dd62e491ca8fa8ef23b683ee46182120b681de5d84023012807246a8472011802211f8316a22813a112417b012921e070804a48791aa065843e05e41c344d813b01291aa011802205e842a0c5910e01c8472008847e00c843210a90c243982e2070a406480813a03782ad070c02200f920a07181927e34197012910e46a8f8a439417b911807211c8046008847e))) (q (q (ReplayFast.packedGroup 6 0x1ca80ce12b812e157859201d828202b40770bc9e15019c0ce2b08aae23d88ea0a6a425002cac22ab88f6002806631c8062029807612d9e1501dc00a01880a61ad80be7859d1e0aa86b1002c062019872e02984de002800605f88ce11c9fa611a891e1579cd679d9e7e78e9c9a76d807621782c60568362022417f018866e055400b1378062002806631c80ce2b08ac606d817e71680ae040851a157828312e8ca505fcd72714406705f80660338ac22ab83c223d8296909417f018817e0299e1505fc06601880a6194817e12c82a2747417f28f8e0606d806202980ce05f850219d8032668417f0188a3e02f86b605f41b7033a8f105fc68e61d40672b08aae23d8062019967e055c0a61e8413728f81361948f75019c06203380a628f80663dd9e8a04ddc4a24f9e75019c0620298651018ca3e2b18aae04d81b601884de0218066121847615a815605e85b5055c59613483d67098712719406711c813613780862b08aae23a85d205581061b9807202f80622d98b5e29285e6043804e05f806601c8465041cb662d78a4a041828205f804d179c0be1178465174ca4628f8ac62ab87320188a3e2b18aae38886520f245bb35c9d3916dc1b20f244df2ab8ac223d44d31659ce61c49ed90f5ccea1748596732871278b43237099c661c19c4106dcac22ab88f62b08aae10b856623a80be0ac86b104dcac22ab81360f0842e23d41370338ac22ab813602f854223d812e90941372b08aae23da7ba0338ac22ab88ea0a6a4260f581b6542a7aa28f8ac62ab9e7e7858e2262c813506dcac22ab88ea0a680ce90983d6785a7ba0f5aa0279f813628f8ac62ab8e2662c413735c9ed9033c47228f8a4a2b08aae12c8a1a28581b613785b6024a7ba134854223d88ae10b813201383220598006033825a1178135033c19e16e80cd16dc4de06d8b5e2b08b462ab899611d808623d44df12c8a1613745932b18aca1e29c4670f9c4270b875e1a29395162dc4a16d9e1515fce226da41b706d80622d78b46164899628f8a4606da5b216284b2285846728f9d26751857e72e41b71628b5e2d1859226583f604080be12c8a1628688be2b08aca2ab81b61799b6a95a846623d45e728f8a4a2b1831a16bc7429849b69162c0be12c8a162868ac22ab85ae16288f516bc4b228680be2858b5e2d1859226583f629181020708a3e16ba5b2785962e68ba7b26d745af02f845611784722d98b5e29281b62f9804e106817d164c4b22858a1a11c8a4a2b28026164810e90a83d60f08a3e292a76e1ad80be5919e15164c3d602f84b22858a1a1179d1d119c45e749892211c8a3e29280860c69d3272e8c4a01d88763ef8f3604d85920fe84660f09fa674e800674190fe71b45932d78b4626581c274744b32b08aae23a413b28f84b2028809a12a813a096a7aa16b413b026813a28f9cba747859205e41370be9d1d014caae2d180522f1800e05e82ba0a782fa2158135142c21e09f8509177c48202f8a8a028809a0cd825901bc06e1d39fbd176cf02360a8e5172ce62ab244eb172aa9699f834a23c84e9172c6ee4ffa4d62a945c319680bd16fccf6a6845b331480bd16bdd2672e8a5a75145ab30f80bd0ddc376a5c808618d450b1429f7513ecc6a02683990e4c39202f44a32ea8a3e2e58495122c48a1f98495091e82e90992a20914497122849694383650e2d9d280b41c705e85aa0e281c605e84ee49b84a612884fa06c825a68a438b0e2817a2ef438b0e2817a51f95de911983a0c795b90e2c38a000837116ac17a16a842631445ab05e8659169cb166428ddd168c6ee1c9445b2798459167c9e637943cf0f380bd0dfc37e00845770d780bd095cad2095427f4fe93ee4bf81ea4db41ab09f891a06a45030019e1616e9e8913fce761338eb911fc16a133439301c8c3d0bddd727a285ce78541c786585ca7ec419710580a607182f665aaada30884d205e847e16781950bdc2f602984a610585750dede461bd9ce50bdc1c613f80a613484be1059466376a9b60be8392140837a4d0881620382f5140c01a05e835e06542f705e80720bd41c71678c7233a84fe105817a02984d207184a601c9466aba9152140457745485750bdc2f656844ff02984d213f8d92167c7ca0e445977118cbe79a44ff10580a612980a6165a82e13f915296c4597029a9b611f457701282f90bdc7926b342c321282f909bc0be09b82c10a4c2aa0a482f509bc82a15d40b7029859609b80b69a5859b8438da2ac5426f05e807202f826e5e683f33e2955909bc07202f969d080dcf274586f274340b716581c202f826e0f88c720fc80b62c6824e9738b2202f82c22c680a600882fe78881ee29c820102dc0b602e8df245b817a164a0aa82b8d7282640b7029807202d831d09bc59602f858e1668afe09b459b05e80a60c78275165c0be01c8452163cb1a9998575162c396117458709d817915fc0be2969b5d15dc07215cc0be6db41c3070817915bccf652a456b0218fb20fb4303) (ReplayFast.packedGroup 6 0x18b9a02480a201c8bb2214a86a02f847e16c40af9018e662148afa9118ec1022c09202f80a201c808a18d40a394683da38e8e65022c0422e6882202fab9201c8852a1a8bd2281897a087827e0614043010803201c809261580bd010c08a010409320580be10e8521022c0be14386a290940430248af620580beae4808a399881e38d8dd202780421568329022c8162148089024c85220580be2f38bd62d38e66019808b01c80be10e803231440770e885be09140670a9a425018ccf2763405b2a78d86052404f4ad804e2089299013c04e4a0929a205928e4a580f63eba54a207927e8fc9291013c0be4a6400b2e28421001c00628f8ac62ab8e260f24007002800659f80a60168c6a0fd83ee04e88562b18aae0ae8e22030400b0028b462ab8bc6003400b013800a00183f60ad87a5013c852002cb462ab8bce003400728f8a4a001804e28f800a3b08062194996a001406300180a61b8404f026872a0c940070019e6a791804e05e83e20de86fa1059ed9013de8a001c062013855a91680060228066156a81e01d40679168006156808a0198b5e2d18a3e0028ec226580a20249c49028e45a156800a0dd92420aaa931024c0be28f800a3b09c7e79d99425cb408b05e83e21309fee1718321013ca3e292804e026808a0298325022c08a2b18aca1e28b5e2d18a3e0028ec2018899676d9e3a795875e7129e76701893e6a888ca79f408b0138b5e2d18a3e0028ec201889960a38566a078089013cb5e2d18a3e0028ec20188996024828e159804e31c851a04b40932d78b4628f800a3b0806226580920f89c4a0188b5e2d18a3e0028ec226580920f8804e36a8ac62b2878a02880ae7369c0e0da9e5d02bc3e202f893e02b86b60759e5502bca3e5a494de0b99a8a965986d028cb4602f9c7e2d78a3e0028ec2265972e79d409371f8ac62b2878a28f800a3b0809205e80a27979c467009cd2798893e23282ea55940a3028879202c80ae71040b31bd875e73040af28f800a3b09e3e6ff9e4224f88ca55940a328f800a3b080a202b82ea1bd94e278f40af28f800a3b09cda7389bf224f88ca6a840a328f800a3b09c4e70982ea538409371f8ac62b2878a76d9e3a795875e6508a3e0028ec25079516538819a71340630f080620a784167a280773949e9d018c3c20248a3e0028ec201d819e12f806101dc56e018ca3e0028ec22b18aca795865279d9e3a79f8c72a6981fe71f9c06650878a76d88ca1d79511016c4260fd404f2d18a3e0028ec22d7899604d9e89002c00a0288a3e9d78ac62ab804e10280be018896a01d805aa078e2228f8a4a0c68b460e580ad016c00a0138f260168a3e018889e0554077002806228fa75e25a8ac22ab88f9018c00a013840a0188a3e9d78472292802606e896e01680be069810e01da40611740772d98b622d78b4674b9d0635f9d39018c00a013840a02f8a3e9d78b5e2b18b462aba4da26488e22858062a07857d018c04e016800a10280be2b2a42a02c405b002840a02f8a3e9d78b5e2b08b462ab81a2084a4da1ac404f0028a3e9d78c762918ac22b18aae033804e159806223e8a161e986b601640677a285c6712404f01d8a3e002a75e11c804e02984a60708101013c07600280a228fa75e11c8b5e2928b460318106019857a23881122648166013410703180760028a3e9d78472040c57a2d78a4a2d188e2044802626440c7033800a28fa75e31d84722918aae25a81021ad831637880c662c9e2e7b38d8a7ae4103002926e01940cf00280be12980a628fa75e901800d01dca3e002a75e2b08aae156855e06988fa25a80ce02f84a60298075033ca3e002a75e2b08aae15788fa28580a22b180ce71f85aeac740cf28f800a9d78ac22ab855e23e8a16018855a02cc45e02c405b378805902cca3e002a75e2b08aae23e896a74185ba74c40af4a99b69019ca3e00185022278589018cac22ab8a1aa81405b93a9b69002c06202980ae78580620299e56002854e79f400b002806201986b602f80ce33c986d002c0ae019805a0018102789806279a86b602f800a61f854e7af400b018800a2b187422ab8e21016c062002872a02985822b18aca02c878a019809a11c8ac22ab9e8a0fe88f623a8106016835902cc06201980a6056800602c83fa7a2415b02b806201986b602f800a1ca81027899e6a791815a1399dc9056cac22ab8d4a23d40b30338062002874201986b602b80b216090762b08aae23da9ba62640b302980be2b18aae3889e5678580b261f412f02f8ac62b2878a79d9e5678e9c4a76d893e1d79a8902bcac22ab88ea23d82b201880661ad80be1ac408b2b18aae3889e767959e7e7129db624f852a62440672b08aae02288f659f808a2ab8ac2018800a1d088f61598ac638880a6033806602b85c679d9e5679f800624fa45a624852a76d40af01880a67a240670198cf6716408b019800a01880a602284fa01dc076712408b2b18aae018800a1d08e222b088f602980661628006)) (q (ReplayFast.packedGroup 6 0x6db80ae00493d26dc8b0a1f680260d18412558ab6a5e883326d982e69a78b462889b4e2ea8d42807803609980d6022818206682be4f1803a21ba75e298915a40482229b08e1a335987214fa0d100ec48e00e8061022c3ba2bb82e60fa90723b7886e95b848e4998ad699440630cc806261c80c6022915a8ad85267db40c73a09fe21499ee9022c93e24da3ca8af9f720fd851289c4063823a08a24d9f7900dc2e62e181da04640276dc8b0a00493d21f69b4e02b9b666ce8872009a84e28482065588bc65e88a622d29012088a6c20768225009c0ae6d99b722c280124f487da6d3887227c8aea2e19b5a33c97e624188a2ad4401300495626dc8b0a0099b4e901a8b66ce80c66d6402702b9b6600495620b98b8627e819233c80e66ce83560f980ca6d6401302b9b666dc8b0a036922e022801210aa5c64df8b9a08240136dc8b0a02b9b66036aad65f3922e2e197a20ee80ce6ce89fe2ba80120b683061d4889a6d38b9aa2d9b5a078822e00994be9849a9e37a9125009c1e236a8286299890e0ff901240789964e38eb20608d66097401302b9b665e880ce6ce8aea02280da6dc8b0a01c801203580266d6a8b66d380360188daa0e3402727f81e22368d663568eae08d40136dc808a9e297a20339b3a27f8b0a02b9b66036aad648ba656940832e0cfa5f636a828636f80626d3a8b62439b5a06f86b60c5802600483b60ea40630648061033c08a6dc80fa04c815d022c22a6dc8b0a620808a03d879e5e880e26cea4060339b4e2d293366d6a40a28388a6adb86b280240e308a808a02b9b666dc8b0a2ba80e208f810103dc22a620808a48b80ae6d980da6dc8b0a0b6830603d97a203e9b3a2ba80e21d481036d3a8b66d6845a987823503ec2da6dc8b0a9019b4e2789b5a4198a0e229839623e40f72c2842a97183424df8f529d4816e2d396762c2807210a879e3d4a752a17a69692f808203e8e1a1fa8839036da3603d9b3a9019b4e27e82ee36c8cf204097a20ee80d9040e4066d3819227e8b8602b8f520d581da6d689069f7894a2a389aa3f940f70bb8aea1d49b4e2e6a5c686397a1039c1923838d7a16940af6dc8e1a2e580aead993d29719b7236aa6722758b0a01c97a20ee80da6d3a8b66d681e2350821e807a085036cb9206481ad033ea1e9019b5a4cd9b4d02bdb723729a3699c89d62e595620b88b9202b9b5a033a4069a79b4e4f481922418cf29c440cf6dc8dca68d8b92558a446033843297f97a1033db3a02b9b5a55893d2031c20e66b40af6dc8dca558a6722e58b0a01caa1e284a8b66ce93d247190460379ee60649b4d028e4d23ca4093901a642281a6729de408b1a393d101dd3ca09a93d1017c05e01d93de036957501dc05e4d280e6013406762da3b9014ccf6074404390980bd00ac82202fab9201c80422ae8dfe382802a014803205da45ea2d896a205844e019850a3188b9a100841613581faac1406701480be0108aba00ca8b6205844e2e68bce917896aae4a9e605d802a2b1882201c8bb281d825a0198c6a13888520cd98f2acf406714280bd014c816014802a0108ad62ae882202fab9201c81220198406124905210e89d209f85d5019c0be01c8636909885279940530108aba0148b9a2f3802a2b180be01c8bb220584962148e5a39d816a13f4053205804202f802a9098dfeae4807201484420198e7612484060d984ca128877e022406721480530108aba00a8e0a37f8ad6208ab9201ca4462168bce2f5a75e1728b4a014856623da75628989d2a579db20c68075014c0be9098072028402b0108aba3828dfe02fab9201c802a11190de1a887da2058bd600c80660ac805202480a31128c51024c0720f185a20714053a6a8dd25ef8c7218d40430108052111a86a00c8072300809202f80a231c8c3d028c052111a86a00c802a406ab921a8881e43780020108c0620580be028a78231e84da13c841e15040a301080521118072a1a8032300809216c40530288042300809201488520e480a2214805201c8042300809202f80ae314407702f807201d40af02f80ae02ce9e690940af01080a2214a4462078c0620580be001ab922eca4260b784c62e686ea05a808a02740a301480720108c020248c0620580beae48bb22168eba39d8502207844231c84ce31d84c61baa42681d808a2e6809e05a409320597be02f405320580be11380423188032221a406a798c6a31980beae480720148482a39852e131897a57184e9014c04231a8c6200c88862e6a9e62058822ae4809200c80be2ec84c625980520f4aa962dd81f602740930108c6a2148072170404302f804202482ae01c847211e80be14c8635024c002437837d010c81602f80722ec80a2010802a216881e1108122024843a3978e7614084fe9098b9a05a4093ae4807239985222d38e360278e7613fa42613186ea02c808b63c81f9010c0be02880422e6808a02480ae21481fe0ca8bcd024ce5e02440b32bda67225b8351024c04202280be) (ReplayFast.packedGroup 6 0xa79a4069cd80b635095a65029b9a037808e017403b00c803a00c80c202f805214d8079014c03603088521598006ab980ae014a52a5fa807e502405300d885200c805202f40af00c8baa02f8bba122805100dc0c202f80ba008801e00da40612a804602d84369328d42022d26e02b808a4dc40af031868a02b81dea5440c74c097c61a280ae079a951030c02a00840bb00c803502acaae138409f24b84d500ec03a02a407b01e8d76360809d02dcb9aa2d8a062428af69dc40b30088b9a2ea80be1388035000c00214540af000a06902ac00264f40a700082f501ec00201e40a3000871d027c0028ec40970008335024c00206c408f0008125022c00207c407f000824901cc00239d406f0009131019c0028e64063000a3a1017c0027d940570008eb9011c002216403f00085a900dc0be33d803500ec002644400f0008bd6003403700080be003802a03f80364b9803a909838900ec002003802a000800e8ec80026448d823508a068ea403700080be1a28f968cd402f02fa42600b802a901805d00bc0b202f40270009255008c00e000c0720009b6e00080726f780be00980220658e19000c04600b80c2000807215880625e6402f20b803d009c84a00882fa0f84023008802600e80be029817a02e8df208e870200f402300980be01c9b6a000802602f80a6008817a01c80ba2ec809e37ca76600f87c61f3882a20b845202d827600b831e118a8527448a6e0d38dc229c82d6530402700f82fa00980020b08035009c2c202980260be8056023a4d60c7840eaa4806600dc07200d81526f7406705e80662138201019c34e2bf80a6008aad60c440570be82c2031402701582c2009906d00bc17a00b8241018c17a01c83f1015c7ca00f404f00496a5012cc62020401f012801e2c2a44601881ed007c066012a446018802a03f80be0088072015808a02484f60fb839e12d8016006801e096807e0c3927a01398d6092aae608691ee01b4093012a4463768072012809200c8b9a2f4896aa79a446191409301c804a02f9256022c08a02f8062126804a01c93fe2a9808e0b4408b012a44637640872e68bd1015c62e012c0be01284ee01880720218056020885212040570128b9602f84ee2bd80fe01c88520154087012844203f80be13180a29094057034a88e44c404b110831e015804a01fc07e01880be0fb801a3fa857501fc06202f83ee00684a603f80720e1835e01f8e1a033407f2e680c9012c06202f80560fb849a12984420c7825a10d802a03f807201f804a2e685462f080861778e763fa8555021c49a129854627589220fb80860e7831e15681ee569940a5b997de0b9818e2a880e9012c0be00c804a644a3b101fc02a01880be12684a609680fe01c83da3178d4237891a63868089015c85201880be01c805602a805600c80be01c897a63985d9015c05603f80be01c80d23ae801a3fa835d015c43603f80be01c8092034913202b801601f80969098b9a990a94a035a6c6015a3d9035c0be03f807244ca4262e680d2007801a3ae82f610d8baa14180d63378b761f883dd035c07244c82323ae409301880be01c8032024897a02ac082120409302f807217680be020ccce946406302f806213b808202484420c7409302f806213b808202680722fb885a0b2842e0c78b0e0ec408302080720188c7202f84a613b80fe02480a9033c0be02ae4260228259024c02a020806231c8c6a02f84a613b8c022ffa64234da3d20988259022dfaa1474083675806301886d20188c6200c8886a79831e01c846e019c02a69c4063300802a02f80fe020a4262ff80620248d3601c806662185e209c406702f8d863568a9e1788065020cbfe02040632ff80be01c8c7a01880fe02f8072025a4260348e4625b980e3609885020c0be01c80633d7807218d802a94a9911012cd6a3548089000c00200bc03e09b880e0be40033868062029802e843801ea60ab1a1f5804a00082fa070a10e0cf8da22c6859a0a483ad012ce1a029802e843833e36880f238680a600b804a01c8456166404b38680a600b804a8438da2073ab19012c82600f402f796802e00080b900bc02e01280be00d82cd012c02e38680622c6807223ba81e00f80ba20b882a1aca2b211590b661e402f16382fa00f8816018804a02a803600f80a6386871a01c8586033808200ba4be38b8e2a29caac5020c0a6386806200f80821c6813e094880e626803601c8bf262a40cf38680a6008807e131852e0bfa76e3708a720959e21032c90e5c440632c68062033a60a984a77e01c80c9033c07203382fa15480b5033c062033885697340cf02f806206580c702f817a00f81c20454063018884a386803e01c82fa03140637888dee0298dfa2b48ac645c802200f80ce0e5811e04282fe386ab26ab68c7229c81aa01840cf7888df201ca756032c03615c40c70ce80b502be3be89b85ce8cf40630188b02093408b81085c68c040630c2830100ec0be030403721382f9009c0aa0be4013))))) (q (ReplayFast.packedGroup 5 0x1a979d00bc002006801666aab2e5a8402b000801a00599aa03b8005006c00200493ce0038a1200a96a2006979e0eeabbe557802e4d18ef100bc00292196a100ac0026d8800200493ce0038a1299c401b00080124f382066da401300880025a8801200096a266a801a00586ba007802a5e7a406002402b00096a266a801a00586ba0078d2a00a83ba9018006a18814200c401b00099aa5a8802e5e7801a637801d00cdaee20a9a99006c00208a801a630802f00096a2004801a002841a903402b27e89fe00780279018005006c00266a96a2006801605390660079b7200298de5e7401b000822a66a801a0078b9a99aa68a976800634a98da557401b00096a21ae99a9005c0026d5400f0009b69002c002008ab925a88002008ab9200983ca002955e0058b920ef8006003807605c8721003c002006400b0008022ae480260f280162e48e320ef80062c3842a003a5c63d48b9a0e9801e21c800a6d589c20188d5a01940270088b9697180020088026ae4955e0008022ae48af6a2da44610c807600199aa0839b55009c002008a44610c807699c89d600583beae4800655780de007a68a1ef401f0009b49002c9da2418a3a2ba88724b08009006c20644f8c85005c82e0009aeaae49aed001c002008804eae49b35000c02203f8022000800600580562148002001803e005c00600080be005a4260098002005800602fa426214806d005cbaa00080062e680162ea80be214848a2ab8bcd005c0be0298489000c00602f80320058022007a9e60008cce01280820d7834a22198f1000c0be00a80060068cc2000401b14e8d3a00040170088032001897a26080be007a9e69b1a67207d84c6aa5400700d8852005802e001803a49b80be3868c720e6801a0108cda016403b00183ce00b4017008803a00b800602f8c6a072839a0068016152803200d843647b8216214808900ec02e00183ce00d885201c402f00d80be001818a110802e06280be001840a135825a00e8046102807213e849e025403b00180be102818a1358036110926e214825a02f840a00e80be31ca9aa0e6801a01040472148035010c57601c403b024807202698f20e68c0215d403702f80060dc804500bc50e31c891e00b804290181460284007008803602f8baa00784ae133a4260588b9a00180aa05d400703080be00d8006909801e12b809e901836e3508059001c02200784ae00d800602f84ce909816202c403700880362148566030801e12a803a) (ReplayFast.packedGroup 3 0x18022ae48002013400700080124f3801e001979e6da8a220029b71001c002006801666a96a20ee801e00493ce0038a22001828a3ee401f00080124f3801eaef9b69007c002007955e003a6726d89b7200096a220c8279007c00200493ce00b800e009979e10c8d1e6d88086007802a00b800200380124f38026ada979d009c002557801a00599aa5a880260e0801d009c00266a96a2557801a00591223be900a07a800e167802500bc00200493ce00b843e008402f00880026a680124f38d1ea289b62007802a04a802e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30779 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 38 1 (by decide)),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R Z746 u16 16),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (zp true [19,21,59] [] 0 0 (by decide)) u60 60),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z173,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63),(zp false [9,24,39] [] 0 0 (by decide)),Z173⟩,⟨(R Z988 u87 87),(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1890,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1890,Z1890⟩,⟨Z2770,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2770,Z2770⟩⟩,⟨⟨Z333,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),(zp false [17,18,39] [] 0 0 (by decide)),Z333⟩,⟨Z1133,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1133,Z1133⟩,⟨Z2076,(zp true [25,28,35] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z489,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),(R (zp false [20,51,54] [] 0 0 (by decide)) u116 116),Z489⟩,⟨Z1316,(zp true [14,19,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.2.1.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u60 60),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3467,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 2 (by decide)),(R (zp false [5,51,54] [] 0 0 (by decide)) u116 116),bk65.1.1.2.2.1.2⟩,⟨Z822,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z822,Z822⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (zp true [19,25,59] [] 0 0 (by decide)) u60 60),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,24] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z191,(zp true [14,37] [32] 0 1 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),Z191⟩,⟨Z1004,(R (zp true [11,28,59] [] 0 0 (by decide)) u60 60),Z1004,Z1004⟩,⟨Z1964,(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),Z1964,Z1964⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z363,(zp true [37,41] [32] 0 1 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),Z363⟩,⟨Z1151,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [25,35,62] [] 0 0 (by decide)) u63 63),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [24,51] [40] 1 0 (by decide)) u116 116),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,41] [] 0 0 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1353,(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3522,(R (zp false [3,23,51] [] 0 0 (by decide)) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),bk65.1.2.1.2.2.1⟩,⟨Z883,(zp true [11,19,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1768,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1768,Z1768⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z247,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),Z247⟩,⟨Z1042,(R (zp true [11,37,62] [] 0 0 (by decide)) u63 63),Z1042,Z1042⟩,⟨Z1989,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87),Z1989,Z1989⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [17,51] [40] 1 0 (by decide)) u116 116),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z386,(zp true [7,11,14] [] 0 0 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z386⟩,⟨(R u56 Z1208 56),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2204,(R (zp true [26,28,62] [] 0 0 (by decide)) u63 63),Z2204,Z2204⟩,⟨Z3325,(R (R (zp false [29,51] [46] 0 1 (by decide)) u30 30) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,25,47] [] 0 0 (by decide)) u48 48),(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92) u116 116),(R Z590 u16 16)⟩,⟨(R u95 Z1403 95),(R (zp true [14,28,59] [] 0 0 (by decide)) u60 60),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp true [35,37,62] [] 0 0 (by decide)) u63 63),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3566,(zp false [5,9,18] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z931,(zp true [11,21,41] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1841,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1841,Z1841⟩,⟨bk113.2.2.1.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [25,59] [16] 1 0 (by decide)) u60 60),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),(R Z294 u78 78)⟩,⟨Z1102,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z2032,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z2032,Z2032⟩,⟨Z2986,(R (zp false [18,51] [40] 1 0 (by decide)) u116 116),Z2986,Z2986⟩⟩,⟨⟨Z405,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(zp false [20,23,24] [] 0 0 (by decide)),Z405⟩,⟨Z1267,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),Z1267,Z1267⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3418,(R (zp false [51,53] [46] 0 1 (by decide)) u116 116),Z3418,Z3418⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),(zp false [33,39,53] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R (R Z1490 u30 30) u31 31),(R (zp true [14,38,59] [] 0 0 (by decide)) u60 60),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨Z2479,(R (zp true [38,41,59] [] 0 0 (by decide)) u60 60),Z2479,Z2479⟩,⟨Z3633,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 0 (by decide)),(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),(R u1 Z18 1)⟩,⟨(R u95 Z753 95),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1601 95),(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z177,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z177⟩,⟨Z992,(zp true [11,26,35] [] 0 0 (by decide)),Z992,Z992⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2783 u120 120),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z347 u87 87)⟩,⟨Z1137,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78),Z1137,Z1137⟩,⟨Z2084,(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),Z2084,Z2084⟩,⟨Z3047,(R (zp false [23,29] [40] 0 0 (by decide)) u30 30),Z3047,Z3047⟩⟩,⟨⟨Z505,(zp true [7,19,26] [] 0 0 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u116 116),Z505⟩,⟨Z1323,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1323,Z1323⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3493,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,(m.conC 4 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z35⟩,⟨(R Z826 u78 78),(zp true [11,14,26] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1659 95),(zp true [19,26,37] [] 0 0 (by decide)),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,51] [40] 1 0 (by decide)) u116 116),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [14,59] [32] 0 1 (by decide)) u60 60),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.2⟩,⟨Z1008,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z1008,Z1008⟩,⟨Z1969,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [17,18] [46] 0 1 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z372,(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),(R (R (zp false [17,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z372⟩,⟨Z1158,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z1158,Z1158⟩,⟨Z2173,(R (zp true [25,37,62] [] 0 0 (by decide)) u63 63),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (zp false [27,29] [40] 0 0 (by decide)) u30 30) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),(zp false [23,53,54] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R Z1357 u92 92),(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk109.1.2.2.1.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3533,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 61 0 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨Z906,(zp true [11,19,37] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1779,(R (zp true [19,37,59] [] 0 0 (by decide)) u60 60),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z262,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z262⟩,⟨Z1067,(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),Z1067,Z1067⟩,⟨Z1993,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u87 87),Z1993,Z1993⟩,⟨bk49.2.2.2.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z390,(zp true [7,11,26] [] 0 0 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z390⟩,⟨(R Z1222 u32 32),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk43.2.1.1.1.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3359,(R (zp false [29,54] [40] 0 0 (by decide)) u30 30),Z3359,Z3359⟩⟩,⟨⟨Z596,(R (zp true [7,26,47] [] 0 0 (by decide)) u48 48),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u92 92) u116 116),Z596⟩,⟨Z1416,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1416,Z1416⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp true [35,41,59] [] 0 0 (by decide)) u60 60),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3582,(zp false [5,9,33] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,59] [32] 0 1 (by decide)) u60 60),(zp false [9,17,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z936,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z936,Z936⟩,⟨Z1858,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u87 87),Z1858,Z1858⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z298 u78 78),(zp true [26,37] [32] 0 1 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),(R Z298 u78 78)⟩,⟨Z1111,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z1111,Z1111⟩,⟨Z2048,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u87 87),Z2048,Z2048⟩,⟨(R Z2993 u126 126),(zp false [18,57] [40] 1 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1279,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78),Z1279,Z1279⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3436,(zp false [53,54] [40] 1 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R (zp false [51,53,57] [] 0 0 (by decide)) u116 116),bk109.1.1.1.1.1⟩,⟨(R u95 Z1496 95),(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R Z2485 u128 128),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3652,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 4 (by decide)),(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk65.1.1.1.1.1⟩,⟨Z808,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨(R u95 Z1608 95),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk113.1.2.1.1.1,(zp false [5,6] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z183,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),Z183⟩,⟨Z996,(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),Z996,Z996⟩,⟨Z1943,(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),Z1943,Z1943⟩,⟨Z2787,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R Z351 u87 87)⟩,⟨Z1141,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1141,Z1141⟩,⟨Z2093,(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),Z2093,Z2093⟩,⟨(R (R Z3102 u92 92) u116 116),(R (zp false [23,51] [46] 0 1 (by decide)) u116 116),(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨Z509,(zp true [7,19,38] [] 0 0 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z509⟩,⟨Z1339,(R (zp true [14,21,47] [] 0 0 (by decide)) u48 48),Z1339,Z1339⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3500,(zp false [3,18,23] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 51 1 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,28,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [19,62] [16] 1 0 (by decide)) u63 63),(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u116 116),bk65.2.2.1.1.2.1⟩,⟨Z1021,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1021,Z1021⟩,⟨Z1975,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u87 87),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [17,24] [40] 1 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u116 116),(R Z378 u16 16)⟩,⟨Z1167,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2177,(R (zp true [25,41,59] [] 0 0 (by decide)) u60 60),Z2177,Z2177⟩,⟨(R u95 Z3255 95),(R (R (zp false [27,51] [40] 1 0 (by decide)) u92 92) u116 116),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z568,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z568⟩,⟨Z1374,(zp true [14,26,41] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨bk109.1.2.2.1.1,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3546,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 3 (by decide)),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z921,(R (zp true [11,19,59] [] 0 0 (by decide)) u60 60),Z921,Z921⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,41,59] [] 0 0 (by decide)) u60 60),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,51] [46] 0 1 (by decide)) u116 116),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z270,(zp true [25,28] [16] 1 0 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z270⟩,⟨(R Z1091 u87 87),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2008,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87),Z2008,Z2008⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z394,(zp true [7,11,37] [] 0 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),Z394⟩,⟨Z1244,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78),Z1244,Z1244⟩,⟨bk43.1.2.1.2.2.1,(zp true [26,35,37] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3388,(zp false [33,39] [40] 1 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,28,35] [] 0 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),(R Z612 u92 92)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [37,38,59] [] 0 0 (by decide)) u60 60),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3591,(zp false [5,9,54] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,(zp true [11,19] [32] 0 0 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),Z160⟩,⟨Z959,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨Z1876,(zp true [21,26,28] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,51] [40] 1 0 (by decide)) u116 116),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z309,(R (zp true [26,59] [32] 0 1 (by decide)) u60 60),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z309⟩,⟨Z1124,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨Z2053,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u60 60) u87 87),Z2053,Z2053⟩,⟨(R Z2997 u126 126),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z471,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z471⟩,⟨Z1304,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u63 63) u78 78),Z1304,Z1304⟩,⟨(R u107 Z2241 107),(R (zp true [28,31,38] [] 0 0 (by decide)) u32 32),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3455,(zp false [3,5,9] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨Z676,(zp true [7,37,41] [] 0 0 (by decide)),Z676,Z676⟩,⟨(R u95 Z1506 95),(zp true [19,21,25] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk49.1.1.1.2.2.1,(zp false [20] [40,46] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3658,(zp false [5,18,54] [] 0 0 (by decide)),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 3 (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),bk65.1.1.1.2.2.2⟩,⟨Z812,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R u95 Z1617 95),(zp true [19,25,35] [] 0 0 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,18] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z187,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z187⟩,⟨Z1000,(zp true [11,28,37] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1955,(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),Z1955,Z1955⟩,⟨Z2830,(R (R (zp false [15,51] [40] 1 0 (by decide)) u16 16) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z356,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u63 63),(zp false [17,23,53] [] 0 0 (by decide)),Z356⟩,⟨Z1145,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1145,Z1145⟩,⟨(R Z2101 u120 120),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u116 116),bk43.1.1.1.1.1⟩,⟨Z1343,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1343,Z1343⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3506,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 9 (by decide)),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk1.1.2.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1742,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,17] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [21,62] [32] 0 1 (by decide)) u63 63),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨(R Z1038 u116 116),(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1983,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1983,Z1983⟩,⟨(R u56 Z2853 56),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z382,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u63 63),(zp false [17,39,54] [] 0 0 (by decide)),Z382⟩,⟨Z1202,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),Z1202,Z1202⟩,⟨Z2200,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z2200,Z2200⟩,⟨Z3321,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u87 87),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),(R Z586 u16 16)⟩,⟨(R Z1383 u31 31),(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk109.2.1.2.1.1,(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u60 60) u63 63),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3555,(zp false [3,39,54] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.1⟩,⟨Z925,(zp true [11,21,28] [] 0 0 (by decide)),Z925,Z925⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,22,25] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2681,(zp false [6,54] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z283,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),Z283⟩,⟨Z1096,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z2021,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨(R u62 Z2965 62),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z398,(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),Z398⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3395,(R (zp false [39,51] [40] 1 0 (by decide)) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,28,59] [] 0 0 (by decide)) u60 60),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u116 116),(R Z616 u92 92)⟩,⟨Z1466,(zp true [14,37,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3596,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z165,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),Z165⟩,⟨(R Z983 u87 87),(zp true [11,25,28] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1886 u116 116),(zp true [21,28,37] [] 0 0 (by decide)),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z322,(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z322⟩,⟨Z1128,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨(R u56 Z2061 56),(R (zp true [25,26,47] [] 0 0 (by decide)) u48 48),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z483,(zp true [7,14,26] [] 0 0 (by decide)),(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u116 116),Z483⟩,⟨Z1309,(zp true [14,19,25] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3462,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z3462,Z3462⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [7,38,62] [] 0 0 (by decide)) u63 63),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1547,(zp true [19,21,35] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3675,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 2 (by decide)),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),bk1.1.1.2.1.2.1⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z174,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [9,24,57] [] 0 0 (by decide)),Z174⟩,⟨Z989,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),Z989,Z989⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2779,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z2779,Z2779⟩⟩,⟨⟨Z335,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),Z335⟩,⟨Z1134,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨Z2077,(zp true [25,28,37] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z499,(zp true [7,19,21] [] 0 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z499⟩,⟨Z1317,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z1317,Z1317⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [28,37,62] [] 0 0 (by decide)) u63 63),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3488,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 3 (by decide)),(zp false [5,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z823,(zp true [11,14,19] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z192,(zp true [14,38] [32] 0 1 (by decide)),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),Z192⟩,⟨Z1005,(R (zp true [11,28,62] [] 0 0 (by decide)) u63 63),Z1005,Z1005⟩,⟨Z1966,(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),Z1966,Z1966⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z365,(R (zp true [37,59] [32] 0 1 (by decide)) u60 60),(zp false [17,24,57] [] 0 0 (by decide)),Z365⟩,⟨Z1152,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1152,Z1152⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [25,37,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),(R (zp false [23,39,51] [] 0 0 (by decide)) u116 116),bk107.1.1.1.1.2.1⟩,⟨(R Z1354 u92 92),(zp true [14,25,37] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u48 48),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3524,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 8 (by decide)),(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),bk65.1.2.1.1.2.2⟩,⟨Z894,(zp true [11,19,28] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1774,(R (zp true [19,35,59] [] 0 0 (by decide)) u60 60),Z1774,Z1774⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z249,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z249⟩,⟨Z1044,(zp true [11,38,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1990,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1990,Z1990⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z387,(zp true [7,11,19] [] 0 0 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u116 116),Z387⟩,⟨(R u56 Z1211 56),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2205,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z2205,Z2205⟩,⟨Z3326,(R (zp false [29,53] [40] 0 0 (by decide)) u30 30),Z3326,Z3326⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),(R Z591 u16 16)⟩,⟨(R u95 Z1404 95),(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk45.2.1.2.1.2.2,(R (zp true [35,38,59] [] 0 0 (by decide)) u60 60),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3569,(zp false [5,9,20] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),bk65.2.1.2.1.2.1⟩,⟨Z932,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z932,Z932⟩,⟨Z1849,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1849,Z1849⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [25,62] [32] 0 1 (by decide)) u63 63),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),(R Z295 u78 78)⟩,⟨Z1105,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z2043,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u60 60) u87 87),Z2043,Z2043⟩,⟨Z2987,(R (zp false [18,51] [46] 0 1 (by decide)) u116 116),Z2987,Z2987⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk1.2.2.2.2.1.2⟩,⟨Z1275,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [26,41,59] [] 0 0 (by decide)) u60 60),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3432,(R (zp false [51,54] [40] 1 0 (by decide)) u116 116),Z3432,Z3432⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(zp false [33,53,54] [] 0 0 (by decide)),bk45.1.1.2.1.2.2⟩,⟨(R u95 Z1493 95),(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R Z2482 u128 128),(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3637,(zp false [5,17,20] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 1 (by decide)),(zp false [5,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u95 Z756 95),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u95 Z1602 95),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,51] [40] 1 0 (by decide)) u116 116),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z178,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z178⟩,⟨Z993,(zp true [11,26,37] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z348,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),Z348⟩,⟨Z1138,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z1138,Z1138⟩,⟨Z2086,(R (zp true [25,28,59] [] 0 0 (by decide)) u60 60),Z2086,Z2086⟩,⟨(R (R Z3099 u116 116) u128 128),(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,19,28] [] 0 0 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R Z506 u78 78)⟩,⟨Z1327,(zp true [14,21,28] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u60 60),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3495,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 10 (by decide)),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.1.2.1.2⟩,⟨(R Z827 u78 78),(zp true [11,14,28] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1665,(zp true [19,26,41] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,51] [46] 0 1 (by decide)) u116 116),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [14,62] [32] 0 1 (by decide)) u63 63),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk1.2.2.1.1.2.2⟩,⟨Z1009,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z1009,Z1009⟩,⟨Z1970,(R (zp true [22,25,28] [] 0 0 (by decide)) u87 87),Z1970,Z1970⟩,⟨(R u56 Z2844 56),(zp false [17,20] [40] 1 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [38,59] [32] 0 1 (by decide)) u60 60),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z375 u16 16)⟩,⟨Z1160,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),Z1160,Z1160⟩,⟨Z2174,(R (zp true [25,38,59] [] 0 0 (by decide)) u60 60),Z2174,Z2174⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(zp false [23,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨(R Z1359 u92 92),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3540,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 61 1 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨Z907,(zp true [11,19,38] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1780,(R (zp true [19,37,62] [] 0 0 (by decide)) u63 63),Z1780,Z1780⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z263,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),Z263⟩,⟨Z1077,(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),Z1077,Z1077⟩,⟨Z1994,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87),Z1994,Z1994⟩,⟨bk49.2.2.2.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨Z391,(zp true [7,11,28] [] 0 0 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z391⟩,⟨Z1238,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),Z1238,Z1238⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3375,(R (zp false [29,54] [40] 1 0 (by decide)) u30 30),Z3375,Z3375⟩⟩,⟨⟨Z602,(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Z602⟩,⟨Z1421,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1421,Z1421⟩,⟨bk109.2.2.1.1.1,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3583,(zp false [5,9,39] [] 0 0 (by decide)),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63),(zp false [9,17,57] [] 0 0 (by decide)),Z141⟩,⟨Z941,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z941,Z941⟩,⟨Z1859,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u63 63) u87 87),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zp true [26,38] [32] 0 1 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),(R Z299 u78 78)⟩,⟨Z1114,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z2049,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87),Z2049,Z2049⟩,⟨(R Z2994 u126 126),(zp false [20,23] [40] 1 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z455,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z455⟩,⟨Z1281,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),Z1281,Z1281⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3451,(zp false [53,54] [46] 0 1 (by decide)),Z3451,Z3451⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,35,47] [] 0 0 (by decide)) u48 48),(R (zp false [51,54,57] [] 0 0 (by decide)) u116 116),bk109.1.1.1.2.2.2⟩,⟨Z1497,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1497,Z1497⟩,⟨(R Z2486 u128 128),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3653,(zp false [5,17,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 5 (by decide)),(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),bk65.1.1.1.1.2.2⟩,⟨Z809,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z809,Z809⟩,⟨(R u95 Z1610 95),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u87 87),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,9] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z184,(R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78),(zp false [9,39,53] [] 0 0 (by decide)),Z184⟩,⟨Z997,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),Z997,Z997⟩,⟨Z1944,(R (zp true [21,37,59] [] 0 0 (by decide)) u60 60),Z1944,Z1944⟩,⟨(R u56 Z2793 56),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u60 60),(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),(R Z352 u87 87)⟩,⟨Z1142,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87),Z1142,Z1142⟩,⟨(R Z2098 u120 120),(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),(zp false [23,53] [40] 1 0 (by decide)),(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,19,41] [] 0 0 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R Z510 u78 78)⟩,⟨Z1340,(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),Z1340,Z1340⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3501,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 51 4 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),bk1.1.2.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.1,(zp false [5,57] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [21,37] [32] 0 1 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1027,(zp true [11,35,37] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1979,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u63 63) u87 87),Z1979,Z1979⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [41,59] [32] 0 1 (by decide)) u60 60),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),(R Z379 u16 16)⟩,⟨(R Z1170 u31 31),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2178,(R (zp true [25,41,62] [] 0 0 (by decide)) u63 63),Z2178,Z2178⟩,⟨(R Z3258 u128 128),(R (R (zp false [27,51] [46] 0 1 (by decide)) u92 92) u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z573,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z573⟩,⟨Z1375,(R (zp true [14,26,47] [] 0 0 (by decide)) u48 48),Z1375,Z1375⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3547,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,(zb 61 4 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z88⟩,⟨Z922,(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),Z922,Z922⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2626 u116 116),(zp false [6,53] [40] 1 0 (by decide)),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z272,(R (zp true [25,31] [16] 0 0 (by decide)) u32 32),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z272⟩,⟨Z1093,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1093,Z1093⟩,⟨Z2017,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48) u87 87),Z2017,Z2017⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,23] [46] 0 1 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z395,(zp true [7,11,38] [] 0 0 (by decide)),(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u116 116),Z395⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u63 63) u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [26,35,59] [] 0 0 (by decide)) u60 60),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3392,(R (zp false [33,51] [40] 1 0 (by decide)) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z613,(zp true [7,28,37] [] 0 0 (by decide)),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u116 116),Z613⟩,⟨(R (R Z1436 u32 32) u60 60),(zp true [14,35,41] [] 0 0 (by decide)),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [37,38,62] [] 0 0 (by decide)) u63 63),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3593,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),(zp false [9,20,53] [] 0 0 (by decide)),Z161⟩,⟨Z960,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z960,Z960⟩,⟨Z1881,(zp true [21,26,41] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2731,(zp false [9,53] [40] 1 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z310,(R (zp true [26,62] [32] 0 1 (by decide)) u63 63),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u116 116),Z310⟩,⟨Z1125,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨(R u56 Z2055 56),(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63) u87 87),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2998 u126 126),(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z472,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z472⟩,⟨Z1305,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78),Z1305,Z1305⟩,⟨Z2242,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),Z2242,Z2242⟩,⟨Z3456,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z3456,Z3456⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [7,37,59] [] 0 0 (by decide)) u60 60),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u95 Z1507 95),(zp true [19,21,26] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk49.1.1.2.1.2.1,(zp false [54] [40,46] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3671,(zp false [5,20,23] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 4 (by decide)),(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),bk65.1.1.2.1.1⟩,⟨Z813,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z813,Z813⟩,⟨(R u95 (R Z1619 u87 87) 95),(zp true [19,25,37] [] 0 0 (by decide)),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨bk113.1.1.1.1.1,(zp false [5,20] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z188,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z188⟩,⟨Z1001,(zp true [11,28,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1956,(R (zp true [21,38,59] [] 0 0 (by decide)) u60 60),Z1956,Z1956⟩,⟨(R Z2834 u120 120),(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u116 116),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z357,(R (zp true [35,59] [32] 0 1 (by decide)) u60 60),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z357⟩,⟨Z1146,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87),Z1146,Z1146⟩,⟨Z2102,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z2102,Z2102⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [24,29] [40] 0 0 (by decide)) u30 30),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),bk43.1.1.1.1.2.2⟩,⟨Z1350,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u87 87),Z1350,Z1350⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3517,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 2 (by decide)),(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),bk1.1.2.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,19,21] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1754,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1754,Z1754⟩,⟨bk113.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [22,25] [16] 1 0 (by decide)) u87 87),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.2.2.2.2⟩,⟨(R (R Z1039 u92 92) u116 116),(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1984,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87),Z1984,Z1984⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z383,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Z383⟩,⟨Z1204,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2201,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z2201,Z2201⟩,⟨Z3322,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,25,28] [] 0 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),(R Z587 u16 16)⟩,⟨(R Z1385 u31 31),(zp true [14,28,37] [] 0 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2328 109),(zp true [35,37,41] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3557,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [9,17,20] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z926,(zp true [11,21,35] [] 0 0 (by decide)),Z926,Z926⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,57] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z286,(zp true [25,37] [32] 0 1 (by decide)),(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92) u116 116),Z286⟩,⟨Z1098,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z2025,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87),Z2025,Z2025⟩,⟨(R Z2970 u60 60),(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z399,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),(zp false [18,33,54] [] 0 0 (by decide)),Z399⟩,⟨(R Z1253 u120 120),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,38,41] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3399,(zp false [39,54] [46] 0 1 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u116 116),(R Z617 u92 92)⟩,⟨Z1483,(R (zp true [14,37,59] [] 0 0 (by decide)) u60 60),Z1483,Z1483⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3613,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z166,(zp true [11,41] [32] 0 1 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),Z166⟩,⟨(R Z984 u87 87),(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1887 u116 116),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z326,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),(zp false [17,18,23] [] 0 0 (by decide)),Z326⟩,⟨Z1130,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78),Z1130,Z1130⟩,⟨Z2062,(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),Z2062,Z2062⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z484,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z484⟩,⟨Z1310,(zp true [14,19,28] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u60 60),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3463,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),Z3463,Z3463⟩⟩,⟨⟨(R Z696 u30 30),(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1550,(zp true [19,21,37] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,17] [40] 1 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3677,(zp false [5,20,53] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 3 (by decide)),(zp false [5,23,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R (R Z748 u16 16) u31 31),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (zp true [19,22,25] [] 0 0 (by decide)) u87 87),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z175,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z175⟩,⟨Z990,(zp true [11,26,28] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z341,(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),(zp false [17,20,23] [] 0 0 (by decide)),Z341⟩,⟨Z1135,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1135,Z1135⟩,⟨Z2079,(zp true [25,28,38] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z500,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z500⟩,⟨Z1321,(R (zp true [14,19,59] [] 0 0 (by decide)) u60 60),Z1321,Z1321⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [28,38,59] [] 0 0 (by decide)) u60 60),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3489,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 4 (by decide)),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨(R Z824 u78 78),(zp true [11,14,21] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1653 95),(zp true [19,26,28] [] 0 0 (by decide)),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z193,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z193⟩,⟨Z1006,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z1006,Z1006⟩,⟨Z1967,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1967,Z1967⟩,⟨(R Z2839 u87 87),(R (zp false [15,57] [46] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z366,(R (zp true [37,62] [32] 0 1 (by decide)) u63 63),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z366⟩,⟨Z1154,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [25,37,47] [] 0 0 (by decide)) u48 48),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3153 u126 126),(zp false [24,54] [40] 1 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),(R (zp false [23,51,53] [] 0 0 (by decide)) u116 116),bk107.1.1.1.1.2.2⟩,⟨(R Z1355 u92 92),(R (zp true [14,25,47] [] 0 0 (by decide)) u48 48),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u60 60),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3527,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 0 (by decide)),(zp false [6,33,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z904,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z904,Z904⟩,⟨Z1775,(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),Z1775,Z1775⟩,⟨bk49.2.1.1.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z258,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z258⟩,⟨Z1063,(R (zp true [11,38,59] [] 0 0 (by decide)) u60 60),Z1063,Z1063⟩,⟨Z1991,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87),Z1991,Z1991⟩,⟨(R u56 Z2859 56),(zp false [17,53] [40] 1 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z388,(zp true [7,11,21] [] 0 0 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z388⟩,⟨(R u56 Z1217 56),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2206,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),Z2206,Z2206⟩,⟨Z3351,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),Z3351,Z3351⟩⟩,⟨⟨Z592,(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),Z592⟩,⟨(R Z1410 u92 92),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp true [35,38,62] [] 0 0 (by decide)) u63 63),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3574,(zp false [5,9,23] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,37] [32] 0 1 (by decide)),(zp false [9,17,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z933,(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),Z933,Z933⟩,⟨Z1853,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,23] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z296,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30) u116 116),Z296⟩,⟨Z1107,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78),Z1107,Z1107⟩,⟨Z2044,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u87 87),Z2044,Z2044⟩,⟨Z2988,(zp false [18,53] [40] 1 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),bk65.2.2.2.2.2.1⟩,⟨Z1276,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78),Z1276,Z1276⟩,⟨bk107.1.2.2.1.1,(R (zp true [26,41,62] [] 0 0 (by decide)) u63 63),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3433,(R (zp false [51,54] [46] 0 1 (by decide)) u116 116),Z3433,Z3433⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u48 48),(zp false [39,53,54] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨(R u95 Z1494 95),(R (zp true [14,41,47] [] 0 0 (by decide)) u48 48),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨Z2483,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z2483,Z2483⟩,⟨Z3639,(zp false [5,17,23] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 2 (by decide)),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk65.1.1.1.2.1⟩,⟨(R u95 Z758 95),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 Z1604 95),(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z179,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R (zp false [9,29,51] [] 0 0 (by decide)) u30 30) u116 116),Z179⟩,⟨Z994,(zp true [11,26,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨bk109.1.2.1.1.1,(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2785 u126 126),(R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),(zp false [17,20,53] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1139,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1139,Z1139⟩,⟨Z2088,(R (zp true [25,28,62] [] 0 0 (by decide)) u63 63),Z2088,Z2088⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,19,35] [] 0 0 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R Z507 u78 78)⟩,⟨(R Z1330 u30 30),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk107.2.2.1.1.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u63 63),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3496,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 2 (by decide)),(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.2.1⟩,⟨Z828,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z828,Z828⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [19,26] [16] 1 0 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1016,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1016,Z1016⟩,⟨Z1972,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [17,20] [46] 0 1 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z376,(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z376⟩,⟨Z1161,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2175,(R (zp true [25,38,62] [] 0 0 (by decide)) u63 63),Z2175,Z2175⟩,⟨(R u95 Z3250 95),(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z559,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z559⟩,⟨Z1360,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1360,Z1360⟩,⟨bk109.2.1.1.1.2,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3543,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),Z3543,Z3543⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 7 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨Z908,(zp true [11,19,41] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1781,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z267,(R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u87 87),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u116 116),Z267⟩,⟨(R Z1089 u87 87),(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1995,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87),Z1995,Z1995⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z392,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),(R (R (zp false [18,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z392⟩,⟨Z1239,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1239,Z1239⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3378,(R (zp false [29,57] [40] 0 0 (by decide)) u30 30),Z3378,Z3378⟩⟩,⟨⟨Z606,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u116 116),Z606⟩,⟨Z1427,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1427,Z1427⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3585,(R (zp false [5,9,51] [] 0 0 (by decide)) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Z158⟩,⟨Z957,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z957,Z957⟩,⟨Z1862,(R (zp true [21,25,47] [] 0 0 (by decide)) u48 48),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z300,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z300⟩,⟨(R Z1119 u30 30),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2050,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u87 87),Z2050,Z2050⟩,⟨(R Z2995 u126 126),(zp false [20,23] [46] 0 1 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z459,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),Z459⟩,⟨Z1301,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),Z1301,Z1301⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3452,(zp false [53,57] [40] 1 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,35,59] [] 0 0 (by decide)) u60 60),(zp false [53,54,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R u95 Z1503 95),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3654,(zp false [5,18,23] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 0 (by decide)),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u116 116),bk65.1.1.2.1.2.1⟩,⟨Z810,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨(R u95 Z1611 95),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u87 87),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z185,(zp true [14,19] [16] 1 0 (by decide)),(zp false [9,53,54] [] 0 0 (by decide)),Z185⟩,⟨Z998,(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),Z998,Z998⟩,⟨Z1949,(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),Z1949,Z1949⟩,⟨(R u56 Z2797 56),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z353,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60),(zp false [17,23,39] [] 0 0 (by decide)),Z353⟩,⟨Z1143,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1143,Z1143⟩,⟨(R Z2099 u120 120),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),(zp false [23,54] [46] 0 1 (by decide)),(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),(R Z511 u78 78)⟩,⟨Z1341,(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),Z1341,Z1341⟩,⟨bk45.2.1.1.1.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,⟨Z3503,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 51 5 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,28,59] [] 0 0 (by decide)) u60 60),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,9] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.1⟩,⟨(R Z1036 u92 92),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1981,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1981,Z1981⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z380,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),Z380⟩,⟨(R Z1173 u31 31),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2180,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z2180,Z2180⟩,⟨Z3317,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87),(R (R (zp false [24,29,51] [] 0 0 (by decide)) u30 30) u116 116),Z579⟩,⟨(R Z1381 u31 31),(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk109.1.2.1.2.1,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u60 60),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3548,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 5 (by decide)),(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u116 116),bk1.2.1.2.1.2.2⟩,⟨Z923,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z923,Z923⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2647 56),(zp false [6,53] [46] 0 1 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z276,(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z276⟩,⟨(R Z1094 u87 87),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2018,(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u60 60) u87 87),Z2018,Z2018⟩,⟨Z2946,(zp false [18,24] [40] 1 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z396,(zp true [7,11,41] [] 0 0 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Z396⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2225 43),(R (zp true [26,35,62] [] 0 0 (by decide)) u63 63),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3393,(zp false [33,53] [40] 1 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,28,41] [] 0 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),(R Z614 u92 92)⟩,⟨(R (R Z1438 u32 32) u60 60),(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3594,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z162,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(zp false [9,23,24] [] 0 0 (by decide)),Z162⟩,⟨Z970,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u87 87),Z970,Z970⟩,⟨(R Z1884 u116 116),(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2734,(zp false [9,54] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z320,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u116 116),Z320⟩,⟨Z1126,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z2056,(R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u63 63) u87 87),Z2056,Z2056⟩,⟨Z2999,(zp false [20,33] [40] 1 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z475,(zp true [7,14,19] [] 0 0 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z475⟩,⟨Z1306,(zp true [14,19,21] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3458,(zp false [3,5,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u63 63),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1517,(zp true [19,21,28] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,5] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3672,(zp false [5,20,24] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 0 (by decide)),(zp false [5,33,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z820,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z820,Z820⟩,⟨(R u95 (R Z1620 u87 87) 95),(zp true [19,25,41] [] 0 0 (by decide)),(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R u113 Z2521 113),(zp false [5,20] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z189⟩,⟨Z1002,(zp true [11,28,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1959,(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),Z1959,Z1959⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z359,(R (zp true [35,62] [32] 0 1 (by decide)) u63 63),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Z359⟩,⟨Z1147,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u87 87),Z1147,Z1147⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [25,35,47] [] 0 0 (by decide)) u48 48),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,21,28] [] 0 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),bk43.1.1.1.2.2.1⟩,⟨Z1351,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u87 87),Z1351,Z1351⟩,⟨bk45.1.2.1.2.1,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u63 63),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3519,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 3 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1755,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1755,Z1755⟩,⟨(R Z2574 u116 116),(zp false [6,18] [40] 1 0 (by decide)),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.2.2.1.1.1⟩,⟨(R (R Z1040 u92 92) u116 116),(zp true [11,37,41] [] 0 0 (by decide)),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1985,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u87 87),Z1985,Z1985⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [17,39] [40] 1 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z384,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z384⟩,⟨(R u56 Z1205 56),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2202,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z2202,Z2202⟩,⟨Z3323,(R (zp false [29,39] [40] 1 0 (by decide)) u30 30),Z3323,Z3323⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),(R Z588 u16 16)⟩,⟨(R u95 Z1397 95),(zp true [14,28,41] [] 0 0 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2329,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z2329,Z2329⟩,⟨Z3559,(zp false [5,6,54] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z927,(zp true [11,21,37] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1833,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1833,Z1833⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z289,(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z289⟩,⟨Z1099,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z2028,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u87 87),Z2028,Z2028⟩,⟨Z2975,(zp false [18,33] [40] 1 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z400,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R (zp false [18,39,51] [] 0 0 (by decide)) u116 116),Z400⟩,⟨Z1254,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨bk107.2.1.1.1.1,(R (zp true [26,38,59] [] 0 0 (by decide)) u60 60),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3415,(zp false [39,57] [40] 1 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),bk45.1.1.1.1.1⟩,⟨Z1484,(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),Z1484,Z1484⟩,⟨Z2472,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z2472,Z2472⟩,⟨Z3620,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z167,(R (zp true [11,47] [32] 0 1 (by decide)) u48 48),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z167⟩,⟨(R Z985 u87 87),(zp true [11,25,35] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1888 u116 116),(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u56 Z2750 56),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z328,(R (zp true [28,59] [32] 0 1 (by decide)) u60 60),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z328⟩,⟨Z1131,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78),Z1131,Z1131⟩,⟨(R u56 Z2065 56),(R (zp true [25,26,62] [] 0 0 (by decide)) u63 63),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk107.2.2.2.1.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z485,(zp true [7,14,41] [] 0 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Z485⟩,⟨Z1311,(zp true [14,19,35] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [28,35,62] [] 0 0 (by decide)) u63 63),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3464,(zp false [3,9,33] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1556,(zp true [19,21,41] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨(R u49 Z2505 49),(zp false [3,20] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3679,(zp false [5,20,57] [] 0 0 (by decide)),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 5 (by decide)),(zp false [5,23,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R (R Z749 u16 16) u31 31),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1599 95),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z176,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z176⟩,⟨Z991,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z991,Z991⟩,⟨bk109.1.1.2.2.1,(zp true [21,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z344,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),(zp false [17,20,24] [] 0 0 (by decide)),Z344⟩,⟨Z1136,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78),Z1136,Z1136⟩,⟨Z2080,(zp true [25,28,41] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z501,(zp true [7,19,25] [] 0 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),Z501⟩,⟨Z1322,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),Z1322,Z1322⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [28,38,62] [] 0 0 (by decide)) u63 63),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3491,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 5 (by decide)),(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),(R u65 Z34 65)⟩,⟨(R Z825 u78 78),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1654 95),(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨bk49.1.2.1.2.1,(zp false [5,33] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z194,(R (zp true [14,47] [32] 0 1 (by decide)) u48 48),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z194⟩,⟨Z1007,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),Z1007,Z1007⟩,⟨Z1968,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1968,Z1968⟩,⟨(R u56 Z2841 56),(zp false [17,18] [40] 1 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z369,(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z369⟩,⟨Z1155,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),Z1155,Z1155⟩,⟨Z2155,(R (zp true [25,37,59] [] 0 0 (by decide)) u60 60),Z2155,Z2155⟩,⟨(R u64 (R u62 Z3160 62) 64),(zp false [24,57] [40] 1 0 (by decide)),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),(R (zp false [23,51,54] [] 0 0 (by decide)) u116 116),bk107.1.1.2.1.1⟩,⟨(R Z1356 u92 92),(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk109.2.1.1.1.1,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3531,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 1 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z905,(zp true [11,19,35] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1778,(zp true [19,37,41] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.1.1,(zp false [6,23] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z261,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z261⟩,⟨Z1065,(R (zp true [11,38,62] [] 0 0 (by decide)) u63 63),Z1065,Z1065⟩,⟨Z1992,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u87 87),Z1992,Z1992⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [17,53] [46] 0 1 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z389,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Z389⟩,⟨(R u56 Z1220 56),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3357,(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),Z3357,Z3357⟩⟩,⟨⟨Z593,(zp true [7,26,41] [] 0 0 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z593⟩,⟨Z1415,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),Z1415,Z1415⟩,⟨bk45.2.1.2.1.1,(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3575,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u48 48),(zp false [9,17,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z934,(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),Z934,Z934⟩,⟨Z1856,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1856,Z1856⟩,⟨bk113.2.2.1.1.1,(zp false [9,24] [40] 1 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R Z297 u78 78)⟩,⟨Z1108,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),Z1108,Z1108⟩,⟨Z2046,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u87 87),Z2046,Z2046⟩,⟨Z2992,(zp false [18,54] [40] 1 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1278,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z1278,Z1278⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3434,(R (zp false [51,57] [40] 1 0 (by decide)) u116 116),Z3434,Z3434⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R (zp false [51,53,54] [] 0 0 (by decide)) u116 116),bk109.1.1.1.1.2⟩,⟨(R u95 Z1495 95),(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R Z2484 u128 128),(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3641,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 3 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z772,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u95 Z1605 95),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk113.1.1.2.1.1,(zp false [3,57] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z181,(R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),Z181⟩,⟨Z995,(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),Z995,Z995⟩,⟨Z1939,(zp true [21,37,41] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u48 48),(zp false [17,23,24] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1140,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1140,Z1140⟩,⟨Z2090,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z2090,Z2090⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [23,33] [40] 1 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,19,37] [] 0 0 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R Z508 u78 78)⟩,⟨Z1338,(zp true [14,21,41] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3498,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 51 0 (by decide)),(zp false [6,18,23] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z829 u78 78),(zp true [11,14,35] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,28,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [19,28] [16] 1 0 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.2.2.1.2.1.2⟩,⟨Z1018,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1018,Z1018⟩,⟨Z1973,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87),Z1973,Z1973⟩,⟨(R u56 Z2847 56),(zp false [17,23] [46] 0 1 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),(R Z377 u16 16)⟩,⟨Z1164,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1164,Z1164⟩,⟨Z2176,(R (zp true [25,41,47] [] 0 0 (by decide)) u48 48),Z2176,Z2176⟩,⟨(R u95 Z3252 95),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z565,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z565⟩,⟨Z1362,(zp true [14,26,37] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3545,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 2 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨Z920,(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),Z920,Z920⟩,⟨Z1782,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,51] [40] 1 0 (by decide)) u116 116),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z268,(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u87 87),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z268⟩,⟨(R Z1090 u87 87),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1996,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87),Z1996,Z1996⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z393,(zp true [7,11,35] [] 0 0 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z393⟩,⟨Z1241,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u48 48) u78 78),Z1241,Z1241⟩,⟨bk43.2.1.1.1.2.2,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z3382,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),Z3382,Z3382⟩⟩,⟨⟨Z609,(R (zp true [7,28,31] [] 0 0 (by decide)) u32 32),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z609⟩,⟨(R Z1434 u32 32),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk109.2.1.2.2.1,(zp true [37,38,41] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3589,(zp false [5,9,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,(zp true [11,14] [32] 0 1 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),Z159⟩,⟨Z958,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z958,Z958⟩,⟨Z1863,(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,39] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z308,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z308⟩,⟨Z1122,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨(R u56 Z2052 56),(R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2996,(zp false [20,24] [40] 1 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z469,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78),(zp false [20,24,53] [] 0 0 (by decide)),Z469⟩,⟨Z1302,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u60 60) u78 78),Z1302,Z1302⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u32 32),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3454,(zp false [54,57] [40] 1 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u95 Z1504 95),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk49.1.1.1.2.1,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u60 60) u63 63),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3656,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 2 (by decide)),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk65.1.1.2.1.2.2⟩,⟨Z811,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u95 Z1614 95),(zp true [19,25,28] [] 0 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,18] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z186,(zp true [14,25] [16] 1 0 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z186⟩,⟨Z999,(zp true [11,28,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1950,(zp true [21,38,41] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2827,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨Z354,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u63 63),(R (zp false [17,23,51] [] 0 0 (by decide)) u116 116),Z354⟩,⟨Z1144,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1144,Z1144⟩,⟨(R Z2100 u120 120),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,(zp false [23,57] [40] 1 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z512,(R (zp true [7,19,59] [] 0 0 (by decide)) u60 60),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),Z512⟩,⟨Z1342,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z1342,Z1342⟩,⟨bk45.1.2.2.1.1,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3505,(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 3 (by decide)),(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),bk1.1.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1731,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1731,Z1731⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.1⟩,⟨(R (R Z1037 u92 92) u116 116),(zp true [11,35,41] [] 0 0 (by decide)),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1982,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87),Z1982,Z1982⟩,⟨(R u56 Z2852 56),(R (zp false [17,29] [40] 0 0 (by decide)) u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z381,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u60 60),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),Z381⟩,⟨Z1201,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),Z1201,Z1201⟩,⟨Z2197,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2197,Z2197⟩,⟨Z3319,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z581,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u87 87),(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Z581⟩,⟨(R Z1382 u31 31),(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨bk109.1.2.1.1.2,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48) u63 63),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3553,(zp false [3,33,54] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 6 (by decide)),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Z924,(zp true [11,21,26] [] 0 0 (by decide)),Z924,Z924⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2652 u60 60),(zp false [6,54] [40] 1 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z277,(R (zp true [25,31] [32] 0 0 (by decide)) u32 32),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z277⟩,⟨Z1095,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2020,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u63 63) u87 87),Z2020,Z2020⟩,⟨(R u62 Z2963 62),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z397,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),Z397⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u60 60),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3394,(zp false [33,54] [40] 1 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),(R Z615 u92 92)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (zp true [14,35,62] [] 0 0 (by decide)) u63 63),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [37,41,59] [] 0 0 (by decide)) u60 60),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3595,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z164⟩,⟨Z982,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u87 87),Z982,Z982⟩,⟨Z1885,(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),Z1885,Z1885⟩,⟨(R u62 (R u56 Z2745 56) 62),(zp false [9,57] [40] 1 0 (by decide)),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z321,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z321⟩,⟨Z1127,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨(R u56 Z2059 56),(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z478,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Z478⟩,⟨Z1307,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1307,Z1307⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3460,(zp false [3,6,23] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (zp true [7,38,59] [] 0 0 (by decide)) u60 60),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1546,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z1546,Z1546⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,6] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3674,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 1 (by decide)),(zp false [5,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z821,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),Z821,Z821⟩,⟨(R u95 (R Z1622 u87 87) 95),(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨Z2522,(zp false [5,23] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z190,(zp true [14,35] [32] 0 1 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z190⟩,⟨Z1003,(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),Z1003,Z1003⟩,⟨Z1962,(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),Z1962,Z1962⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z360,(zp true [37,41] [16] 1 0 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),Z360⟩,⟨Z1149,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78) u87 87),Z1149,Z1149⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,21,35] [] 0 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),bk107.1.1.1.2.1.1⟩,⟨Z1352,(zp true [14,25,28] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3521,(zp false [3,23,39] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 57 4 (by decide)),(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u116 116),bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,25] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1756,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1756,Z1756⟩,⟨Z2575,(zp false [6,18] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z244,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z244⟩,⟨(R (R Z1041 u92 92) u116 116),(R (zp true [11,37,59] [] 0 0 (by decide)) u60 60),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1988,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u87 87),Z1988,Z1988⟩,⟨(R u56 Z2856 56),(zp false [17,39] [46] 0 1 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z385,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),Z385⟩,⟨Z1207,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2203,(R (zp true [26,28,59] [] 0 0 (by decide)) u60 60),Z2203,Z2203⟩,⟨Z3324,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z589,(zp true [7,25,41] [] 0 0 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),Z589⟩,⟨(R u95 Z1399 95),(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk45.2.1.2.2.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u60 60),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3560,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z3560,Z3560⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,25] [16] 1 0 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z930,(zp true [11,21,38] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1837,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨bk49.2.1.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z292,(R (zp true [25,47] [32] 0 1 (by decide)) u48 48),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z292⟩,⟨Z1101,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),Z1101,Z1101⟩,⟨Z2029,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u87 87),Z2029,Z2029⟩,⟨Z2976,(zp false [18,39] [46] 0 1 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z402,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(zp false [18,39,54] [] 0 0 (by decide)),Z402⟩,⟨Z1255,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78),Z1255,Z1255⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3417,(R (zp false [51,53] [40] 1 0 (by decide)) u116 116),Z3417,Z3417⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),bk45.1.1.1.1.2.1⟩,⟨(R (R Z1489 u30 30) u31 31),(zp true [14,38,41] [] 0 0 (by decide)),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨Z2476,(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),Z2476,Z2476⟩,⟨Z3632,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60),(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),Z172⟩,⟨Z986,(R (zp true [11,25,47] [] 0 0 (by decide)) u48 48),Z986,Z986⟩,⟨(R Z1889 u116 116),(R (zp true [21,28,59] [] 0 0 (by decide)) u60 60),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u62 Z2754 62),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z330,(R (zp true [28,62] [32] 0 1 (by decide)) u63 63),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Z330⟩,⟨Z1132,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z1132,Z1132⟩,⟨(R u56 Z2068 56),(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z488,(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z488⟩,⟨Z1315,(zp true [14,19,37] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.2.1.2.2.1.1,(zp true [28,37,41] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3465,(zp false [3,9,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z724,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z724,Z724⟩,⟨(R (R Z1568 u78 78) u126 126),(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk113.1.1.1.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3680,(zp false [5,23,24] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
