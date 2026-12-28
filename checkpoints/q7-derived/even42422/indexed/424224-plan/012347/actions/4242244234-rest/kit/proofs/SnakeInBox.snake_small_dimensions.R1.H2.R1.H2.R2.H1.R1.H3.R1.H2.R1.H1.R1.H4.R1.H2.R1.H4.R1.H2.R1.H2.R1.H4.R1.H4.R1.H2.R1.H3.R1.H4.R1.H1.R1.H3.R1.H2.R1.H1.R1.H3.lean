import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s29605 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 11979106311192) (lf 3589) (lf 3589)) (node (lf 31317118601) (lf 7048852026711064) (lf 31317118601) (lf 31317118601)) (node (lf 16245767640260) (lf 8458432923343948) (lf 16245767640260) (lf 16245767640260)) (node (lf 32409245391) (lf 8316450161850382) (lf 32409245391) (lf 32409245391))) (node (node (lf 7048438653193348) (lf 13424771230766) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14914706987) (lf 12528166399006) (lf 14914706987) (lf 14914706987)) (node (lf 6128983214411523092) (lf 29974093862) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126647) (lf 8315216164049956) (lf 126647) (lf 126647))) (node (node (lf 54600334) (lf 34142485600) (lf 54600334) (lf 54600334)) (node (lf 7664854567) (lf 12530055408684) (lf 7664854567) (lf 7664854567)) (node (lf 104091) (lf 6274518809596936) (lf 104091) (lf 104091)) (node (lf 208137) (lf 22831718442) (lf 208137) (lf 208137))) (node (node (lf 25677344399) (lf 12526297312272) (lf 25677344399) (lf 25677344399)) (node (lf 101059) (lf 14179591298094) (lf 101059) (lf 101059)) (node (lf 62770855) (lf 22831715340) (lf 62770855) (lf 62770855)) (node (lf 212315) (lf 15970863194160) (lf 212315) (lf 212315)))) (node (node (node (lf 6836920372497540) (lf 13423424854046) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8245123388097674) (lf 14588952212504) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8389164252632206) (lf 16521157984340) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8953355323415726) (lf 11702189970452) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 73231) (lf 24470385718) (lf 73231) (lf 73231)) (node (lf 16380782793894) (lf 8458289310373918) (lf 16380782793894) (lf 16380782793894)) (node (lf 60951) (lf 16797529598002) (lf 60951) (lf 60951)) (node (lf 34423820504) (lf 6908391025828900) (lf 34423820504) (lf 34423820504))) (node (node (lf 77335) (lf 8454714018508816) (lf 77335) (lf 77335)) (node (lf 14970409) (lf 8458016311513132) (lf 14970409) (lf 14970409)) (node (lf 65119) (lf 13074970472456) (lf 65119) (lf 65119)) (node (lf 216361) (lf 9019454172193834) (lf 216361) (lf 216361))) (node (node (lf 87715) (lf 7262018771392528) (lf 87715) (lf 87715)) (node (lf 101959) (lf 24460162102) (lf 101959) (lf 101959)) (node (lf 61197001) (lf 32779558924) (lf 61197001) (lf 61197001)) (node (lf 209263) (lf 16241715605554) (lf 209263) (lf 209263)))) (node (node (node (lf 43848327) (lf 13423427475496) (lf 43848327) (lf 43848327)) (node (lf 14642600485) (lf 14588955371544) (lf 14642600485) (lf 14642600485)) (node (lf 10891858449) (lf 15352396292104) (lf 10891858449) (lf 10891858449)) (node (lf 6633282059200667696) (lf 12251945788436) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 23529856651) (lf 51167290) (lf 23529856651) (lf 23529856651)) (node (lf 15494707) (lf 7189454224644136) (lf 15494707) (lf 15494707)) (node (lf 25473621) (lf 12250333583368) (lf 25473621) (lf 25473621)) (node (lf 6849983638762731580) (lf 9023164218658852) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 78361) (lf 6063276210278416) (lf 78361) (lf 78361)) (node (lf 32799277) (lf 14591647066156) (lf 32799277) (lf 32799277)) (node (lf 124647) (lf 19071507468) (lf 124647) (lf 124647)) (node (lf 214327) (lf 9023439901874218) (lf 214327) (lf 214327))) (node (node (lf 24607806119) (lf 8953342545420304) (lf 24607806119) (lf 24607806119)) (node (lf 28104297097) (lf 16517134606390) (lf 28104297097) (lf 28104297097)) (node (lf 65920747) (lf 15968178829324) (lf 65920747) (lf 65920747)) (node (lf 210303) (lf 8601228507404338) (lf 210303) (lf 210303)))) (node (node (node (lf 22720877191) (lf 13770112929836) (lf 22720877191) (lf 22720877191)) (node (lf 16243074880676) (lf 6415396690745374) (lf 16243074880676) (lf 16243074880676)) (node (lf 32401365649) (lf 15346766466084) (lf 32401365649) (lf 32401365649)) (node (lf 64875251) (lf 8319474624155668) (lf 64875251) (lf 64875251))) (node (node (lf 21242383) (lf 27431598156) (lf 21242383) (lf 21242383)) (node (lf 16020005) (lf 16515255558184) (lf 16020005) (lf 16020005)) (node (lf 63051) (lf 5992631513925640) (lf 63051) (lf 63051)) (node (lf 17347443313) (lf 12254361707558) (lf 17347443313) (lf 17347443313))) (node (node (lf 81563) (lf 7470925982226448) (lf 81563) (lf 81563)) (node (lf 50159263) (lf 8949360842271790) (lf 50159263) (lf 50159263)) (node (lf 64344805) (lf 11704333781004) (lf 64344805) (lf 64344805)) (node (lf 218441) (lf 27938287664) (lf 218441) (lf 218441))) (node (node (lf 7661178377) (lf 11565298372632) (lf 7661178377) (lf 7661178377)) (node (lf 53843595) (lf 17486992433210) (lf 53843595) (lf 53843595)) (node (lf 32408717997) (lf 11289067800590) (lf 32408717997) (lf 32408717997)) (node (lf 13423689620496) (lf 8319479992864828) (lf 13423689620496) (lf 13423689620496))))) (node (node (node (node (lf 75397) (lf 26212332568) (lf 75397) (lf 75397)) (node (lf 31182900360) (lf 8456226920750104) (lf 31182900360) (lf 31182900360)) (node (lf 106063) (lf 8951426453121100) (lf 106063) (lf 106063)) (node (lf 34288819919) (lf 8388193296097294) (lf 34288819919) (lf 34288819919))) (node (node (lf 71179) (lf 13770113454126) (lf 71179) (lf 71179)) (node (lf 5444222897720151054) (lf 12528183700510) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 32939281045) (lf 28364533802) (lf 32939281045) (lf 32939281045)) (node (lf 66973367) (lf 22026412068) (lf 66973367) (lf 66973367))) (node (node (lf 47000211) (lf 34142485628) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091174) (lf 13766999700524) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 25475669) (lf 12250333601800) (lf 25475669) (lf 25475669)) (node (lf 206095) (lf 16240641859626) (lf 206095) (lf 206095))) (node (node (lf 15281266961550) (lf 14038120559632) (lf 15281266961550) (lf 15281266961550)) (node (lf 11428729413) (lf 8458841213675566) (lf 11428729413) (lf 11428729413)) (node (lf 15194180169) (lf 16240641856524) (lf 15194180169) (lf 15194180169)) (node (lf 211297) (lf 17620136927280) (lf 211297) (lf 211297)))) (node (node (node (lf 18094597) (lf 26213905438) (lf 18094597) (lf 18094597)) (node (lf 6588487205) (lf 17475181245464) (lf 6588487205) (lf 6588487205)) (node (lf 10892384841) (lf 8953351672225876) (lf 10892384841) (lf 10892384841)) (node (lf 15195757137) (lf 8385582761268244) (lf 15195757137) (lf 15195757137))) (node (node (lf 10615537167) (lf 24470405174) (lf 10615537167) (lf 10615537167)) (node (lf 6589012521) (lf 14589768017950) (lf 6589012521) (lf 6589012521)) (node (lf 111303) (lf 29985120312) (lf 111303) (lf 111303)) (node (lf 33355323) (lf 9019453366887460) (lf 33355323) (lf 33355323))) (node (node (lf 14433815) (lf 6062589015505936) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 7473128763594796) (lf 8471737907) (lf 8471737907)) (node (lf 114335) (lf 16785836371976) (lf 114335) (lf 114335)) (node (lf 216367) (lf 17615036641322) (lf 216367) (lf 216367))) (node (node (lf 10766853) (lf 8950868644239376) (lf 10766853) (lf 10766853)) (node (lf 52792967) (lf 14043226085430) (lf 52792967) (lf 52792967)) (node (lf 63296169) (lf 13492926047244) (lf 63296169) (lf 63296169)) (node (lf 218023) (lf 7331292567861298) (lf 218023) (lf 218023)))) (node (node (node (lf 43855495) (lf 22591337512) (lf 43855495) (lf 43855495)) (node (lf 8199096845) (lf 16513104920600) (lf 8199096845) (lf 8199096845)) (node (lf 15192072777) (lf 29975139340) (lf 15192072777) (lf 15192072777)) (node (lf 32409246441) (lf 8597238751192084) (lf 32409246441) (lf 32409246441))) (node (node (lf 27829026447) (lf 51181626) (lf 27829026447) (lf 27829026447)) (node (lf 16654588003474) (lf 8456091629279272) (lf 16654588003474) (lf 16654588003474)) (node (lf 25473561) (lf 16236078438408) (lf 25473561) (lf 25473561)) (node (lf 6886012574026480702) (lf 9023988852385828) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14955017) (lf 7259544870211600) (lf 14955017) (lf 14955017)) (node (lf 8471211551) (lf 17477865619500) (lf 8471211551) (lf 8471211551)) (node (lf 120515) (lf 16236883745804) (lf 120515) (lf 120515)) (node (lf 210235) (lf 12943168136240) (lf 210235) (lf 210235))) (node (node (lf 8104935923207842) (lf 6132958833949720) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8177645701663940) (lf 14595931543610) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 16243326221324) (lf 61707947) (lf 61707947)) (node (lf 217471) (lf 16792815695928) (lf 217471) (lf 217471)))) (node (node (node (lf 27022135943) (lf 14182429793324) (lf 27022135943) (lf 27022135943)) (node (lf 8468586027) (lf 7259821627168798) (lf 8468586027) (lf 8468586027)) (node (lf 16520780028048) (lf 29973569572) (lf 16520780028048) (lf 16520780028048)) (node (lf 65922739) (lf 6274247689784356) (lf 65922739) (lf 65922739))) (node (node (lf 10876099081) (lf 27700033614) (lf 10876099081) (lf 10876099081)) (node (lf 30700069) (lf 11980289629228) (lf 30700069) (lf 30700069)) (node (lf 114397) (lf 7329637663262728) (lf 114397) (lf 114397)) (node (lf 67501809) (lf 9019453635322918) (lf 67501809) (lf 67501809))) (node (node (lf 41760395) (lf 8948669620967440) (lf 41760395) (lf 41760395)) (node (lf 34275684015) (lf 23379080238) (lf 34275684015) (lf 34275684015)) (node (lf 62245573) (lf 12941289080844) (lf 62245573) (lf 62245573)) (node (lf 215375) (lf 32779563056) (lf 215375) (lf 215375))) (node (node (lf 6587435529) (lf 6415395885439000) (lf 6587435529) (lf 6587435529)) (node (lf 105037) (lf 14045642004552) (lf 105037) (lf 105037)) (node (lf 16524545476780) (lf 7329775907523598) (lf 16524545476780) (lf 16524545476780)) (node (lf 14590444349456) (lf 8601367556971582) (lf 14590444349456) (lf 14590444349456))))) (node (node (node (node (lf 75399) (lf 14594741413912) (lf 75399) (lf 75399)) (node (lf 5370334616419582986) (lf 7190139271932952) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 6020685853485732934) (lf 16520087396428) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288293551) (lf 11289873106964) (lf 34288293551) (lf 34288293551))) (node (node (lf 40705675) (lf 14594747181102) (lf 40705675) (lf 40705675)) (node (lf 25681548943) (lf 21231596574) (lf 25681548943) (lf 25681548943)) (node (lf 8600133718083732) (lf 58486832) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 67496681) (lf 15964957597732) (lf 67496681) (lf 67496681))) (node (node (lf 22295061) (lf 6132545443344400) (lf 22295061) (lf 22295061)) (node (lf 25683650215) (lf 23110644780) (lf 25683650215) (lf 25683650215)) (node (lf 32815701) (lf 14311925768200) (lf 32815701) (lf 32815701)) (node (lf 213279) (lf 6626916852327466) (lf 213279) (lf 213279))) (node (node (lf 25443857) (lf 19359888400) (lf 25443857) (lf 25443857)) (node (lf 28641168005) (lf 23386439726) (lf 28641168005) (lf 28641168005)) (node (lf 12674084653010984) (lf 14704652) (lf 12674084653010984) (lf 12674084653010984)) (node (lf 218465) (lf 16386939738160) (lf 218465) (lf 218465)))) (node (node (node (lf 43330181) (lf 14594742986782) (lf 43330181) (lf 43330181)) (node (lf 8199099941) (lf 8458013627158552) (lf 8199099941) (lf 8199099941)) (node (lf 13040393801) (lf 34124396640) (lf 13040393801) (lf 13040393801)) (node (lf 15195742769) (lf 19878928404) (lf 15195742769) (lf 15195742769))) (node (node (lf 23526186635) (lf 24470419510) (lf 23526186635) (lf 23526186635)) (node (lf 15179472425) (lf 17475986571294) (lf 15179472425) (lf 15179472425)) (node (lf 108183) (lf 32804497464) (lf 108183) (lf 108183)) (node (lf 17346914925) (lf 15964957601828) (lf 17346914925) (lf 17346914925))) (node (node (lf 40185479) (lf 7047751441333264) (lf 40185479) (lf 40185479)) (node (lf 5658706694147429402) (lf 8950872402335788) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 52837) (lf 7331424369671176) (lf 52837) (lf 52837)) (node (lf 203057) (lf 9020141366966314) (lf 203057) (lf 203057))) (node (node (lf 15691170269858) (lf 14587881629712) (lf 15691170269858) (lf 15691170269858)) (node (lf 10890807817) (lf 8458429970553910) (lf 10890807817) (lf 10890807817)) (node (lf 120427) (lf 16791473513484) (lf 120427) (lf 120427)) (node (lf 199555) (lf 6909217538604082) (lf 199555) (lf 199555)))) (node (node (node (lf 9804456457) (lf 17477338463272) (lf 9804456457) (lf 9804456457)) (node (lf 25412589221) (lf 8953343619162136) (lf 25412589221) (lf 25412589221)) (node (lf 28105874121) (lf 34418262028) (lf 28105874121) (lf 28105874121)) (node (lf 32408720081) (lf 16237689073684) (lf 32408720081) (lf 32408720081))) (node (node (lf 7259959083209862) (lf 26894712904) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14968341) (lf 11979762719784) (lf 14968341) (lf 14968341)) (node (lf 56994457) (lf 7328125834763272) (lf 56994457) (lf 56994457)) (node (lf 34560931567) (lf 12254360133670) (lf 34560931567) (lf 34560931567))) (node (node (lf 20574709896) (lf 11564231970832) (lf 20574709896) (lf 20574709896)) (node (lf 17062196767) (lf 12530313882670) (lf 17062196767) (lf 17062196767)) (node (lf 100003) (lf 12251944200204) (lf 100003) (lf 100003)) (node (lf 220475) (lf 15966836646960) (lf 220475) (lf 220475))) (node (node (lf 86569) (lf 7188490004479000) (lf 86569) (lf 86569)) (node (lf 8177645701663880) (lf 17482160576570) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16806894157) (lf 16386939738124) (lf 16806894157) (lf 16806894157)) (node (lf 11221713563664) (lf 17623358165048) (lf 11221713563664) (lf 11221713563664)))) (node (node (node (lf 22722974341) (lf 26217594924) (lf 22722974341) (lf 22722974341)) (node (lf 6589009423) (lf 11840988928030) (lf 6589009423) (lf 6589009423)) (node (lf 109267) (lf 29973573668) (lf 109267) (lf 109267)) (node (lf 64342741) (lf 8314941286140964) (lf 64342741) (lf 64342741))) (node (node (lf 12853769) (lf 28496951380) (lf 12853769) (lf 12853769)) (node (lf 30702101) (lf 8456229605104684) (lf 30702101) (lf 30702101)) (node (lf 113307) (lf 5992768952880136) (lf 113307) (lf 113307)) (node (lf 199555) (lf 16240104992806) (lf 199555) (lf 199555))) (node (node (lf 57750676) (lf 11976541494288) (lf 57750676) (lf 57750676)) (node (lf 97468) (lf 7191379175313454) (lf 97468) (lf 97468)) (node (lf 60132005) (lf 16377276024844) (lf 60132005) (lf 60132005)) (node (lf 212309) (lf 15968178829360) (lf 212309) (lf 212309))) (node (node (lf 14103628297) (lf 7259820821862424) (lf 14103628297) (lf 14103628297)) (node (lf 10891856397) (lf 8458432386473032) (lf 10891856397) (lf 10891856397)) (node (lf 16524543891628) (lf 8385581955961870) (lf 16524543891628) (lf 16524543891628)) (node (lf 16518884679696) (lf 8389851421921360) (lf 16518884679696) (lf 16518884679696))))) (node (node (node (node (lf 83595) (lf 21917399064) (lf 83595) (lf 83595)) (node (lf 31587130027) (lf 12527378394136) (lf 31587130027) (lf 31587130027)) (node (lf 32132931215) (lf 16520352677966) (lf 32132931215) (lf 32132931215)) (node (lf 8953355324476622) (lf 8596276678510612) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 53302923) (lf 23396677678) (lf 53302923) (lf 53302923)) (node (lf 32128196263) (lf 8458014432464926) (lf 32128196263) (lf 32128196263)) (node (lf 45591) (lf 15349991373874) (lf 45591) (lf 45591)) (node (lf 34424350952) (lf 17614231330852) (lf 34424350952) (lf 34424350952))) (node (node (lf 40184453) (lf 7188076613873680) (lf 40184453) (lf 40184453)) (node (lf 16930540709030) (lf 7191378906877996) (lf 16930540709030) (lf 16930540709030)) (node (lf 113357) (lf 7330599735944200) (lf 113357) (lf 113357)) (node (lf 197927) (lf 8175029235770410) (lf 197927) (lf 197927))) (node (node (lf 22051) (lf 7472850127589392) (lf 22051) (lf 22051)) (node (lf 7473132551373956) (lf 17478134069294) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61198025) (lf 27938283532) (lf 61198025) (lf 61198025)) (node (lf 201065) (lf 17624968783920) (lf 201065) (lf 201065)))) (node (node (node (lf 3936775) (lf 21918971934) (lf 3936775) (lf 3936775)) (node (lf 14645746219) (lf 8458288505067544) (lf 14645746219) (lf 14645746219)) (node (lf 13040393745) (lf 29966229512) (lf 13040393745) (lf 13040393745)) (node (lf 15195218481) (lf 16237689069588) (lf 15195218481) (lf 15195218481))) (node (node (lf 27821153927) (lf 26894700602) (lf 27821153927) (lf 27821153927)) (node (lf 10699422554935312) (lf 6133923054114856) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 102039) (lf 9776422983688) (lf 102039) (lf 102039)) (node (lf 6849983639570143292) (lf 8316453114640420) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 41758343) (lf 10877029858320) (lf 41758343) (lf 41758343)) (node (lf 96829) (lf 14179330202668) (lf 96829) (lf 96829)) (node (lf 124645) (lf 8317823746088968) (lf 124645) (lf 124645)) (node (lf 219445) (lf 8317003675764778) (lf 219445) (lf 219445))) (node (node (lf 85543) (lf 16512031178768) (lf 85543) (lf 85543)) (node (lf 5912387943877872648) (lf 8951423500331062) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62773995) (lf 27938287628) (lf 62773995) (lf 62773995)) (node (lf 213919) (lf 8317829383233586) (lf 213919) (lf 213919)))) (node (node (node (lf 4758337232222555140) (lf 13424770706476) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 25278370980) (lf 11566093717534) (lf 25278370980) (lf 25278370980)) (node (lf 28105872017) (lf 16385203297294) (lf 28105872017) (lf 28105872017)) (node (lf 16593399697616) (lf 7331838297147412) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 6581132813) (lf 14595952257100) (lf 6581132813) (lf 6581132813)) (node (lf 30702131) (lf 7473128226723880) (lf 30702131) (lf 30702131)) (node (lf 47691) (lf 7328538151626760) (lf 47691) (lf 47691)) (node (lf 9024756338244798) (lf 15965226033190) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 29031214216) (lf 11839092578320) (lf 29031214216) (lf 29031214216)) (node (lf 17062190623) (lf 7471617203530798) (lf 17062190623) (lf 17062190623)) (node (lf 27576901) (lf 16237689055244) (lf 27576901) (lf 27576901)) (node (lf 209221) (lf 17616110380080) (lf 209221) (lf 209221))) (node (node (lf 14103629349) (lf 10878110940184) (lf 14103629349) (lf 14103629349)) (node (lf 28089931) (lf 32241664058) (lf 28089931) (lf 28089931)) (node (lf 6561189211801688108) (lf 8313701382760462) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 11839088903696) (lf 8316593774820412) (lf 11839088903696) (lf 11839088903696)))) (node (node (node (lf 27022140041) (lf 26217609260) (lf 27022140041) (lf 27022140041)) (node (lf 8468059687) (lf 7471065300229150) (lf 8468059687) (lf 8468059687)) (node (lf 109141) (lf 16246159497252) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 11704337454116) (lf 33353271) (lf 33353271))) (node (node (lf 28089589385) (lf 32263430240) (lf 28089589385) (lf 28089589385)) (node (lf 10844766130430996) (lf 7049404466883628) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 108235) (lf 7329775102217224) (lf 108235) (lf 108235)) (node (lf 207763) (lf 8386959566732326) (lf 207763) (lf 207763))) (node (node (lf 81439) (lf 12526287350800) (lf 81439) (lf 81439)) (node (lf 131262) (lf 7262022797924398) (lf 131262) (lf 131262)) (node (lf 62771943) (lf 12941557517324) (lf 62771943) (lf 62771943)) (node (lf 210263) (lf 16243326221360) (lf 210263) (lf 210263))) (node (node (lf 14107824649) (lf 11840183621656) (lf 14107824649) (lf 14107824649)) (node (lf 31864494795) (lf 17481623715912) (lf 31864494795) (lf 31864494795)) (node (lf 15195741743) (lf 16374323240974) (lf 15195741743) (lf 15195741743)) (node (lf 13421544225816) (lf 8390129521055848) (lf 13421544225816) (lf 13421544225816)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13423691717656) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31317117577) (lf 7189589516114968) (lf 31317117577) (lf 31317117577)) (node (lf 16247379040970) (lf 14595934693452) (lf 16247379040970) (lf 16247379040970)) (node (lf 32409245359) (lf 8386818906552334) (lf 32409245359) (lf 32409245359))) (node (node (lf 7048439726935172) (lf 23396643886) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14910510607) (lf 7471615056047134) (lf 14910510607) (lf 14910510607)) (node (lf 32940337861) (lf 29974097958) (lf 32940337861) (lf 32940337861)) (node (lf 66973427) (lf 8596691142857764) (lf 66973427) (lf 66973427))) (node (node (lf 27955371144) (lf 32263436400) (lf 27955371144) (lf 27955371144)) (node (lf 8470687271) (lf 8456779360922668) (lf 8470687271) (lf 8470687271)) (node (lf 128667) (lf 11700579357704) (lf 128667) (lf 128667)) (node (lf 198925) (lf 12942094393386) (lf 198925) (lf 198925))) (node (node (lf 15277104901262) (lf 8456775602826256) (lf 15277104901262) (lf 15277104901262)) (node (lf 102083) (lf 8458428896812078) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 12942094390284) (lf 60657319) (lf 60657319)) (node (lf 217435) (lf 16245742149680) (lf 217435) (lf 217435)))) (node (node (node (lf 68101) (lf 13423693290526) (lf 68101) (lf 68101)) (node (lf 16103487915146) (lf 20426290200) (lf 16103487915146) (lf 16103487915146)) (node (lf 8389164252630158) (lf 28486713428) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953285932850350) (lf 6907839122527252) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 6316368399) (lf 26220196918) (lf 6316368399) (lf 6316368399)) (node (lf 16378768215182) (lf 14040012199966) (lf 16378768215182) (lf 16378768215182)) (node (lf 6165082517612825622) (lf 28369254456) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128635) (lf 7330603494040612) (lf 128635) (lf 128635))) (node (node (lf 8139287) (lf 10464720334864) (lf 8139287) (lf 8139287)) (node (lf 14970393) (lf 13767013339180) (lf 14970393) (lf 14970393)) (node (lf 48671) (lf 14311925772296) (lf 48671) (lf 48671)) (node (lf 197931) (lf 16240641863722) (lf 197931) (lf 197931))) (node (node (lf 91811) (lf 14038125811728) (lf 91811) (lf 91811)) (node (lf 20746823) (lf 17479207777334) (lf 20746823) (lf 20746823)) (node (lf 61196969) (lf 34393317388) (lf 61196969) (lf 61196969)) (node (lf 211313) (lf 16791473516594) (lf 211313) (lf 211313)))) (node (node (node (lf 52236935) (lf 11979780283432) (lf 52236935) (lf 52236935)) (node (lf 8200149517) (lf 8458838260885528) (lf 8200149517) (lf 8200149517)) (node (lf 15192072781) (lf 29969360908) (lf 15192072781) (lf 15192072781)) (node (lf 6633810031209914416) (lf 6626913899537428) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 27824823947) (lf 32255041594) (lf 27824823947) (lf 27824823947)) (node (lf 32662972051) (lf 7259822969346088) (lf 32662972051) (lf 32662972051)) (node (lf 23374409) (lf 18268297224) (lf 23374409) (lf 23374409)) (node (lf 130687) (lf 8601226628356132) (lf 130687) (lf 130687))) (node (node (lf 6564361) (lf 6415119933788176) (lf 6564361) (lf 6564361)) (node (lf 96941) (lf 8951422158153772) (lf 96941) (lf 96941)) (node (lf 118467) (lf 19073604620) (lf 118467) (lf 118467)) (node (lf 217399) (lf 8601364872617002) (lf 217399) (lf 217399))) (node (node (lf 23532490375) (lf 17474107537424) (lf 23532490375) (lf 23532490375)) (node (lf 29178038921) (lf 8953347645694006) (lf 29178038921) (lf 29178038921)) (node (lf 62772939) (lf 16243057784844) (lf 62772939) (lf 62772939)) (node (lf 211867) (lf 9023440975616050) (lf 211867) (lf 211867)))) (node (node (node (lf 27015844487) (lf 14041901471788) (lf 27015844487) (lf 27015844487)) (node (lf 31724755620) (lf 11840971626526) (lf 31724755620) (lf 31724755620)) (node (lf 32401363601) (lf 14522669618212) (lf 32401363601) (lf 32401363601)) (node (lf 65923827) (lf 8601224480872468) (lf 65923827) (lf 65923827))) (node (node (lf 10884489743) (lf 17482178690124) (lf 10884489743) (lf 10884489743)) (node (lf 16019989) (lf 8953345766645800) (lf 16019989) (lf 16019989)) (node (lf 38427) (lf 11288260397064) (lf 38427) (lf 38427)) (node (lf 17347443297) (lf 6697285060158502) (lf 17347443297) (lf 17347443297))) (node (node (lf 79507) (lf 11839102539792) (lf 79507) (lf 79507)) (node (lf 66944687) (lf 14042147091502) (lf 66944687) (lf 66944687)) (node (lf 61196997) (lf 22024308748) (lf 61196997) (lf 61196997)) (node (lf 212301) (lf 31165804592) (lf 212301) (lf 212301))) (node (node (lf 14107824679) (lf 11565305712664) (lf 14107824679) (lf 14107824679)) (node (lf 61710027) (lf 34124396602) (lf 61710027) (lf 61710027)) (node (lf 32408705709) (lf 8314800894396430) (lf 32408705709) (lf 32408705709)) (node (lf 13424763366416) (lf 8390123615475772) (lf 13424763366416) (lf 13424763366416))))) (node (node (node (node (lf 83589) (lf 13770107686936) (lf 83589) (lf 83589)) (node (lf 31182899336) (lf 11977622576152) (lf 31182899336) (lf 31182899336)) (node (lf 10892383815) (lf 16520084242508) (lf 10892383815) (lf 10892383815)) (node (lf 34288819887) (lf 5992633124538388) (lf 34288819887) (lf 34288819887))) (node (node (lf 3938827) (lf 14179608861742) (lf 3938827) (lf 3938827)) (node (lf 25681548967) (lf 8949358694788126) (lf 25681548967) (lf 25681548967)) (node (lf 8600134121530564) (lf 15352405205034) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 67497717) (lf 12941289087012) (lf 67497717) (lf 67497717))) (node (node (lf 47001235) (lf 5569595485728784) (lf 47001235) (lf 47001235)) (node (lf 5588619561984091158) (lf 14041878656044) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25475661) (lf 18268315656) (lf 25475661) (lf 25475661)) (node (lf 218393) (lf 16790399770666) (lf 218393) (lf 218393))) (node (node (lf 7824008685366414) (lf 14587878470672) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5840188786643076100) (lf 14591915501614) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15194165801) (lf 16790399767564) (lf 15194165801) (lf 15194165801)) (node (lf 213345) (lf 16248963387440) (lf 213345) (lf 213345)))) (node (node (node (lf 39129733) (lf 13770109259806) (lf 39129733) (lf 39129733)) (node (lf 8200149547) (lf 7261744967225368) (lf 8200149547) (lf 8200149547)) (node (lf 13040393805) (lf 17483234342996) (lf 13040393805) (lf 13040393805)) (node (lf 15195757105) (lf 8596688995374100) (lf 15195757105) (lf 15195757105))) (node (node (lf 4865508142411944966) (lf 26220216374) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589012497) (lf 8951420279105566) (lf 6589012497) (lf 6589012497)) (node (lf 126681) (lf 31197024312) (lf 126681) (lf 126681)) (node (lf 66975475) (lf 12941289091108) (lf 66975475) (lf 66975475))) (node (node (lf 14429703) (lf 6132957760207888) (lf 14429703) (lf 14429703)) (node (lf 8202774059) (lf 14041883908140) (lf 8202774059) (lf 8202774059)) (node (lf 33866329) (lf 17610473238536) (lf 33866329) (lf 33866329)) (node (lf 220463) (lf 6697972791801898) (lf 220463) (lf 220463))) (node (node (lf 23264053893) (lf 14175564766224) (lf 23264053893) (lf 23264053893)) (node (lf 54365831) (lf 8458292531599414) (lf 54365831) (lf 54365831)) (node (lf 32407655081) (lf 14317562913804) (lf 32407655081) (lf 32407655081)) (node (lf 219505) (lf 8316454993688626) (lf 219505) (lf 219505)))) (node (node (node (lf 52252295) (lf 22591356968) (lf 52252295) (lf 52252295)) (node (lf 14645746213) (lf 20433649688) (lf 14645746213) (lf 14645746213)) (node (lf 13040390673) (lf 55336972) (lf 13040390673) (lf 13040390673)) (node (lf 32409246417) (lf 9019451219403796) (lf 32409246417) (lf 32409246417))) (node (node (lf 6132957785691270) (lf 34142485562) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32527697042) (lf 11842331105320) (lf 32527697042) (lf 32527697042)) (node (lf 23368217) (lf 5991119685426184) (lf 23368217) (lf 23368217)) (node (lf 6886012573489609790) (lf 6274522836128806) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 5047131659050690568) (lf 7470651104317456) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062196791) (lf 16515792429100) (lf 17062196791) (lf 17062196791)) (node (lf 120483) (lf 11289867855884) (lf 120483) (lf 120483)) (node (lf 212283) (lf 13080607614000) (lf 212283) (lf 212283))) (node (node (lf 8104385361822854) (lf 6414433812757528) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 7614145052117128) (lf 27405621306) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8812479994762410) (lf 16245742149644) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 219519) (lf 17617452562488) (lf 219519) (lf 219519)))) (node (node (node (lf 20573393541) (lf 14591657289772) (lf 20573393541) (lf 20573393541)) (node (lf 6589011471) (lf 7470927861274654) (lf 6589011471) (lf 6589011471)) (node (lf 16520780026000) (lf 14523743364132) (lf 16520780026000) (lf 16520780026000)) (node (lf 125557) (lf 11429459545124) (lf 125557) (lf 125557))) (node (node (lf 12853773) (lf 28505325652) (lf 12853773) (lf 12853773)) (node (lf 30700053) (lf 7259960945171500) (lf 30700053) (lf 30700053)) (node (lf 113363) (lf 8174062599686152) (lf 113363) (lf 113363)) (node (lf 131839) (lf 13078997004326) (lf 131839) (lf 131839))) (node (node (lf 49624725) (lf 6415532250651664) (lf 49624725) (lf 49624725)) (node (lf 34275679903) (lf 16516057691182) (lf 34275679903) (lf 34275679903)) (node (lf 62245541) (lf 13078728558604) (lf 62245541) (lf 62245541)) (node (lf 216399) (lf 34393321520) (lf 216399) (lf 216399))) (node (node (lf 14105727525) (lf 11840166320152) (lf 14105727525) (lf 14105727525)) (node (lf 10891859525) (lf 8458294947518536) (lf 10891859525) (lf 10891859525)) (node (lf 8460567284127916) (lf 8385307078052878) (lf 8460567284127916) (lf 8460567284127916)) (node (lf 14594739316752) (lf 9023580025183294) (lf 14594739316752) (lf 14594739316752))))) (node (node (node (node (lf 83591) (lf 26212352024) (lf 83591) (lf 83591)) (node (lf 5372023466279846922) (lf 7471614250740760) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 6020685853485732878) (lf 17482160601164) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291535) (lf 6625951826855956) (lf 34288291535) (lf 34288291535))) (node (node (lf 44899979) (lf 23396663342) (lf 44899979) (lf 44899979)) (node (lf 32128196267) (lf 16513910207518) (lf 32128196267) (lf 32128196267)) (node (lf 45651) (lf 31197024304) (lf 45651) (lf 45651)) (node (lf 67496665) (lf 16239836553252) (lf 67496665) (lf 67496665))) (node (node (lf 40184467) (lf 6414020422152208) (lf 40184467) (lf 40184467)) (node (lf 25683644055) (lf 16515789255724) (lf 25683644055) (lf 25683644055)) (node (lf 32815693) (lf 15961199501320) (lf 32815693) (lf 32815693)) (node (lf 217375) (lf 6697285597029418) (lf 217375) (lf 217375))) (node (node (lf 25440785) (lf 17474107503632) (lf 25440785) (lf 25440785)) (node (lf 30791801541) (lf 17478134054958) (lf 30791801541) (lf 30791801541)) (node (lf 12674084652486696) (lf 25248686092) (lf 12674084652486696) (lf 12674084652486696)) (node (lf 220075) (lf 16799258171440) (lf 220075) (lf 220075)))) (node (node (node (lf 51718789) (lf 26213924894) (lf 51718789) (lf 51718789)) (node (lf 6051088909) (lf 13764328984600) (lf 6051088909) (lf 6051088909)) (node (lf 15187877449) (lf 17486992439408) (lf 15187877449) (lf 15187877449)) (node (lf 15195230801) (lf 13488899514388) (lf 15195230801) (lf 15195230801))) (node (node (lf 27821153931) (lf 26220230710) (lf 27821153931) (lf 27821153931)) (node (lf 15179472401) (lf 16513913380894) (lf 15179472401) (lf 15179472401)) (node (lf 126687) (lf 16246171031632) (lf 126687) (lf 126687)) (node (lf 17346910781) (lf 16239836557348) (lf 17346910781) (lf 17346910781))) (node (node (lf 48050839) (lf 7188488930737168) (lf 48050839) (lf 48050839)) (node (lf 5660817894048293930) (lf 7473266202549292) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 6381115388755739682) (lf 9020274242518024) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 211253) (lf 8316591358901290) (lf 211253) (lf 211253))) (node (node (lf 8033879178167428) (lf 8458837187143696) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 14112033289) (lf 14180672379958) (lf 14112033289) (lf 14112033289)) (node (lf 29153899) (lf 17616110380044) (lf 29153899) (lf 29153899)) (node (lf 201607) (lf 8386961177345074) (lf 201607) (lf 201607)))) (node (node (node (lf 9808650761) (lf 11980317154348) (lf 9808650761) (lf 9808650761)) (node (lf 31855040165) (lf 17475181279256) (lf 31855040165) (lf 31855040165)) (node (lf 32401366733) (lf 28357189646) (lf 32401366733) (lf 32401366733)) (node (lf 34557254353) (lf 16787446984724) (lf 34557254353) (lf 34557254353))) (node (node (lf 74257) (lf 16519569137736) (lf 74257) (lf 74257)) (node (lf 30700083) (lf 11979770059816) (lf 30700083) (lf 30700083)) (node (lf 111305) (lf 5780425768183816) (lf 111305) (lf 111305)) (node (lf 34560925375) (lf 22294847526) (lf 34560925375) (lf 34560925375))) (node (node (lf 14863981684872) (lf 8948394743058448) (lf 14863981684872) (lf 14863981684872)) (node (lf 8470158879) (lf 7049404735319086) (lf 8470158879) (lf 8470158879)) (node (lf 8530729332999330) (lf 19878914060) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 209815) (lf 16241715602480) (lf 209815) (lf 209815))) (node (node (lf 6587436581) (lf 7469964983286808) (lf 6587436581) (lf 6587436581)) (node (lf 8177645701662856) (lf 27674057786) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16806894125) (lf 16799258171404) (lf 16806894125) (lf 16806894125)) (node (lf 13420736819216) (lf 16799258171448) (lf 13420736819216) (lf 13420736819216)))) (node (node (node (lf 27017941637) (lf 16515802652716) (lf 27017941637) (lf 27017941637)) (node (lf 14911036967) (lf 8948671500015646) (lf 14911036967) (lf 14911036967)) (node (lf 108227) (lf 14527769911332) (lf 108227) (lf 108227)) (node (lf 32946899156) (lf 9018628733160484) (lf 32946899156) (lf 32946899156))) (node (node (lf 21242377) (lf 28505339988) (lf 21242377) (lf 21242377)) (node (lf 30689813) (lf 11980306930732) (lf 30689813) (lf 30689813)) (node (lf 114379) (lf 11425699351560) (lf 114379) (lf 114379)) (node (lf 201607) (lf 16789862903846) (lf 201607) (lf 201607))) (node (node (lf 29577262228) (lf 8456225847008272) (lf 29577262228) (lf 29577262228)) (node (lf 67206332) (lf 7261747920015406) (lf 67206332) (lf 67206332)) (node (lf 29151847) (lf 16789594458124) (lf 29151847) (lf 29151847)) (node (lf 214357) (lf 16243057784880) (lf 214357) (lf 214357))) (node (node (lf 7663276553) (lf 7470927055968280) (lf 7663276553) (lf 7663276553)) (node (lf 14651005453) (lf 8458844703336520) (lf 14651005453) (lf 14651005453)) (node (lf 122479) (lf 12938336296974) (lf 122479) (lf 122479)) (node (lf 26210269200) (lf 8390126299830352) (lf 26210269200) (lf 26210269200))))) (node (node (node (node (lf 99979) (lf 26212366360) (lf 99979) (lf 99979)) (node (lf 31587128971) (lf 8949357889481752) (lf 31587128971) (lf 31587128971)) (node (lf 32132402831) (lf 27681407054) (lf 32132402831) (lf 32132402831)) (node (lf 8953355324476590) (lf 9018489146722324) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 13904191757451) (lf 26218133550) (lf 13904191757451) (lf 13904191757451)) (node (lf 32123997839) (lf 13765134290974) (lf 32123997839) (lf 32123997839)) (node (lf 61011) (lf 15352407302194) (lf 61011) (lf 61011)) (node (lf 34424350936) (lf 12254093272100) (lf 34424350936) (lf 34424350936))) (node (node (lf 55915157) (lf 7258445358575632) (lf 55915157) (lf 55915157)) (node (lf 16930540709014) (lf 7261747651579948) (lf 16930540709014) (lf 16930540709014)) (node (lf 114271) (lf 8315762161771528) (lf 114271) (lf 114271)) (node (lf 200999) (lf 8315766725174314) (lf 200999) (lf 200999))) (node (node (lf 26147) (lf 13763247902736) (lf 26147) (lf 26147)) (node (lf 8036082504795268) (lf 14043220833334) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197993) (lf 31165800460) (lf 61197993) (lf 61197993)) (node (lf 207209) (lf 12943168139314) (lf 207209) (lf 207209)))) (node (node (node (lf 10231303) (lf 26213939230) (lf 10231303) (lf 10231303)) (node (lf 14641550861) (lf 14039206893592) (lf 14641550861) (lf 14641550861)) (node (lf 15187877393) (lf 15348369744904) (lf 15187877393) (lf 15187877393)) (node (lf 15194169905) (lf 16375128547348) (lf 15194169905) (lf 15194169905))) (node (node (lf 23529857679) (lf 27431573562) (lf 23529857679) (lf 23529857679)) (node (lf 10703752285149224) (lf 6415398032922664) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 126615) (lf 10188741416968) (lf 126615) (lf 126615)) (node (lf 6849983639570135100) (lf 8597928093448228) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 48053911) (lf 8455126335372304) (lf 48053911) (lf 48053911)) (node (lf 16021037) (lf 8951009841290284) (lf 16021037) (lf 16021037)) (node (lf 117443) (lf 8388192490790920) (lf 117443) (lf 117443)) (node (lf 220469) (lf 8388197054193706) (lf 220469) (lf 220469))) (node (node (lf 7394316839) (lf 19359907856) (lf 7394316839) (lf 7394316839)) (node (lf 5912387943877871624) (lf 16517131452470) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65919723) (lf 31703724044) (lf 65919723) (lf 65919723)) (node (lf 215421) (lf 8388198127935538) (lf 215421) (lf 215421)))) (node (node (node (lf 4758337233298133510) (lf 23128208428) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 16243074880676) (lf 11566103679006) (lf 16243074880676) (lf 16243074880676)) (node (lf 32401366673) (lf 14522665423892) (lf 32401366673) (lf 32401366673)) (node (lf 17624595028176) (lf 8317000722974740) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 4464137) (lf 14595960645708) (lf 4464137) (lf 4464137)) (node (lf 13388309) (lf 16515252404264) (lf 13388309) (lf 13388309)) (node (lf 63069) (lf 8313700577454088) (lf 63069) (lf 63069)) (node (lf 9024755801373886) (lf 16240104988710) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 29031213192) (lf 7048713514014736) (lf 29031213192) (lf 29031213192)) (node (lf 50163375) (lf 12530323844142) (lf 50163375) (lf 50163375)) (node (lf 30726757) (lf 16787446966284) (lf 30726757) (lf 30726757)) (node (lf 211273) (lf 25248690224) (lf 211273) (lf 211273))) (node (node (lf 7663276583) (lf 8947708622027800) (lf 7663276583) (lf 7663276583)) (node (lf 20747787) (lf 32555066) (lf 20747787) (lf 20747787)) (node (lf 32408721101) (lf 8384070127462414) (lf 32408721101) (lf 32408721101)) (node (lf 11841665259536) (lf 8386962519522364) (lf 11841665259536) (lf 11841665259536)))) (node (node (node (lf 27022144137) (lf 17477875334188) (lf 27022144137) (lf 27022144137)) (node (lf 6319525391) (lf 11978420542494) (lf 6319525391) (lf 6319525391)) (node (lf 15725791765) (lf 16247770109988) (lf 15725791765) (lf 15725791765)) (node (lf 126707) (lf 6626366291203108) (lf 126707) (lf 126707))) (node (node (lf 38083720) (lf 42793056) (lf 38083720) (lf 38083720)) (node (lf 10844766130423828) (lf 7190141956287532) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 128723) (lf 8174200038640648) (lf 128723) (lf 128723)) (node (lf 222127) (lf 9020278269049894) (lf 222127) (lf 222127))) (node (node (lf 16530959) (lf 7190138198191120) (lf 16530959) (lf 16530959)) (node (lf 131260) (lf 7473129032030254) (lf 131260) (lf 131260)) (node (lf 61197991) (lf 16240104983564) (lf 61197991) (lf 61197991)) (node (lf 214359) (lf 16793084132400) (lf 214359) (lf 214359))) (node (node (lf 5334235587691431944) (lf 8948670694709272) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 31867642573) (lf 17481623730248) (lf 31867642573) (lf 31867642573)) (node (lf 17074789935) (lf 8386131711779854) (lf 17074789935) (lf 17074789935)) (node (lf 13422886408216) (lf 9023998516062316) (lf 13422886408216) (lf 13422886408216)))))) (node (node (node (node (node (lf 69253) (lf 13424765463576) (lf 69253) (lf 69253)) (node (lf 22726396040) (lf 7471064494922776) (lf 22726396040) (lf 22726396040)) (node (lf 16247378252996) (lf 8458845240207436) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288819943) (lf 8386956345506830) (lf 34288819943) (lf 34288819943))) (node (node (lf 7048439728771718) (lf 26218099758) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14910508559) (lf 12528176360478) (lf 14910508559) (lf 14910508559)) (node (lf 32940337813) (lf 29975142442) (lf 32940337813) (lf 32940337813)) (node (lf 64874167) (lf 9018903611069476) (lf 64874167) (lf 64874167))) (node (node (lf 54600328) (lf 17487010528368) (lf 54600328) (lf 54600328)) (node (lf 8470160935) (lf 12530062748716) (lf 8470160935) (lf 8470160935)) (node (lf 8811378329097370) (lf 6696731277808648) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199949) (lf 13079533871146) (lf 199949) (lf 199949))) (node (node (lf 15281266963606) (lf 12526304652304) (lf 15281266963606) (lf 15281266963606)) (node (lf 104131) (lf 14179598638126) (lf 104131) (lf 104131)) (node (lf 119401) (lf 13079533868044) (lf 119401) (lf 119401)) (node (lf 218459) (lf 16383181627440) (lf 218459) (lf 218459)))) (node (node (node (lf 3412485) (lf 12528863702046) (lf 3412485) (lf 3412485)) (node (lf 16103756350602) (lf 16513104901144) (lf 16103756350602) (lf 16103756350602)) (node (lf 8389164117101710) (lf 17483234328660) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 123505) (lf 8174476527162388) (lf 123505) (lf 123505))) (node (node (lf 10611335695) (lf 14044993460278) (lf 10611335695) (lf 10611335695)) (node (lf 16380782793870) (lf 14589760677918) (lf 16380782793870) (lf 16380782793870)) (node (lf 111315) (lf 29979867192) (lf 111315) (lf 111315)) (node (lf 33356411) (lf 8315765919867940) (lf 33356411) (lf 33356411))) (node (node (lf 14430743) (lf 8947295231422480) (lf 14430743) (lf 14430743)) (node (lf 7664849433) (lf 8950597524426796) (lf 7664849433) (lf 7664849433)) (node (lf 114383) (lf 15961199505416) (lf 114383) (lf 114383)) (node (lf 199979) (lf 16378081341482) (lf 199979) (lf 199979))) (node (node (lf 84517) (lf 8458287431325712) (lf 84517) (lf 84517)) (node (lf 54366919) (lf 8458017653690422) (lf 54366919) (lf 54366919)) (node (lf 31332864681) (lf 23905461260) (lf 31332864681) (lf 31332864681)) (node (lf 213361) (lf 17616110383154) (lf 213361) (lf 213361)))) (node (node (node (lf 43851399) (lf 13423695911976) (lf 43851399) (lf 43851399)) (node (lf 14645748269) (lf 14588962711576) (lf 14645748269) (lf 14645748269)) (node (lf 13040392721) (lf 28362950668) (lf 13040392721) (lf 13040392721)) (node (lf 6633810031208865840) (lf 7330601346556948) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 23529856647) (lf 32263430202) (lf 23529856647) (lf 23529856647)) (node (lf 24474633362) (lf 7470929203451944) (lf 24474633362) (lf 24474633362)) (node (lf 23374361) (lf 12937530972168) (lf 23374361) (lf 23374361)) (node (lf 6886012574028586078) (lf 9023439096567844) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14955029) (lf 11564214669328) (lf 14955029) (lf 14955029)) (node (lf 97855) (lf 16515789275180) (lf 97855) (lf 97855)) (node (lf 118435) (lf 12938336279564) (lf 118435) (lf 118435)) (node (lf 219447) (lf 9023989657692202) (lf 219447) (lf 219447))) (node (node (lf 24606232199) (lf 5921852599843864) (lf 24606232199) (lf 24606232199)) (node (lf 31325522569) (lf 17479207811126) (lf 31325522569) (lf 31325522569)) (node (lf 62772907) (lf 17617452562444) (lf 62772907) (lf 62772907)) (node (lf 213375) (lf 9023990731434034) (lf 213375) (lf 213375)))) (node (node (node (lf 22722974343) (lf 14044990838828) (lf 22722974343) (lf 22722974343)) (node (lf 89647) (lf 7048715393062942) (lf 89647) (lf 89647)) (node (lf 16520780028104) (lf 15347303339044) (lf 16520780028104) (lf 16520780028104)) (node (lf 64349875) (lf 9023436949084180) (lf 64349875) (lf 64349875))) (node (node (lf 4463113) (lf 14596229081166) (lf 4463113) (lf 4463113)) (node (lf 30702137) (lf 17477328762920) (lf 30702137) (lf 30702137)) (node (lf 63003) (lf 6274106492733448) (lf 63003) (lf 63003)) (node (lf 17347437153) (lf 8315766188303398) (lf 17347437153) (lf 17347437153))) (node (node (lf 79499) (lf 8456088408053776) (lf 79499) (lf 79499)) (node (lf 66944671) (lf 14179586569262) (lf 66944671) (lf 66944671)) (node (lf 61196965) (lf 12254091692044) (lf 61196965) (lf 61196965)) (node (lf 210255) (lf 31703724080) (lf 210255) (lf 210255))) (node (node (lf 14103629321) (lf 8948395816800280) (lf 14103629321) (lf 14103629321)) (node (lf 54367883) (lf 7262026287585352) (lf 54367883) (lf 54367883)) (node (lf 31869737645) (lf 8596275873204238) (lf 31869737645) (lf 31869737645)) (node (lf 26210235408) (lf 8601229849581628) (lf 26210235408) (lf 26210235408))))) (node (node (node (node (lf 99973) (lf 14044985595928) (lf 99973) (lf 99973)) (node (lf 87595) (lf 8948808133663768) (lf 87595) (lf 87595)) (node (lf 10892381711) (lf 27412971596) (lf 10892381711) (lf 10892381711)) (node (lf 32409231023) (lf 11289871009812) (lf 32409231023) (lf 32409231023))) (node (node (lf 11278859) (lf 14182430317614) (lf 11278859) (lf 11278859)) (node (lf 23533014671) (lf 14039999607838) (lf 23533014671) (lf 23533014671)) (node (lf 7755433910044820) (lf 17622161227818) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64875241) (lf 13078728564772) (lf 64875241) (lf 64875241))) (node (node (lf 47003283) (lf 5921439209238544) (lf 47003283) (lf 47003283)) (node (lf 5588619561984085014) (lf 14179318133804) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32817757) (lf 12937530990600) (lf 32817757) (lf 32817757)) (node (lf 220441) (lf 17615036637226) (lf 220441) (lf 220441))) (node (node (lf 8139281) (lf 19352548368) (lf 8139281) (lf 8139281)) (node (lf 28642218693) (lf 8951422426589230) (lf 28642218693) (lf 28642218693)) (node (lf 12674084653025320) (lf 17615036634124) (lf 12674084653025320) (lf 12674084653025320)) (node (lf 215393) (lf 16386402865200) (lf 215393) (lf 215393)))) (node (node (node (lf 43324037) (lf 14044987168798) (lf 43324037) (lf 43324037)) (node (lf 6588487181) (lf 7472851201331224) (lf 6588487181) (lf 6588487181)) (node (lf 15187877453) (lf 32244818016) (lf 15187877453) (lf 15187877453)) (node (lf 15195755089) (lf 9018901463585812) (lf 15195755089) (lf 15195755089))) (node (node (lf 4866635141830415366) (lf 16517144830006) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 15179472429) (lf 16513910226974) (lf 15179472429) (lf 15179472429)) (node (lf 111255) (lf 31730751544) (lf 111255) (lf 111255)) (node (lf 66975467) (lf 13078728568868) (lf 66975467) (lf 66975467))) (node (node (lf 40185491) (lf 6414432739015696) (lf 40185491) (lf 40185491)) (node (lf 8471209515) (lf 8458291189422124) (lf 8471209515) (lf 8471209515)) (node (lf 33866321) (lf 7331286930716680) (lf 33866321) (lf 33866321)) (node (lf 198961) (lf 8316453919946794) (lf 198961) (lf 198961))) (node (node (lf 30781297317) (lf 8458424870280208) (lf 30781297317) (lf 30781297317)) (node (lf 8106588688450694) (lf 14043233425462) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61182633) (lf 15966836646924) (lf 61182633) (lf 61182633)) (node (lf 203659) (lf 8597929972496434) (lf 203659) (lf 203659)))) (node (node (node (lf 70153) (lf 26216546344) (lf 70153) (lf 70153)) (node (lf 14641547789) (lf 17475181264920) (lf 14641547789) (lf 14641547789)) (node (lf 15187874321) (lf 58482700) (lf 15187874321) (lf 15187874321)) (node (lf 32409244369) (lf 12939141607444) (lf 32409244369) (lf 32409244369))) (node (node (lf 7258857692533894) (lf 14045667956808) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16020019) (lf 8948672842192936) (lf 16020019) (lf 16020019)) (node (lf 56994505) (lf 9776431897608) (lf 56994505) (lf 56994505)) (node (lf 6885977045520137278) (lf 6626366559638566) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 20574972553) (lf 11564224630800) (lf 20574972553) (lf 20574972553)) (node (lf 8471207455) (lf 8953346303516716) (lf 8471207455) (lf 8471207455)) (node (lf 124611) (lf 11702186289164) (lf 124611) (lf 124611)) (node (lf 215355) (lf 13492926047280) (lf 215355) (lf 215355))) (node (node (lf 8104935117636742) (lf 10878093638680) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8177095005538440) (lf 16520084232250) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 121453) (lf 16248963387404) (lf 121453) (lf 121453)) (node (lf 221567) (lf 16243326221368) (lf 221567) (lf 221567)))) (node (node (node (lf 22720877189) (lf 14594746656812) (lf 22720877189) (lf 22720877189)) (node (lf 14911036971) (lf 11840981587998) (lf 14911036971) (lf 14911036971)) (node (lf 16520779501712) (lf 15348377084964) (lf 16520779501712) (lf 16520779501712)) (node (lf 32827989) (lf 7329778860313636) (lf 32827989) (lf 32827989))) (node (node (lf 21242381) (lf 16521171361876) (lf 21242381) (lf 21242381)) (node (lf 16009749) (lf 7471067179277356) (lf 16009749) (lf 16009749)) (node (lf 113355) (lf 8314800089090056) (lf 113355) (lf 113355)) (node (lf 67501809) (lf 14315952304166) (lf 67501809) (lf 67501809))) (node (node (lf 58030741) (lf 11976531532816) (lf 58030741) (lf 58030741)) (node (lf 17480430476446) (lf 23386420270) (lf 17480430476446) (lf 17480430476446)) (node (lf 64342725) (lf 14315683858444) (lf 64342725) (lf 64342725)) (node (lf 221519) (lf 13081949796400) (lf 221519) (lf 221519))) (node (node (lf 7661177353) (lf 7048714587756568) (lf 7661177353) (lf 7661177353)) (node (lf 14649955909) (lf 7473269960645704) (lf 14649955909) (lf 14649955909)) (node (lf 16524545464492) (lf 6626363338413070) (lf 16524545464492) (lf 16524545464492)) (node (lf 21915287568) (lf 8317831799152708) (lf 21915287568) (lf 21915287568))))) (node (node (node (node (lf 99975) (lf 16514591809560) (lf 99975) (lf 99975)) (node (lf 5372024290913567754) (lf 12527371054104) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 6020685853485730830) (lf 8458845508642894) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288291503) (lf 7329639273875476) (lf 34288291503) (lf 34288291503))) (node (node (lf 53288587) (lf 26218119214) (lf 53288587) (lf 53288587)) (node (lf 32123999887) (lf 21238936606) (lf 32123999887) (lf 32123999887)) (node (lf 45639) (lf 34418262064) (lf 45639) (lf 45639)) (node (lf 64344793) (lf 16377276031012) (lf 64344793) (lf 64344793))) (node (node (lf 28628560531) (lf 10464703033360) (lf 28628560531) (lf 28628560531)) (node (lf 33201942183) (lf 23117984812) (lf 33201942183) (lf 33201942183)) (node (lf 58043085) (lf 16236078456840) (lf 58043085) (lf 58043085)) (node (lf 218399) (lf 6908391831135274) (lf 218399) (lf 218399))) (node (node (lf 38662582288) (lf 7191375148781584) (lf 38662582288) (lf 38662582288)) (node (lf 28642216581) (lf 16516060864558) (lf 28642216581) (lf 28642216581)) (node (lf 63296231) (lf 25517645836) (lf 63296231) (lf 63296231)) (node (lf 202083) (lf 17623895038000) (lf 202083) (lf 202083)))) (node (node (node (lf 51726981) (lf 16514593382430) (lf 51726981) (lf 51726981)) (node (lf 14641550885) (lf 7473126079240216) (lf 14641550885) (lf 14641550885)) (node (lf 10892382737) (lf 15344343197704) (lf 10892382737) (lf 10892382737)) (node (lf 15195230769) (lf 14313536380948) (lf 15195230769) (lf 15195230769))) (node (node (lf 21378702983) (lf 17479217511478) (lf 21378702983) (lf 21378702983)) (node (lf 15179471401) (lf 8953344424468510) (lf 15179471401) (lf 15179471401)) (node (lf 114327) (lf 16385220598864) (lf 114327) (lf 114327)) (node (lf 16807942717) (lf 16789594468388) (lf 16807942717) (lf 16807942717))) (node (node (lf 41758355) (lf 7258857675439120) (lf 41758355) (lf 41758355)) (node (lf 5660817894048293914) (lf 14179322862636) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 118501) (lf 7331836686534664) (lf 118501) (lf 118501)) (node (lf 212277) (lf 8386960103603242) (lf 212277) (lf 212277))) (node (node (lf 15690632610948) (lf 14587888969744) (lf 15690632610948) (lf 15690632610948)) (node (lf 5912387943877872708) (lf 14592981903414) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28628523) (lf 25248690188) (lf 28628523) (lf 28628523)) (node (lf 211325) (lf 9020279879662642) (lf 211325) (lf 211325)))) (node (node (node (lf 9808654857) (lf 13423696960556) (lf 9808654857) (lf 9808654857)) (node (lf 31859235499) (lf 6063278089326622) (lf 31859235499) (lf 31859235499)) (node (lf 28105874065) (lf 29967802382) (lf 28105874065) (lf 28105874065)) (node (lf 9023792654438608) (lf 17612083851284) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 2285640201) (lf 26894727240) (lf 2285640201) (lf 2285640201)) (node (lf 16016933) (lf 8948810281147432) (lf 16016933) (lf 16016933)) (node (lf 56988313) (lf 5991532002289672) (lf 56988313) (lf 56988313)) (node (lf 9024756340350174) (lf 12941557522470) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 29031214228) (lf 6133919832889360) (lf 29031214228) (lf 29031214228)) (node (lf 17062194735) (lf 7190142224722990) (lf 17062194735) (lf 17062194735)) (node (lf 117349) (lf 13488899500044) (lf 117349) (lf 117349)) (node (lf 222127) (lf 16379155080240) (lf 222127) (lf 222127))) (node (node (lf 7661178405) (lf 10878103600152) (lf 7661178405) (lf 7661178405)) (node (lf 104011) (lf 28479367226) (lf 104011) (lf 104011)) (node (lf 15195216429) (lf 17623895037964) (lf 15195216429) (lf 15195216429)) (node (lf 11222518873104) (lf 17623895038008) (lf 11222518873104) (lf 11222518873104)))) (node (node (node (lf 22722978441) (lf 16518892019756) (lf 22722978441) (lf 22722978441)) (node (lf 8468585999) (lf 7048852832017438) (lf 8468585999) (lf 8468585999)) (node (lf 124627) (lf 15352403632164) (lf 124627) (lf 124627)) (node (lf 126583) (lf 11704335356964) (lf 126583) (lf 126583))) (node (node (lf 10884489737) (lf 17483252431956) (lf 10884489737) (lf 10884489737)) (node (lf 10840917301282836) (lf 8948810818018348) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 128735) (lf 11425701448712) (lf 128735) (lf 128735)) (node (lf 201987) (lf 17614499770406) (lf 201987) (lf 201987))) (node (node (lf 57768090) (lf 11976548834320) (lf 57768090) (lf 57768090)) (node (lf 67206332) (lf 13767274434606) (lf 67206332) (lf 67206332)) (node (lf 27577895) (lf 17614231324684) (lf 27577895) (lf 27577895)) (node (lf 218453) (lf 16380497262640) (lf 218453) (lf 218453))) (node (node (lf 14107828777) (lf 11840176281624) (lf 14107828777) (lf 14107828777)) (node (lf 14649952781) (lf 16519547371592) (lf 14649952781) (lf 14649952781)) (node (lf 17075330639) (lf 14312731074574) (lf 17075330639) (lf 17075330639)) (node (lf 17480957361168) (lf 8601232533936208) (lf 17480957361168) (lf 17480957361168))))) (node (node (node (node (lf 83603) (lf 17480959458328) (lf 83603) (lf 83603)) (node (lf 11980319310986) (lf 13764315345944) (lf 11980319310986) (lf 11980319310986)) (node (lf 8389164252632262) (lf 17482429022286) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8460704723606702) (lf 11702187873300) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 9434636550935556) (lf 17478143769646) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32128196239) (lf 7473126884546590) (lf 32128196239) (lf 32128196239)) (node (lf 60999) (lf 16247773780018) (lf 60999) (lf 60999)) (node (lf 33081643224) (lf 6626916047021092) (lf 33081643224) (lf 33081643224))) (node (node (lf 55913093) (lf 7469551592681488) (lf 55913093) (lf 55913093)) (node (lf 16929599868054) (lf 7472853885685804) (lf 16929599868054) (lf 16929599868054)) (node (lf 49759) (lf 8597237140579336) (lf 49759) (lf 49759)) (node (lf 207143) (lf 8386135469876266) (lf 207143) (lf 207143))) (node (node (lf 84643) (lf 8458012553416720) (lf 84643) (lf 84643)) (node (lf 8036632260609156) (lf 24452822070) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 63296229) (lf 31703719948) (lf 63296229) (lf 63296229)) (node (lf 199021) (lf 13080607617074) (lf 199021) (lf 199021)))) (node (node (node (lf 37556871) (lf 17480961031198) (lf 37556871) (lf 37556871)) (node (lf 8200149541) (lf 8950869717981208) (lf 8200149541) (lf 8200149541)) (node (lf 13040392777) (lf 29966233608) (lf 13040392777) (lf 13040392777)) (node (lf 17343750705) (lf 16787446980628) (lf 17343750705) (lf 17343750705))) (node (node (lf 27824824975) (lf 27700010042) (lf 27824824975) (lf 27824824975)) (node (lf 10703752285147152) (lf 11842313803816) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 8670640303869078) (lf 11288257239048) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6849983639568037948) (lf 8316590553594916) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 48049799) (lf 10877037198352) (lf 48049799) (lf 48049799)) (node (lf 32799291) (lf 14591639726124) (lf 32799291) (lf 32799291)) (node (lf 117411) (lf 8599298724896776) (lf 117411) (lf 117411)) (node (lf 210231) (lf 8600952555753514) (lf 210231) (lf 210231))) (node (node (lf 5298136284355380230) (lf 17474107523088) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 27030030985) (lf 24460181558) (lf 27030030985) (lf 27030030985)) (node (lf 62248651) (lf 32779563020) (lf 62248651) (lf 62248651)) (node (lf 219517) (lf 8599304362041394) (lf 219517) (lf 219517)))) (node (node (node (lf 4758337233298133508) (lf 26217575468) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31720821924) (lf 8948396622106654) (lf 31720821924) (lf 31720821924)) (node (lf 32401365705) (lf 15350788818964) (lf 32401365705) (lf 32401365705)) (node (lf 17624595026128) (lf 8317825356701716) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 6581132809) (lf 27431583820) (lf 6581132809) (lf 6581132809)) (node (lf 30696997) (lf 22581133352) (lf 30696997) (lf 30696997)) (node (lf 47643) (lf 8595175556261896) (lf 47643) (lf 47643)) (node (lf 8989227831901374) (lf 16377544466470) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 79387) (lf 7189451003418640) (lf 79387) (lf 79387)) (node (lf 50163359) (lf 8456779629358126) (lf 50163359) (lf 50163359)) (node (lf 28625477) (lf 17612083832844) (lf 28625477) (lf 28625477)) (node (lf 213321) (lf 25517649968) (lf 213321) (lf 213321))) (node (node (lf 6587436553) (lf 6063277284020248) (lf 6587436553) (lf 6587436553)) (node (lf 54368971) (lf 34124382266) (lf 54368971) (lf 54368971)) (node (lf 31871310509) (lf 11289065703438) (lf 31871310509) (lf 31871310509)) (node (lf 11839094937616) (lf 8598068753628220) (lf 11839094937616) (lf 11839094937616)))) (node (node (node (lf 5921439234722948) (lf 17480964701228) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14910510631) (lf 8456227726056478) (lf 14910510631) (lf 14910510631)) (node (lf 6128983214411523140) (lf 16795915315236) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 130807) (lf 6696735035905060) (lf 130807) (lf 130807))) (node (node (lf 27955371144) (lf 51181664) (lf 27955371144) (lf 27955371144)) (node (lf 93751) (lf 7260510700989484) (lf 93751) (lf 93751)) (node (lf 108187) (lf 9018624975064072) (lf 108187) (lf 108187)) (node (lf 200969) (lf 9023989120821286) (lf 200969) (lf 200969))) (node (node (lf 5155429569463331854) (lf 7260506942893072) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 99907) (lf 14042152343598) (lf 99907) (lf 99907)) (node (lf 64872167) (lf 22829618188) (lf 64872167) (lf 64872167)) (node (lf 218455) (lf 14319978842160) (lf 218455) (lf 218455))) (node (node (lf 22726658697) (lf 6415533324393496) (lf 22726658697) (lf 22726658697)) (node (lf 8318658068976836) (lf 7473270497516620) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6597218146260130862) (lf 14312731078670) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 11841667356696))))) (node (node (node (node (node (lf 71301) (lf 21917365272) (lf 71301) (lf 71301)) (node (lf 31182900388) (lf 11977615236120) (lf 31182900388) (lf 31182900388)) (node (lf 16247379040964) (lf 14595942033484) (lf 16247379040964) (lf 16247379040964)) (node (lf 32409243311) (lf 8317824551395342) (lf 32409243311) (lf 32409243311))) (node (node (lf 7048439728771716) (lf 13767291998254) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5444222897855679502) (lf 8456777481874462) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32941386389) (lf 14523744937002) (lf 32941386389) (lf 32941386389)) (node (lf 66973415) (lf 12254091698212) (lf 66973415) (lf 66973415))) (node (node (lf 40708755) (lf 34134097020) (lf 40708755) (lf 40708755)) (node (lf 5586648824694721558) (lf 8949360573836332) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 113245) (lf 7330049980126216) (lf 113245) (lf 113245)) (node (lf 206093) (lf 13491852304426) (lf 206093) (lf 206093))) (node (node (lf 15281266963598) (lf 8949356815739920) (lf 15281266963598) (lf 15281266963598)) (node (lf 100933) (lf 14591908161582) (lf 100933) (lf 100933)) (node (lf 15194181193) (lf 13491852301324) (lf 15194181193) (lf 15194181193)) (node (lf 207763) (lf 16795500060720) (lf 207763) (lf 207763)))) (node (node (node (lf 18092549) (lf 13424767036446) (lf 18092549) (lf 18092549)) (node (lf 88621) (lf 20433630232) (lf 88621) (lf 88621)) (node (lf 107089) (lf 16521161138260) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 8315214016566292) (lf 15195757161) (lf 15195757161))) (node (node (lf 10615529999) (lf 14182432414774) (lf 10615529999) (lf 10615529999)) (node (lf 16380782791822) (lf 8458839066191902) (lf 16380782791822) (lf 16380782791822)) (node (lf 114393) (lf 29980392504) (lf 114393) (lf 114393)) (node (lf 32831035) (lf 8597240898675748) (lf 32831035) (lf 32831035))) (node (node (lf 14429715) (lf 5921851526102032) (lf 14429715) (lf 14429715)) (node (lf 14963225) (lf 7262022529488940) (lf 14963225) (lf 14963225)) (node (lf 130783) (lf 16236078460936) (lf 130783) (lf 130783)) (node (lf 207147) (lf 16790399774762) (lf 207147) (lf 207147))) (node (node (lf 11817509) (lf 14038133151760) (lf 11817509) (lf 11817509)) (node (lf 60658375) (lf 7473130105772086) (lf 60658375) (lf 60658375)) (node (lf 63296201) (lf 12943168136204) (lf 63296201) (lf 63296201)) (node (lf 216433) (lf 6697973865543730) (lf 216433) (lf 216433)))) (node (node (node (lf 52240007) (lf 12529536101416) (lf 52240007) (lf 52240007)) (node (lf 14642600461) (lf 8951419473799192) (lf 14642600461) (lf 14642600461)) (node (lf 15187876369) (lf 29973563404) (lf 15187876369) (lf 15187876369)) (node (lf 6633810030940430384) (lf 8315763772384276) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 27824823943) (lf 42793018) (lf 27824823943) (lf 27824823943)) (node (lf 32528492194) (lf 11842323765288) (lf 32528492194) (lf 32528492194)) (node (lf 25473609) (lf 14311925749768) (lf 25473609) (lf 25473609)) (node (lf 6886012574028577854) (lf 9023576535522340) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 7656974857) (lf 7189176125509648) (lf 7656974857) (lf 7656974857)) (node (lf 8471211567) (lf 23118004268) (lf 8471211567) (lf 8471211567)) (node (lf 124651) (lf 14312731057164) (lf 124651) (lf 124651)) (node (lf 220471) (lf 23905461296) (lf 220471) (lf 220471))) (node (node (lf 6415535501558918) (lf 6062590089247768) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 31327621769) (lf 17481623703610) (lf 31327621769) (lf 31327621769)) (node (lf 65918635) (lf 14319173532684) (lf 65918635) (lf 65918635)) (node (lf 215423) (lf 16243057784888) (lf 215423) (lf 215423)))) (node (node (node (lf 27017941639) (lf 14179340426284) (lf 27017941639) (lf 27017941639)) (node (lf 6589011495) (lf 7189452882466846) (lf 6589011495) (lf 6589011495)) (node (lf 14390073069712) (lf 28362956836) (lf 14390073069712) (lf 14390073069712)) (node (lf 64874163) (lf 11429457447972) (lf 64874163) (lf 64874163))) (node (node (lf 6581131785) (lf 27700019278) (lf 6581131785) (lf 6581131785)) (node (lf 14961173) (lf 6415536008748076) (lf 14961173) (lf 14961173)) (node (lf 6237280849675981850) (lf 11288262494216) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17346912865) (lf 8386134933005350) (lf 17346912865) (lf 17346912865))) (node (node (lf 41760403) (lf 11839109879824) (lf 41760403) (lf 41760403)) (node (lf 25683648159) (lf 14591905002542) (lf 25683648159) (lf 25683648159)) (node (lf 64346853) (lf 22026405900) (lf 64346853) (lf 64346853)) (node (lf 213327) (lf 31972683824) (lf 213327) (lf 213327))) (node (node (lf 7663276581) (lf 6133920906631192) (lf 7663276581) (lf 7663276581)) (node (lf 61707915) (lf 7473132521691208) (lf 61707915) (lf 61707915)) (node (lf 16524545476812) (lf 6626088460504078) (lf 16524545476812) (lf 16524545476812)) (node (lf 14182422453264) (lf 9023442317793340) (lf 14182422453264) (lf 14182422453264))))) (node (node (node (node (lf 71303) (lf 14182424550424) (lf 71303) (lf 71303)) (node (lf 7931189803) (lf 12527361092632) (lf 7931189803) (lf 7931189803)) (node (lf 14919441935) (lf 17482160586828) (lf 14919441935) (lf 14919441935)) (node (lf 34288293583) (lf 6274108103346196) (lf 34288293583) (lf 34288293583))) (node (node (lf 11279883) (lf 14591925725230) (lf 11279883) (lf 11279883)) (node (lf 32123999911) (lf 14589757518878) (lf 32123999911) (lf 32123999911)) (node (lf 8600134121530516) (lf 29977240624) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 67497705) (lf 14315683864612) (lf 67497705) (lf 67497705))) (node (node (lf 76309) (lf 6062176698642448) (lf 76309) (lf 76309)) (node (lf 5588619561848556566) (lf 14591636567084) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 24422989) (lf 13074970468360) (lf 24422989) (lf 24422989)) (node (lf 210207) (lf 12254898578474) (lf 210207) (lf 210207))) (node (node (lf 25443865) (lf 16512031159312) (lf 25443865) (lf 25443865)) (node (lf 27567426181) (lf 16516057710638) (lf 27567426181) (lf 27567426181)) (node (lf 6489131342348980264) (lf 23903887372) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 217441) (lf 16798721298480) (lf 217441) (lf 217441)))) (node (node (node (lf 51712645) (lf 14182426123294) (lf 51712645) (lf 51712645)) (node (lf 14642600491) (lf 13764321644568) (lf 14642600491) (lf 14642600491)) (node (lf 10892384785) (lf 17486992433248) (lf 10892384785) (lf 10892384785)) (node (lf 15195755057) (lf 12251944214548) (lf 15195755057) (lf 15195755057))) (node (node (lf 21378702987) (lf 16518894641206) (lf 21378702987) (lf 21378702987)) (node (lf 6589010449) (lf 21238956062) (lf 6589010449) (lf 6589010449)) (node (lf 126675) (lf 31733897272) (lf 126675) (lf 126675)) (node (lf 34157225194) (lf 14315683868708) (lf 34157225194) (lf 34157225194))) (node (node (lf 41759383) (lf 10877019896848) (lf 41759383) (lf 41759383)) (node (lf 7932237339) (lf 14041891248172) (lf 7932237339) (lf 7932237339)) (node (lf 6345578553394901072) (lf 8316449356544008) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 201009) (lf 8597928898754602) (lf 201009) (lf 201009))) (node (node (lf 11842341913732) (lf 14175572106256) (lf 11842341913732) (lf 11842341913732)) (node (lf 102985) (lf 14180665039926) (lf 102985) (lf 102985)) (node (lf 8460291869348008) (lf 16241715602444) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 215971) (lf 9020142440708146) (lf 215971) (lf 215971)))) (node (node (node (lf 5509489161) (lf 22591371304) (lf 5509489161) (lf 5509489161)) (node (lf 14645746189) (lf 16513108074520) (lf 14645746189) (lf 14645746189)) (node (lf 15192072721) (lf 58486796) (lf 15192072721) (lf 15192072721)) (node (lf 34557254377) (lf 14313536385044) (lf 34557254377) (lf 34557254377))) (node (node (lf 7259957204161670) (lf 14595423774792) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14968357) (lf 11979752758312) (lf 14968357) (lf 14968357)) (node (lf 111317) (lf 6694807132445704) (lf 111317) (lf 111317)) (node (lf 34560931575) (lf 9018903879504934) (lf 34560931575) (lf 34560931575))) (node (node (lf 29165431433) (lf 8455813530144784) (lf 29165431433) (lf 29165431433)) (node (lf 17062196783) (lf 17477865633836) (lf 17062196783) (lf 17062196783)) (node (lf 124579) (lf 19876816908) (lf 124579) (lf 124579)) (node (lf 219451) (lf 14317562913840) (lf 219451) (lf 219451))) (node (node (lf 8104935922943110) (lf 7047752515075096) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8177644761352328) (lf 27412961338) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16805844525) (lf 16798721298444) (lf 16805844525) (lf 16805844525)) (node (lf 51167267) (lf 16795500060728) (lf 51167267) (lf 51167267)))) (node (node (node (lf 27015844485) (lf 23128227884) (lf 27015844485) (lf 27015844485)) (node (lf 8468586023) (lf 8456090287101982) (lf 8468586023) (lf 8468586023)) (node (lf 43603) (lf 28362960932) (lf 43603) (lf 43603)) (node (lf 64349909) (lf 8174203796737060) (lf 64349909) (lf 64349909))) (node (node (lf 10884489741) (lf 16521179750484) (lf 10884489741) (lf 10884489741)) (node (lf 30702117) (lf 11980299590700) (lf 30702117) (lf 30702117)) (node (lf 128733) (lf 9018487536109576) (lf 128733) (lf 128733)) (node (lf 131825) (lf 15965226037286) (lf 131825) (lf 131825))) (node (node (lf 49362068) (lf 7471063421180944) (lf 49362068) (lf 49362068)) (node (lf 67468989) (lf 17478134035502) (lf 67468989) (lf 67468989)) (node (lf 64342693) (lf 16239836547084) (lf 64342693) (lf 64342693)) (node (lf 211285) (lf 14318905096240) (lf 211285) (lf 211285))) (node (node (lf 14107824677) (lf 7189452077160472) (lf 14107824677) (lf 14107824677)) (node (lf 14651005509) (lf 14183080959048) (lf 14651005509) (lf 14651005509)) (node (lf 16317982808236) (lf 7330050785432590) (lf 16317982808236) (lf 16317982808236)) (node (lf 26210254864) (lf 8319482677219408) (lf 26210254864) (lf 26210254864))))) (node (node (node (node (lf 75403) (lf 16518886776856) (lf 75403) (lf 75403)) (node (lf 23533541003) (lf 8456776676568088) (lf 23533541003) (lf 23533541003)) (node (lf 6020685853350202382) (lf 14596210468942) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288279215) (lf 8314801699702804) (lf 34288279215) (lf 34288279215))) (node (node (lf 44906123) (lf 16518892544046) (lf 44906123) (lf 44906123)) (node (lf 25681546895) (lf 17475986551838) (lf 25681546895) (lf 25681546895)) (node (lf 61017) (lf 28366630962) (lf 61017) (lf 61017)) (node (lf 17625267687640) (lf 16789594464292) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 55913107) (lf 7047339124469776) (lf 55913107) (lf 55913107)) (node (lf 13081309170838) (lf 17477865600044) (lf 13081309170838) (lf 13081309170838)) (node (lf 113365) (lf 17610473234440) (lf 113365) (lf 113365)) (node (lf 203041) (lf 7330604299346986) (lf 203041) (lf 203041))) (node (node (lf 20003) (lf 7261743893483536) (lf 20003) (lf 20003)) (node (lf 8036632798268098) (lf 8953346571952174) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 32407670473) (lf 26324525068) (lf 32407670473) (lf 32407670473)) (node (lf 199017) (lf 16799526607920) (lf 199017) (lf 199017)))) (node (node (node (lf 69127) (lf 16518888349726) (lf 69127) (lf 69127)) (node (lf 8199099917) (lf 14039199553560) (lf 8199099917) (lf 8199099917)) (node (lf 15192072783) (lf 15346490689544) (lf 15192072783) (lf 15192072783)) (node (lf 17343765041) (lf 15962810114068) (lf 17343765041) (lf 17343765041))) (node (node (lf 23526186631) (lf 17480967322678) (lf 23526186631) (lf 23526186631)) (node (lf 15179469329) (lf 17475986585630) (lf 15179469329) (lf 15179469329)) (node (lf 126663) (lf 16799286225004) (lf 126663) (lf 126663)) (node (lf 6849983639570143324) (lf 17614231334948) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 48049811) (lf 7469963909544976) (lf 48049811) (lf 48049811)) (node (lf 5660817894048289818) (lf 8458428628376620) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 120549) (lf 8177086256685064) (lf 120549) (lf 120549)) (node (lf 214325) (lf 8598066337709098) (lf 214325) (lf 214325))) (node (node (lf 15691169481860) (lf 8951418400057360) (lf 15691169481860) (lf 15691169481860)) (node (lf 5911824443228325896) (lf 8458842287417398) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29152811) (lf 26324529164) (lf 29152811) (lf 29152811)) (node (lf 212349) (lf 8317004749506610) (lf 212349) (lf 212349)))) (node (node (node (lf 4757210232804084740) (lf 12530072972332) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31859235493) (lf 6133646834028574) (lf 31859235493) (lf 31859235493)) (node (lf 32401366729) (lf 15352397864974) (lf 32401366729) (lf 32401366729)) (node (lf 17624595028200) (lf 8597925945964564) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 4464141) (lf 17481641819208) (lf 4464141) (lf 4464141)) (node (lf 16016917) (lf 17477328729128) (lf 16016917) (lf 16016917)) (node (lf 111257) (lf 10188748761096) (lf 111257) (lf 111257)) (node (lf 9024756340341950) (lf 14315952300070) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 14863981684872) (lf 6415394811697168) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062194719) (lf 7260510969424942) (lf 17062194719) (lf 17062194719)) (node (lf 28627557) (lf 15962810099724) (lf 28627557) (lf 28627557)) (node (lf 200005) (lf 16791473513520) (lf 200005) (lf 200005))) (node (node (lf 5513169417) (lf 8455127409114136) (lf 5513169417) (lf 5513169417)) (node (lf 20748875) (lf 17483234322490) (lf 20748875) (lf 20748875)) (node (lf 16805829165) (lf 17624968783884) (lf 16805829165) (lf 16805829165)) (node (lf 13421542128656) (lf 17624968783928) (lf 13421542128656) (lf 13421542128656)))) (node (node (node (lf 27017945737) (lf 23128242220) (lf 27017945737) (lf 27017945737)) (node (lf 14914708015) (lf 7189590321421342) (lf 14914708015) (lf 14914708015)) (node (lf 108179) (lf 15972892200996) (lf 108179) (lf 108179)) (node (lf 33353331) (lf 6274522567693348) (lf 33353331) (lf 33353331))) (node (node (lf 21258769) (lf 32255041632) (lf 21258769) (lf 21258769)) (node (lf 10844766130431012) (lf 12530045447212) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 114331) (lf 6696456399899656) (lf 114331) (lf 114331)) (node (lf 203659) (lf 8316453383075878) (lf 203659) (lf 203659))) (node (node (lf 57768084) (lf 8948807059921936) (lf 57768084) (lf 57768084)) (node (lf 67206332) (lf 8458016579948590) (lf 67206332) (lf 67206332)) (node (lf 29150759) (lf 22292745228) (lf 29150759) (lf 29150759)) (node (lf 221525) (lf 16792815695920) (lf 221525) (lf 221525))) (node (node (lf 14105727497) (lf 8456089481795608) (lf 14105727497) (lf 14105727497)) (node (lf 5984586550283113540) (lf 26876100680) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17075330607) (lf 16236883763214) (lf 17075330607) (lf 17075330607)) (node (lf 11222520970264) (lf 9023445002147920) (lf 11222520970264) (lf 11222520970264))))) (node (node (node (node (lf 99987) (lf 11841668929566) (lf 99987) (lf 99987)) (node (lf 16103756617378) (lf 14039194301464) (lf 16103756617378) (lf 16103756617378)) (node (lf 7825252091006094) (lf 17482429036622) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953355324464302) (lf 6274520420209684) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 9434640309031940) (lf 17480965225518) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 13080233331854) (lf 14040004859934) (lf 13080233331854) (lf 13080233331854)) (node (lf 36375) (lf 16795918985266) (lf 36375) (lf 36375)) (node (lf 34424344792) (lf 6697284791723044) (lf 34424344792) (lf 34424344792))) (node (node (lf 14588969297028) (lf 10464712994832) (lf 14588969297028) (lf 14588969297028)) (node (lf 16930540702870) (lf 13767005999148) (lf 16930540702870) (lf 16930540702870)) (node (lf 48719) (lf 9019449608791048) (lf 48719) (lf 48719)) (node (lf 208167) (lf 8597241703982122) (lf 208167) (lf 208167))) (node (node (lf 85667) (lf 13763255242768) (lf 85667) (lf 85667)) (node (lf 8036632797480068) (lf 16517131433014) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 32407669449) (lf 31972679692) (lf 32407669449) (lf 32407669449)) (node (lf 207213) (lf 14317562916914) (lf 207213) (lf 207213)))) (node (node (node (lf 39654023) (lf 11842341328936) (lf 39654023) (lf 39654023)) (node (lf 6588484109) (lf 8458425944022040) (lf 6588484109) (lf 6588484109)) (node (lf 15187876425) (lf 14527762571272) (lf 15187876425) (lf 15187876425)) (node (lf 6633810031209926736) (lf 17612083847188) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 27829019279) (lf 42778682) (lf 27829019279) (lf 27829019279)) (node (lf 91699) (lf 7048716735240232) (lf 91699) (lf 91699)) (node (lf 111193) (lf 18266200072) (lf 111193) (lf 111193)) (node (lf 6849877879488034876) (lf 8599302482993188) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 6414433838244998) (lf 8947707548285968) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16793237037) (lf 8458840945240108) (lf 16793237037) (lf 16793237037)) (node (lf 120551) (lf 9021511193108488) (lf 120551) (lf 120551)) (node (lf 213303) (lf 8601227433662506) (lf 213303) (lf 213303))) (node (node (lf 5299825134215644166) (lf 16512034332688) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31325523593) (lf 17479207796790) (lf 31325523593) (lf 31325523593)) (node (lf 62248619) (lf 34393321484) (lf 62248619) (lf 62248619)) (node (lf 221565) (lf 8319478650687538) (lf 221565) (lf 221565)))) (node (node (node (lf 20573393543) (lf 13767023562796) (lf 20573393543) (lf 20573393543)) (node (lf 31724755626) (lf 6133921711937566) (lf 31724755626) (lf 31724755626)) (node (lf 28105347729) (lf 15972888006676) (lf 28105347729) (lf 28105347729)) (node (lf 17624594501840) (lf 8599300335509524) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 12853775) (lf 16520106008652) (lf 12853775) (lf 12853775)) (node (lf 30696981) (lf 17477328748584) (lf 30696981) (lf 30696981)) (node (lf 42571) (lf 5851894024521736) (lf 42571) (lf 42571)) (node (lf 131713) (lf 17614499766310) (lf 131713) (lf 131713))) (node (node (lf 15482395) (lf 7259819748120592) (lf 15482395) (lf 15482395)) (node (lf 66944695) (lf 12530331184174) (lf 66944695) (lf 66944695)) (node (lf 62247653) (lf 11429454825484) (lf 62247653) (lf 62247653)) (node (lf 214345) (lf 26324529200) (lf 214345) (lf 214345))) (node (node (lf 14105727527) (lf 6133646028722200) (lf 14105727527) (lf 14105727527)) (node (lf 61709003) (lf 32244817978) (lf 61709003) (lf 61709003)) (node (lf 32408718029) (lf 6274107298039822) (lf 32408718029) (lf 32408718029)) (node (lf 13423421184016) (lf 8317830725410876) (lf 13423421184016) (lf 13423421184016)))) (node (node (node (lf 7047339141565572) (lf 12530341407790) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8468059663) (lf 11978427882526) (lf 8468059663) (lf 8468059663)) (node (lf 6128138514200037396) (lf 16797525927972) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 126695) (lf 7330053738222628) (lf 126695) (lf 126695))) (node (node (lf 27955371144) (lf 34134096992) (lf 27955371144) (lf 27955371144)) (node (lf 8470687283) (lf 7471616935095340) (lf 8470687283) (lf 8470687283)) (node (lf 128715) (lf 11700577260552) (lf 128715) (lf 128715)) (node (lf 206089) (lf 12254897004586) (lf 206089) (lf 206089))) (node (node (lf 25677346447) (lf 7471613176998928) (lf 25677346447) (lf 25677346447)) (node (lf 35395) (lf 7473266470984750) (lf 35395) (lf 35395)) (node (lf 62770887) (lf 12254897001484) (lf 62770887) (lf 62770887)) (node (lf 210267) (lf 16244131530800) (lf 210267) (lf 210267))) (node (node (lf 31317118629) (lf 11977605274648) (lf 31317118629) (lf 31317118629)) (node (lf 15146256012484) (lf 14183617829964) (lf 15146256012484) (lf 15146256012484)) (node (lf 34288819947) (lf 16374323245070) (lf 34288819947) (lf 34288819947)) (lf 13423423281176))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4835a113857669a833616f85e268c9a5a16284a212b99f26839a7207f811a1fa8dee1094053663835a113806e2b584226839a222b29a6e69c8c6a07f8aaa15d9a6a014811a1faa0822ec435b01b9a220ce83622b59a722ae835d01bc33a01b9a462429a323819a7a175842901bda460d69a320ce806e69c84ae2d9406f0d69a322d89a0e11383360ce8b6a2ad9a5a663811a0de9a7a17599b2084858a67c84263918e4a3788de63968e3601b437b2d89a0e113835a68c998e0468b6a0e88336688833a332858e67c84263918de2396837a827435b69185a669e85a266c83361138b620db9a0e1959a5a663811a12b9a722da865a69883560d69a220ce987e620a04a31b83fe69b8aae31a8bb23ce8de2391842613284d613699a269d808a2c0a012189862a1e68ce661f98822a38df232f8da63118d2620d897937cca8e1af8c3531bda0e2daa05e1098e463788e5a8274b631289a5a2ada0ca68c4ab72d882122ad4b630cea0b10cdc33a0cc83366839a326918b621288b6769685c617299b26789a792d8c33668c83328289a0d10ad9b20188212831442304f835e1089a790dbda220ce836e10a844e83383612aec48e663442b0db833a10a8ad60d8836a12b80626968ab782999b110ac36e15d9a6a0ce9a7204f9a7a07f835e1089a0e10a836a011998e04687ea81d442b0db813e69e835e1089a0e07f9a722ad857669a9a222b29a6e31a998e04687ea4ae842915dc33a01a8ae20da435f04f9a7a0ce835e0188f2e66c41ff04f9a7a69c9a220ce8b622d98b6a69d9a0e1089a1e0d79a6a0038442663880214a87ea07f44230ce84a269685b21789a3266c8062084a0c20da413f69c833a2b783620da8012011806a018998e69a99b2108813e2da9a0e1289a5a16b8f2a68c442331b9a7104fda722ae87ea2ec8f3e37c8e0e04f811a82a9a0d0dbda220e8a09a68c836e691859a169a0b62429a5a69e9a0e11384ae1089a723918de2396857631bcc6e6884b1b2c68e31833d98e2b5848e69c436f8269a320db844e691890b0ce85a216999b22429a790dbe09a68c9a220cea0ca683a05e0ff9a4669b859a16885a669699b269e80622b7836e12b998e69c811a2ab8c6a2da842a3918de23ce8bb2812c7d21faa04a69a60cb691a0b70ce859a16885a669699b269e84a2242c0622b7836d1e6c90a244897a1e68aff1c1808e20d8afe1d6609b0cea09a66c8062084a0b6831c36e830ca7216560bf2f39a7f2dd8b7a2824c6f31a8c6e69b8d2269f44231089a2167cda0e67c9a2182de0b6683844e82699b20849a220ce8f2a1629a7a69185ca69684ae6639a720468b6a10a8e463928de23798e5a38d806e67ce05e1348622698406f084833a1658cd22a6858a01883a2688806e0dec3fe69b8c6a15d406f17e987e62099f20de806e01d8042668812a048a0bb0b68a0982de09a66c82120ce84a2696a0b33ca9a7a1729a453d8ce323d88e5982bc27a18f609b8269a0e828a0ab1289a5a829c5c669160a30cea0a229b8a72165802e11160a30ce836e00380121658a8e1114f2f1759a452c6cde23cb8b19826e09a691844e10683a268885c61759a5a69e84ae6639a720468b6a10a8e463788e5a3cb8f3a82783fe69b8aae31a8bb21f487ea69aa08e1d78a61827c3a2688a05e1048d2269f8c6e15d609b69185d63819a79108d98e046845a1084e070ce8e05825c33a003836d824c33a0db4be30ce8be1823c70201a8ae21cd608b1c0806a2b88739821c33a2b28361203c01e110480320389da200608304f8f3e3c38e0d81fc99a81eca2e247607710a8def3918de237b60730ce835d687c33a01a8ae20d959ef2e4813211159e30848f2b3328595381cade3328596004836d37bce0604f4a6737b8f2a29952bb2ec8e463d88f392f8c58a163801229c836d07fd98e66881fe06c92b92f6cbda29b8be1387cf86387532f4cb99ee678887e21493594cbda1e678933a216932d687da1e5f5885e5f85a1f22388765f25a0b0d199ff0b1859567bc89a220886a60059e34d0934a2199329665d99667899fe1379a09665d99667b84d2679599713c84ce68744ff253894a0b2813228244eb13f84ea68284d666744eb13a84d266544ff687999a13f99fd81bc94e252812281ac12a28260670498b7e11260634f38222576605f67c9a221339a0d816c16a81559d70ef83a667560570b08305809ca4a80960532e38441813de9e1359e2d254c2d201047a71d387520e7479b1e989521e6604b1c089122b6873d811c33a2b8836d810cb862e08a0980fc2c60b2804180ec9aa0ac4b273c58b233dc8ee1298cb262988b2180dc2d204d60333dc8f1580bd7762e8977980aca4a1d287ba228883d809c74a21160233348595807d9e668583c66894c432e2844930fcc4229f8c3d806c9ae0ac42b738a8f263e542a30ad895a0a8601704b8445804c5360e7600f09282220a5600b25b895603d879d801c2c20c260032a58a6e7ffc0620db5ffb0848591) (ReplayFast.packedGroup 6 0xac957608d80be7fe958a0e695963369fae77e86027e2557b563a0ea4ee957a0c9928155ed58e83a93ba264a0a256682c269d957633c8a528348a4228da0a634d895a26789a6815a006562957e55e817a1a28a123549586363886283560a7563a0ea4ee8992294a0d228d879a828959a2908976837a0563e0817a3e195863c495962868a5e21b886282960eb0b09a7655da0d228d907e26b825e34d82aa33d823655e9ffa56285825658cda7e2484722d8845839cd0234d60e32908cf2363869655e60df828959a2908cea340957655e8d521a58d8d836ca521ae8e1601e8311385ca521ae9a7638582ce01060d76788a5d834d58e828959a3719595833c6163a0cf5e3a060cb33f8cf62a960c708b8041830ccda56260a328d8cfa3758d3625689ae4ee958e82ca0a182dcc1220e60b329386ca36b8a060c260ab29386ca80160a75648b4e55f60a30c794a9827cd5a3558aa5826c17a20f491f2388a2a2476083238891d245c71a245607728c88aa1ee87fd817cabe2f4605b1ea88093c8c8e2245410f3c98f21042c10a002810d2ffcb3a2ff604f087823656288de2608901812cc2230a8aa5810cdd61bb4f6f37586ca1ba4a373db959a28da03337586f57ffc9ae0aa4f6f3db95957cecbee364508319186153dbccd655e9082562958e3718d522888f6e69ec67a35d5a7729486ba09d830969bc0be698c0d680f4f6f335957a420958a5638dc62608a222378d522908a363db8f7a3dc8f263c58f8a3ba8a5e24088fa0879a6252a8e460c795764ee9a6b26b8e59698c84e29482c20b989da28c95822228712215928255f958605e874a20f508328b899e2388a3641f90825639a624ee8e4a08d82ca0b182aa24682a2098805e0105a6328b831e52a9a5b0b082e9691c2728165a330b4815e0c14e8f3aa8e8d683c9a62d38d3d67fcb7e11059e33c495733e18f813d8cb4e32f4e4b08d82e5391ca4233c86ae3634a37392958a5658ce2337899e19c8cd63918a5225a8a4e2598a3629294aa563959a5618a1a3718d4a35d8f6e3da8f723e18f8a3a4957a0af86a2678866a364957615f8bf618d86b655c4e473d894aa2918e4a5628a2e5658ce2337899e19c8cd641f908255e958e35382be28699e255d8e465668dc61a88d763db8f6a3dc8f863888f163e28efe3648d8e2f9894224b89360be8a5e2738142207884e1ea88425614e473408cde2678dd61af8d3e36b8db62bc8a0639159e328682be353907e42085821a4866a3a48f863da8d7636f8dc6373959a5648cfa2ff8d3d3d8ce4a5628a2e3378cd641f82c26788976097826a09d93ba1649576191957a56385823d899fe56686967ce59ff1609596337907e4208dd636d8e463028c2a564957237399f31a39f69678ccd6801958e3d8c68a565867228e8a1a1ae86ca55e95765668d4e3718cf23d88d75674c232089804166cc74a1e859a33dc8f6d392ce4a565957a19c8cd666c89ae4ee958e0c794aa0b099a1392d59655e8d4e28888de19c8cd62948a4e52a958e5668e4a2608dc64ee8d760888f764ae890166cd59655e8672335958e66c94aa392831e4ee59b356389823538a2223782c266893ba097a0060aa86ca087959a2408dc63b9cee635d8f5e3dd59a32608d4e28888de08889023ba8f2639c8f7a35d8dc656686ca0c2827655d8646663c58217c4ee31dd8ebb3b88f723ae5883160866961fc9ae3cb52bb3d78ee53d8cd8e3cfcf6e3cecf723e24f2f09782a9397e0323db4bff33e8a4e2ca8aa63568bfe36a4e4b19c89ae335957a397959a33e8e49397cd4e26088de2868a461a88dc635d8f6e3de8f723c98f8a3ba8d8e2408cf20879576396c2660aa4e4b55e8d4e0af898223c88de19c8a1a2918cd641f8a4e3758d3e2b08ce62a38d563328dae1a286be1b1957655c843e094858219a8e963a48e9e3dc8f863c98e223b78f6a3c282fa23e8d7635f89ce0c8815229687da4a0958681388aa5604e472388ce28108aa538acf2638a4e370998d1218d4e333528d75386c99e34d4e170b48309383c99a28b8919382ca2a1c689192c1cb8a30d490b0cf8b06242483733f883537dca8e2a599fd37cca9629f80820e54def3c98e152eccbb268c8046674859e6914d272bd8d25379cace2f74de304b8a09203cb022e2880e0e74d430d182121658d332a38bd1349c08a0e74c6f099a0192ecda4601199d217385d266c9a7a2dbc34667844272db850604784252dac212162c3461624b6728b82e92d8c34633285912aeca722a38bdd2adc7520104aab2668979242c0960e648372c189791e6cd322558d411cfcf66382462b146808a1108a7e0e7442b2b58bd1108cf6215e437b0ce9ffd0dbcdf6386436b0ce8aca0da43632b5835f0ce83690d6c7021cf4337025897907fcaf22d7413f0228395046ce0a3d98e5d01bcade014c33a0d840470ce83360db806e0d6844e014836a004804669e813e3ca84a612b9a326838656696404701b833a014836a01899b26638046)) (q (ReplayFast.packedGroup 6 0x5c8166674a1a1882c082103620725b8849880ced63e48d953b8c7122878ee223f61ff2f98d8987ec24a191829587de11235b61f3290824a33c8dea3e58d8987bc18e81561eb2c88901879c9760c261e301ea055877c9c235b6163288822285861db3b58e25875cbee36461cf8738799874cd4a36261cf2c28771872d5723ad61c72708d89870c7c6300883986fc05603f4ebb1dd8eba23e61bb3418da986dc74a20f61b30539c1186bc7c21ff61ab2b38bd13d4c27a3d461a72c988f9868ca3281d82e21c7a03d867ca3281e613703c89a62d6a135866c82a52a8d91865c8fe864cb22863cf16297610f287871284388fd862c2c20b8618709a8041860cd4a363617f2e88c85848c9a62d6a1221e7617b2b6873585dccd62e68d7d85ccbf220a616f0b0a16b28b82e1859cd0e3b761633368901857cd1236b60af0e2a0ad856cb8a111604701aa045849c7ae208612325b8d39846c99e1e68f228208b4682d60db34e870e2c2876982dc0661cd60a71ee883d816cbee1aa8d95804c38218b47f31fc8a09803cbea20859d735292813e1cd0234e47931d287913dccf5e0418f67015805e2464f5f09e8f5b02189791c9c7263c84f5309b80413d0ca3e8164f2726ba1253c3c9a28464e1709d8e153c2c2768364f0733ca0a52ffcdd22ff4f03262a00d178c5e28484eab22ba0b5211ca4a211462b0d08629203c34220347170ee99d50dfc33e804432f0cb837d1bfc6fe1c54903237890123ec8de23e4a5f28e8a5d363ca4236342fb29182f9364ca423644d8b2908d89366ca42366482f28f882d20aca3e20a482328f8821209ca3e2094ea33aa8ea139dceaa39d4eff3c98efd37acf2637a4ec33c98ec1001cf5a0014eaf3d98ead390cf5239049473d7894539bcf5e39b4ef73dc8ef53b1cf723b14e6b3dc8e693becf863be4e933e18e913a9cea63d04eb33a98eb1384cf0e3844dff3c38dfd273cf062734eff3c289cd3becefe2734ef73c089cd251cef62514deb3be8945001cdea001558728e9585855c43e2a3843a854c02e16549172668a2a245614f0b0a1070978309365ca4236560f726ba0f5383c9aa8414d272388e0d109c33e34943330cc842504fc33e04f5a472949a45815ca5281560670d0a0653cac3463ca47a70cf87a5814c34281460230d1a021310c342310472f1c0872d1cec7021ce60170d0a0150d9c33a0d9439b0cf83990e7c33e0e7443b0d084390e5c33e0e543930cf83910e3c33e0e349232388921246c8e224647331c087311cdc7021cd483f292883d1d6c7061d6444b0d0844910fc34210f44470d08445110c3421104843292884120eca4a20e484b292884936eca4e36e4dab2938da936cca4e36c45970d18595164c346164458f0d1858d7fec3467fe431329483110c1ca520c1430b294830936bca4e36b4db72938db567bc34267b614b01099d209682a5851c0ee082614301787fd84fc8be08246cf0b082761b383172948315801ca52801474f1d3897984eca320b861371d288b21e86133008823d0c3ca520c3612f28b823a0b8612b25d82a9849c2aa0a889760268d3a2c28775848c5d61799d55847d592388611b0aa82b208aa04d68cca5268c61171df8979844ceea3de610f3ae8769842c15e05a80413afcf5e3af610709780ee0a9610321496553e0cf862908f8236360ff1609e9183ecb6e34e4f3b3548a421a58cf23634e973ce8e9583dcd0234f605b31f88222e6a059826ca521d288b282648ff23788fd83cc7461dc60ef33e8d3582dc74a82d60eb1e589720a94eeb3c98ee93b2cf863b259ff0d099fd829c6aa829599702a9995838d5723d160df2fa9689245c8e22454e0b2388e093d3cf523d360d7256a0d325d8d35807ccfe2ca8d2d0fcddb20fca01d395ceaa39560c302687a1829c3761864e533d48e5118cc7ba282462f18b897618c60a308d826626882a981fc0ee80e607b80f82e1813c0d602f80417cec2be5665a6f238a07d566c616565c66a39f95933dc8e95563c8de1c488f9562cd4a3914e7b3e18e79392ca2e3924c233088d05560da6e0a84ef31d18d0f3e18ef22514d073418d0e2a9557f293a0aa1b2897636b5577238a07952acf923b5cf523b553bb78984ce7a54a3728d958d4a0ca421ac9f3928dca365658a1a377959236fa0a25668a42560957677e94aa0c783224ee9282099a01a69a80ee08d957e56295863368f1a4aea04d77ec2c269d558328d9596286a0a25668d4a377959236f8a4277e94aa83895823e089a63e1957e3c4958577eca365658a1a828959a3528dde5648dbe290831e0c88e464ee92823e08f863b78f12561957e03b9dfa0a855872638892297558328d9596286a0a25668d4a377959236f8a428388f823e18ede3c4a0a64ee89920c98a5e4a0886e2248886561957e560817a80a60a75658a1a09782aa77ec236830a04d55ec05602fa03e0ba507f060804128dd57a52aa0d25638a3641f831e0c893ba4a089ae34d89763408cfe33d82aa) (ReplayFast.packedGroup 6 0x5f264b721688665f457cb21b88925f257e3215887a5f864b32dc8bcd92bc07e0a69b4d92ac78a2b1805e1ce64a72af8ace34b64a3263886229741230838122010649f263a4732868a5d8b1cd528b15fbb09d86ba0c45e5f21b8bea7898d8a24b893a297a2122085e273e48f963b5810e208892a2975e2308da169768c98e224a309745db26745849a7b95d97131843d679c3761aa9dd566fc23624644df0d0833e0d19da27899d961379dfd0f8c3e20f583be0fb99bd0f8de220f883b26795e2391c99c56d3c0560414463797846278884926bf446311884666d35e5f73b9d3a11b9ac973dde5e73d9b0611a9ad173dc47673d5e5f6e19d721199e59469d1a611b849274051a76c484626b746531949e6e1959fb9194c65a1949e5d466e49a92791a62219199927c89221e91bd926d1f24688866473649716090b18f9d0ae16090b58d1e3468f983260c7925d73dc49a73d64931169b49923c51e91d5eb37ac9ed616985a21679f3271fa37a74c648b7a39eba1969e01921ceee39d85f591bc41e91b5d876b99d861239d2d920dd326ba848e762647f8058a0991eca5a77664772e2843d038c0e2032804191cc3ca733646f1549ce991ae46a91b9ea61149d4991bc45e11a9d0d91ade3677f848273b5da391a84d213c9da191ade961339dc5919c34e918c64274d645f9179c9275385d67075c9317485ce724645f7d19c821799d35916e45a6b284526c7645b119845a74364576bf9dfe11f9ced914c1d66d9644f2b580510dfcb020df644b912888a2279471912d2422219231911cb568c564432858a5d90fc6ca842643b2858886297643706381860106433018892190bc06201a891990aca862a48c39909c0da082642328b8f21907c9c2208641b0c48a0225c884941fc58e3348cce36b42738f8a16e80182c20c3823a09c907d905c97209c883e1f28041382c99a38242ef28b823a0bb610b8f8a109904e03e2d9610b84289538f883120c38272254640f3418db5902c16205b8041901c2ca0b180da03080410b7c2de27882ed900cd4e35d4c2336b8c2236c63ff22b8c1232e63fb05e82018fdc2c228c82e58fcc86e8c263ef354a3098fac95a25c879d8f9d39a0c892297d4c6767d463e30b3826a0c263df16c86158c7c8c6082598f240a31e66363db11f849a71c4f3750c85825134dff37f8f358f5c08a0e763d31eb88258f3c9fe36c618709ca185803c74680363cb05d830d8f1c35601063c31b081760c463bf255895a82c63bb131a06612c61e727889de1b2a1e68edc6ca36b4ef328f8ef18eccd4e2e88d798ebc1920c35f4f160869219e9f4d8eac152876e1da0be63a70b182e58e8c32649e639f10e844614a8d5a36e639b240a31e17c63976d084667856393160a3858e3cbae35e638b8c7a3198e1c68e1079e258e0e3828e2a38678184926be638b114847e11e9b058e1c4621199b258e0e3827459ac611b9ce98e0e3826b0848673d638311684566b4637f114847e6c56133002a1318dec0628ddcade824637352695620c693798dbc00e00b823d8dac17e08163673a08f8e3ce636336599e2297635f28789018d6ca12240598f19d998d8d0d4928d095598d5c5824c06353284889e8c2634f33ca30b8c28a5d8d2d42a542831a4c0634754894460c693198d0c31a4dc633f2948a4e1b6633b084823d8cdc8de1d1a2898ccc71223f61138448e318cbc10e297632b3329ff98c9c00e11063233dd8d7d3e6ca320ba4e8f3a38f998c7ceea39c631b19e998d8c5c74a22b87a1349c0f6099a0391c8c72208e8d258c4cc1636d630f340a2e58c2cf823c463072bd839d8c0c00e03f46e71ad86e58bfc126010462b04986298bec892592442b2df8429876e1da20a62f7354869e36362f316886698bbc70a28262eb1c387fd8b9cdde68362e330488398b7c67235d62db3369a798b5c6c630b8db58b4caf282762cf25d83158b2cdae36da2ae34f8d5a3558af22b08aa58b1c69e87562c38278da987ac22287a62bf0e0840d0e1c38610262bb2b38b722a962b71b18dad8acc38210462af375a0ed69ecd4e69e62ab30796698a9cb5a34f62a31afa09e36b629f0f49ed5309cc264f9899259e4c2726289824fa4c1f3098c1e2a9629b2b487358a5c2d206183058a4c75a25e628f3538ef98a2c252562a28733c89463e34f7f19a8ea33a88f7d8a0c7c2202627f098810189ec96e1e862771d2883989cc2660ac61df09882a51fbcba287787ed89bc0ee0a8626b1eb8ef9899c8c2201476f213876d898c9ae84aa255897ca02201625b1d1a125895c9ae894cb5234f6197284898221e8712865417305c8041893cb521e6624b1ee823228ca0762018bbe1ce624728ca0761eea2431ce8ad22014183060818a010437f022837d88fcdd233e8d3d88ec0ea0a862370979a3269199d188cccfa36a622f03a82b188accf286062272d18aa5888c9ae0ab621f2b88359886c25e815621725d82b1884ced63c7620f09782b1852c26285261a3))) (q (q (ReplayFast.packedGroup 6 0x3ba890226090e1194ca9200d9056194844666f86e21a286b61b086c614882021bd8dbe36350570068a76824835e66f80ea1bd86e20828dbe1a286b61b086c6363cca61c08b0e0a08a9229d8bce22f8d8e418907a41b9076419904e4158d4a33c8a2276846532a6803e16587022c384b243690ba43c8cda19e9f5a16086521ad90b166fc01a2a4803629d868612f84c6112835e03aa4da1b851bf267a4213f9cfe62e88bae43a4fe746f8ba64324f9f28ca5513d0cb0e2a68a763394e63260a34d33bcba23e299a235b4b131eb9e5d2c3ca2e66f4a678349ffd1ecccfa37598ed1becd5e28245731c08a9229d8bce28c870a2f487fe21386860ba8a060ae844e2e686fa2a68aa22a18a463f98282091831e0c6a2b63e791f246091fa81d88be46e8d4e47391a2265874686292021a88bea364a1da3e38f920548ed63d38f422088c862c58b0e2c489be1ec85722518e6233b8a653f9c7022a48a762f38a322f486860ba8a063f99d9681da18b2a18cfa375a189948c01a2a4803629d802a11281a212c81f603a835d765c7022a68a768ad99be33991eb26ba2ad3f9ca762a48bd21a18bce28c82ea27b82de0878b9a1c08a9a2a88a86363a2b694f99be46e8ce668291ae9568fe646091fa4758cda19e9f5a9479d953f9c3223f98fd6467c98246751af9489201363c7022a48a762f38a321c28bd21ff884e1a182de0878b9a2a68aa22a1a07622f8d8e480920a40e919646b921246e99be2638d4e47a919f3368d81363e5060baa55a27b82ba0b788e61c1919e3c48e1e55c8e463638cea250a55e1a88d920be814207da56226b829a25e656340b8bea407655f404a51e451655b3548d4a4644d8f363a3371a286e1467c702291a55a66fa51e46791fa47391a24759156261a335467d19e47491aa4798a12928519f286a49e85f919d956d036409a49e405655711284b1954c7021c288097f8dfde7c08c567f8654f22f87fd952e45e729859e70c4c3730d88498ade2b63f7831a40962b70c783223e9618b8ad8da91c5cbf22fa913d0f8c8c694d43d30f8a18a1c59cde0f499f5951c7021c189aa1e765438faa03994fcfe20c891f194ecb52104434b0d29cf612591a5765c58245544b776584b5946cd1294659bf26899bd94dc7021c180ee26a879594adb226dd845e6c0618b0f89a2674883ae76c51bb46e8dca3738aa636fa516484a52a879a18994ac70233ea52a94cc99e94bca2e246652b41d8ce634d89ae0c79035949c99e24665173728dce3128dbe94565230c88fe9947c9ae2398706340a51b0998979945caa6006803e4848cfa945823640d83260c78fe641d86ca0b08db60c3a4c605ea429945cce608f89ae83b6513269a2a5918c582918650f3408db5772c6420dd9dc146ecaa636f86f61bc91ba1b1920237091f946ec68a19c803e00d802a44a91fa37092021b286be41991821128592455839e094858247e8d4e0af8c4a1c2870619a8e9e38a82fa05081460548fde473883e22a8bce46e8ba27a99e361339dc9942d0660c68fdd889c1661f2883d87dcdd288c617f2608a5d360ca2287d8901272c88e85f479322b8791199c9121ce466319989ca1984d732cda2252e0caf22e08aa526dcd7226d8d813acc1262e28eb1941cdbe1bd65030c7832248764ff0c9925193ec6ae1a895ed93dd3f293cc31e5a364ef0c8831e49264eb4c986924c364e70c892b144dc00a00381a144cd13244d8aa5938c73a1ff64df0d084462a48041936c52207d478f1e3810564ad922123995d646caf60e458a364a98a21169919935caca101805a0d95873100a4d561be4da61b98d20f6987161bc3e60f3986d936d92263883d261e59071ad86e1640c08201e8545630d8c264898d20ea9901630e4da63083ce64164db0ed83a663864d72bda4d302083995c2cbea5c264cf2c08391022c08a0e354fb933972d4b9ca4a29492e653e814a5c164cf3718dc25c74503015810106ac50206aa4d264883aa0f6a4cd06ac5020e898d263883b60f998c206a986d934c3a20e983ce0f4990606a9879933c3a2140990206a98717f4c0820e55f2f020838d06ac0822bd839502bc1aa01c80ad2c7c07a0684ae73178ae62c75e6f01d850a79b5e87020804152bd59e56a86a252b5e6f2bb832d655cbba2a959270498c414e2d92652d938a0c9924d649d9260c7832248659274f0831a4a64503140995664883d663858ef26b8d3d184c5c61739d75140c50264983de63445030f383ea63b44ef13b9ef678585027cb44ef13b9fd21369e6d13bc4d213b9e85183c612250860d932c12614684411cde08e1cd805e1055c831e0a08d3acc52a1104e033ac8e0116bc5ae72085da74d45af16b85aa70864c71b0a3c9930cbf636464bf25d8daa36b8b0214c86260e75c2b70a9c9e75785b67cf62b72a4a42a8ad8c310c0c3021bc57e35f897d62189801722c5ce1689d0d70adc2a72285ce7515c2b16785a270a64bb92e85ce1689d4992edd6616d9f415f2c886) (ReplayFast.packedGroup 6 0x3a82099adc10e3ba8a5e23e884e8ba66b32dfa0159abca2235d614328c8a02850a03d9aac6be1bc66a72e6a52a11d848e78061731d1a1719a8c67e35e4ea32888ea11fbca261fb669f2308209890e2421ff6307105840a098a3059a6c8c2200669723082019a4c7ba22a88059a3cbae2e89605896c852896668b1c68b0d877de2226882362c382ca0b1872a010a04e87747971c6899a2ad80c61e566631c8a66295f66872f188059a0e21e1e7656b2c3a56a08d805e0a8644703da44599fcb9a32d667b26a82361c882a699ccb0e1c0a67199dc74a22c87a199ce03e788666f1ea8ef599acebe1da666724ea1252adc7062ad638f98284c53a8c22235d40b71eb80b5310ca268e34bc33538a263a84aab3108aaa0b28a09273ced627344bb29b8bc211284b9998cf521d445db7e485da75a665f3df9a791beca9a2a4870a1be47cb1c287ca674442710284261054f5f0b289fa099a55e95b8f5e6744c372a187062a4870a30d46a75df86a65c9665b01e81958c4c6c68c44d0b18f862e34285958c7c0ee8c7621f01aa21d1ccc73201982dd1cbc7321cba08e0178ac610566573258da9819c5228196653018a5e9993c562769664b29b8a7235766470848595882e20a0348415942e50a40966430e3839202488352aac13211247531d48aa998fd9ee282663b2df84450e1c0c20e166370ce834212c66331a18bd9986e61a1a886925df661b5ee86ae5ce5a4f9869a4d98bc56e7ad662b2df8bcd989c95625686358ffc95a255863a957a3fd988ccc635764eb93a86a21ab92f1987c6be857661b0a2829266d426f18b863e09b8595985c5665ad661348f8566503660f2538a09982ca722a38bcd693dca20a19a4d981c67a511628f291a28d980c7ae2158bf67898d9597fcb7e10f65fb0c9925997dc10e97cc8569104eab3768ea997bce1e0be65eb2b5a09105cc16605c65e737686f1978cade0d743af0eb85f569bda6e1a886b25b45a6f5ee869a5c9492328b9a6e2484eab3048ea9977ca2e28265db0c69375975cc1a05f8841974ca4a1d28aa98ffc38a01061bb21e888a48b4eab3aaa3fe27f87c62cfa1b9882e20a10565cf1a182dd972c6861b865c73428a9e2a08dda8a84ea38e3867e1078ea1970ce9219b638f353a38d882e20a03f65bf0c9927d96eccd68694ea33a8866d8e3c67e8e365b7050a1b5948c8ae94865b3354888a8c24e0f88d8e0d96bcbf678965ab05ea055969c6ca05e830d968c3264c1659f352a309889c74a889659b0208101869c87a1c4a1a62976597210884a1d288d9248e08e248659321e9339963ccd692dc9a292d658b19da587107866d960c6a28fb5feb2fca3d172edfea72e88f67f6657f08b823a010657b2ea8bae5ef65770b282e995cc44629ba09195bc706239897995acb0e268a17a92d614b256a1491d5c7562326487921a35d79cdb4223d9a9d783de0e123845a79c5e0f7bf8476783612b255a129959c9de28182e18dac8b68da65636ac9a961209a9d957c3460cf863994fc59618e47a31e887962b1835994dc88e221885a4d540bb3e2959219a40b72378a1e3bd400302d800202e6523306a27552acd9652aa3d18a3c2be8a36517099a22d936d04a413804141cd07241d80410a9c26203382a592fe0e232164b708d957586dc8b286d6333287a331925c16e03081f5797cdca79763b3289a3b18e7c1268e74ee32618ee1843c98684357e35f297e1907c86e92d605b33ca059184c5d61845c931679c91675cdc2675626728ca2653c0c6463c0617f284a17d199cada19963cb024a4bd86bca3286b6163262a1613aaca4e3aa480f147880d8cbcbea9078d91876d5862248f1e3d38c8d2aac8e22aa618b218874620860d309782b268ca04d7f2cd527975d970b0a3c965bc2c293152071a184bd299c99226291d50f8c7022c38a9a2a18a7633989ae0f8a26e88e8a660aa8b5e25d8d39470cdde1bd51ab7e385a67f24fe73f990f24708baa4814a6726b8dde2994653160a45d0f8c7022c3801a1c28a922a688e600f803629d8596194844e111a09226b91ea3578b122f783e21a091aa765a0d22828fe664e98f616e996d834c2da73d5d970b59cf566fc0ea2d751ab1c288e637786f634d82d60b6896628243e347a89ae0878a922a68aa22a18a7647991fa484898295691c20f88dbe945879a34d92062c28b4e25d91aa0ac887a0268ee12c4ca9229d8f9e3b98bd10f8ca1286591aa94d83e222c92062c491d13b9c7021c28a3223087fd35dccda35d4d8f8cb8f7935dcee6240465308787022c38d8e19490da42e90f23538cda19e8d75194cd8e2a48036194844a0068a761a199be12c835e03a820a3298bce1a1870228ca076696a521363cd8e415c6861bd4d8f08787022c390da42e90e243c8a122608cda24092ba3dd9a7a37191ea43e465308787022c3865219c86860b590da42e90f29318d4e2888cda41082be35d90e226089021bc8ede1a286b63a4a49619a4d772888dbe35d8f7a)) (q (ReplayFast.packedGroup 6 0x3719369651d3164bf82c21608fd63f4a0aa1b2936a256897609a84924d8858a3758dae36da1e635582ea1a192c28e7a3864b7a31281293669298ba63739f850cdd3169fc926e1a6936a19e8d4e0af929626b936e4d88a1a02e92fe09983363e2a1d647093650cdcd0219e8d4e56499a219a8e3215f85ba1698cd618d863a7559f96651994a34e83fe2b28dde0cd40bb16080ba3ce67f34c5825e77ea14e4d8a0aa4bf868a4db85823548f3a4da8f8a19e8a1a56499a29fc866235e841a1078b9a12f92c1961cd4e19fa5859fcc67296267df7b586de7ae658b1a193164b08d4e962841e0af866249b85829f761d7352a1d59cbcbf61eb9e2693062bf0e0a2be9cb84119fbc0960e561f72ff8d5687d52973f58fd21ec8dd647a8ac24a592fe8a88a8233952979ed926e4c591ea4da92964d9a7ee4d8529717e87b247a8ac24c589ae3f58fd233e8a4e9da8bfe8c48b2a9de92960248cca9e792dd9fbca1a1a482be3358dce9fa665f353a65d9facd4e160867a99767e714e8cb9209c8263c467e309880ce80e67df77e92fd8b3e2ce36e62c32ef8aa5246cf662465cf72af8799347ccfa36d43372bd8b5e2698d1e02486b618983360e551a72b18739393cbc62004093242839a0248979382c01e0038101341c01e00380f90ccdcf6469849e11c9ac1047c11e0cc815a3848e4d048cc12341a2c1031c20a08082ea0b780de03181211e5c8be1c88e0a1c6a1ae08b879695f67db37089c99f5c68669663af1b0a3ad9f4cb22087a3599f3c18626a99d23cb60d333c82520af8676354858256642f755c8eca2fa88260bda32d0b3c25e0aca0d207c82ce0c1627f0aaa27e0a85cab72a85ce16d9f4972adcaa1679c958d5e3564c667cb1f188499f1c00e9f16203216a2019f1c1269d367c319ea7499efc7ae7f24e03105840e020839d1bfcab21d9800238086fd00cc03600c801e90467bb3de810e85f67b7097a0a99ecc9ae9ebc2b20aa807a01581219a1c05a0da6067049843980de23a03a837a1025f93332858d7d6c2be09486920be5d7728c87ba229a685057ca2e2388a520b09a46696996e84ea57e1a1815e1f0a0369e08a096b4dad2131a06612c5ad301883620d784be29b8126148844911ec47a6b45d4f2e3844516ac5aa7539f5a1709f4516ac5aa75d859e7e445ab16685aa75a551754583224c35f531609f519c3c2a20ac8232258896a098a70d9eac3224c167a73f891f20c8906d8bbca520b0a2ed9e8c5821909dc19e7c6420dd8582770679b54b83224c964630d3a4619e5c676160834e74e679308c82dd209ceca55c88259e3c6be3448dd6267a2c99e2c376143666755c8eca2fda666362678726b8d3575ce5263395d63128a776165802e95c5d1701d84e20cb5c237449d620ef9cd5125dc2216f9d69124c2c20c3447b125849211e847e6e144931259b3a1249d15125c49612684826c95ad375c9ad26b1849e7455ad31229ad175cdd266b7848675c629320da291186ccf218667832e3843d9dfccc69928ce59dec8e223a8ce5209c82a209893a8716777004800e12884462a385959dcc7661bf676f129a5e9726dc9a72985de708676b33e8dd28954b932e48441039c26680e80e63c255d705e95d52d0c266340a55d2cccb422cca09d9d9ca1a373a2e91c9cce226787257fac85a7fa635b260a359948c9829486333261a3310a9c9aa0a9624b22aa249768cdca76864130bba411905c26a905628b290a2893aec9863ae62a3344a2a17f2cdca7f2631333e8dd68c462078818db59d8c38209b62f319da2f12e5c7be2e5675f3328ce587fc74224ea1fe212675b92a805e1ce8ada34e67279c994a59d5cbbe32f67532b78ce59d3c4be0d884b16b4c48e6b4674b286898235d674700f801a08f67432b283799cfcace339673b35b85ca35e67373528d799cccb52105672f016a3759bfcc2e9bf632f365893a8cb672b9c994a237394a59c9cdca371949d9c8c64a3c1491f267891d9c7c6b29306667215a6659c6c0f69c6622722ca2259c6c9aa8fa82ad8bbc8e68bb671721896719c4ca1a35e670f80f8a099c2c80a20087ba2356657329a6559c1ca1a38c67032b688099bfc17e9bec8aa9bdc7ba21066a33978d79948ca1223e62eb3538ba69a8463329286313ccc7ba94848ff8ba88fd3abceae3cc66f315989c92b8ca322f284c62b8880989dc7ba228a2759bbcd121af8db58b8c7ba229a2e19bac7460afa3a99b9e40a07d60838208f899b8ca020b862032faa20284942b70ad82f9980ca1698066df0d39d6d9b6c2360a86217255a21585ecb0a31f6083564866d0d6cad20d6466714884b1019c0661994ea72b8873938fcea638f491b246a17a82066d7018a071891c8aa891667799d816680a66d3018a5e1211c17e30688459b3cad22b38f21829c8aa82966cb21581528f466c729f8bd15f6d7da224886260a57db5f9886e5f664e328ca13a0a8958228080d629ea4e1560d58284e66c31afa5e59afc8625fe66bb) (ReplayFast.packedGroup 6 0x25466674f482524e35f3b1609f39968c31e53864335a2831e53763f78c69621840c2228e2a16158cd632218a10158cd63e21596318f4d3f68f3c31e53963ab2af8c922f4634f01c876602c8dfe29862df2688f218a6e12a63b432f2ba832d8a3e64668282e1881c05e8a64eaf3ab8a61241c37a8dd8ce675c890690b61c703aa0195e0c7465e0619b3d68501863cdde1bc609b01aa4311b3c1761b35efb28c8042469a28179dc0be0358a32230a19e8eaa241697c0ea07d57871d1886a20a57832fda199209c82685f5777354a34d3b6c6f68958b521a18cfe1e6a37638043f70dd83f5395ce563b6576f6749ffd5d8c2c284e575708d89a23cb574b0b08a521bec8e61be573f9288bf63c48eca55c96bb871a189581e3ce881550f2fd8d991bae2de1ba542f1e6a7862c2a7ad4c1c8968c2515f01682a130ac6c626b8c29456c48e6974fd73378ce28124ab71c49ef91e8ca222618d75033c0ce50b865e543831e5dd465f033942e456915e5dd865e1e88dbe5e08dc65e1957e3478d56356a5a2801897625684920b0996e842817a84b8c3a29a8af23398d2d1e8c0ce50b977696887a21978492033942e5dd89920b08f9a05e8b665d597625db8a162158a5e5e08f162c8a1611e8c65e5dd82c2033942e456915e19c973e5e08d4e0c99306842a12e5db82229d2465f033942e5dda5a21b297865dda3f60b097761b086ca5e1865e1e88b665db97565cf8d525ae868a273976269682de276821e826a1965d249cf28588569cb47a35d5973e35496ba1a1a6321b797825818dc69a38c423f5841e7a08f6a5d2a06667ba66686d9761197c6ca5e1973e35497760b0915a457865e4c1815e3e6a13a5db86720879782371a749197d776033832650b40cf5dda7d65dba28e5d5a18e4c180ce5d28322543825e82a987e5e1821e8fda195033e7d68a3a18e26aa7aa543825e82aa14e1b08f2e5ae973e5e18d52097a05605097564c1888a28e976e28788de456915e2da80ce06181265d888d230f87ae2fd9e768f49f7619789cd033c22608c89aa6748ab687b80ce23487a19f5e18e9f593058a3e18e4c1a28e9f5c2362688f2e9f5950d9eae18e9ea628f5dba28e543a18e4c1a7d70c897758a3c25e82a97865dda28e8fdcdc65e0628f8aba28e5e062af28ca7d58a3e14e1b096ba5cf825e82a97863549776815a18e4c19606819867e155841e9d2821e8fd86de786618f456915e863a1de8a3618f5d5977626ba80628b97825db8cda8638dbe415a2ad863d76e2609756285a1a65d280ee81fa26e25c821e08ca35e1e88b22213a18da02c25a7ff614b85282b18abc9ae2608a1e58197829a38dc65e1a2ae5cf8cd619f8d4e35f8f7a3baa35e23e821e1c4a26e5d26807a0182ea0b89e2219c8686087976e5cf97829a38a1e3538cda35f8f7a3baa35a5dd6807456915e2808a060b182ca81389ae9c3628f456915e28c973e5dd95ae54389ae8a38a0228182c60b2a04e9c3628f26b976e2608a1223782ea0b8867208797823538cda35d890236f8dc63b797868a38a4e8ab8cfa1ea936e9de8ce63318a0956bca320b0a2360b854bb1a78bf63548d9952cd4b21a6869e52e54b352c86b256b477f25e877e0ac68030d1833e18b67733728dc256e4b1b2aca7710cbcb1a0cb67ff28a871a1fe67fb1b5819236e89fe281884a25c83159fdcd0226ba0f634d8ac29d7603b03da0399e2c55e9e267f31588bf214361ef098a1ed9ecc7122618a1e297a1963c6821e3af8f259ebe12a885821e0268ee191fd9ee2dfa47d9b1c59e7e0658b1a4a7e9946c26618f82b20aa808214063ab1f099d18e7ccda9fa41b706d81ae65f62f7293a5193d6c2623d661d711d9ce982cca6a9b1602366681ca6a04dab9e0a47636a5f3708d82dd726c6ba16445e33709721176dc9a17885d9177c5de74d5d5716c85a974edd5616985d274e5d5775585ba7cd4e371af8d1238da02236b4ebb1c48eb94dbd8ee2b091e94dac9ae8a95367326a1f54d8ceca55ca12624e8d894cccd0218d53172eb8ba259f52ff29a8af64b7cce634e52c33cfa3b14a5c7468ea4e971a7a5863a5a2f549bcf8a564a585255c6ca097a1060c4a0b2255a7ad48ec6c21b84fd7263887a3108337397a441039d3164bfa39e4d9923a4a5936e4d88dca4da867a03992de1a7a2c63e28336564a589039ca1a4a5936e0998d021ad863615f80e69d9a5ca4b04fd39ec8311039cdca3548fd63f48f6a3de8e9204395864cc80e649b82be1a8866948ed2fe48e9dfa875926d30acdd636da2ae36b8d3e30a8ac2827639f4bf8dde65192fe8e79dfa49b639f37792fe340a1d648e82669e198ee8958b2a2ce8ce6332863a652c3960208c6d651c6b61bc52ff65192fe49b825e853a0aa4d886c24db92de652a7f14bfd9464bf93624c586920af93164a5936e354a39e65280b98e7d31619e9369651d94649b923a875c31e4d859474bf923a09286464c58582651936e1a58cf21858e823e38f3a4d8994b)))) (q (q (q (ReplayFast.packedGroup 6 0x63b8c2a8b486be339960a7e48a822a38cc688c8c3a22c8b5e03a9a5e20c820922cc8b284d8b8628d4b3f58a8cfa43b90f236f888621b88925979672591a6fe2698b3284d95e683b8dae28d86be38d9609255cb1a43b90f236f89560c993f1048c1224fca5e61b2a5a1048c12247a4b1b0c894e1048c8f243b90f236f8cfa8c49a0e58a95e65918e26582868e2c68ce62a08a8e33181228eda23259c94e22f98862094a6e92c6ccfa36f8b3a4db8d3e4fca3be9684af3009968243b90f213a8dbe33e899e3868d3e338a2d21b294e22678a2e43b90f20c793f208d9ffe0a882623d9a079158c3224b344eb009968d0c0c04e2c640db1afa50e302a2a100ecb3e9d540270368dce2868cfa00e8dbe009879a34f8cd625f89a6267a3be1bd86f219c868a1af85620c0831e4f593da4f993d29998d4e0af8322487858219a8e9a3a792ba38a88fa0be8712050a6964f743034e394c65308af253540270368dce33e803aa058dbe3208d2a3048e26359830213a80260cf80160d090e6429903e6838b521b290be041999628d44eb2b08d2a36fa2d21b294be53794c65308b522ff8a3633287d90c0ccfa2938dbe00a803600690ea42a904295b843a6838b521b28302430810628d80aa13a4e2736fa6a9359c0daa05803a320831e3044d6300a803e09fa56d304cac23358dce33e8dbe3ff8ffa4fb8bfe8b4a1f64d99a0e2d48cde332a5c61b28be69338c1228d806e70a938d320c0da373803aa058dbe83b89a68ef86f21a286be1588c823ff8ffa4f393d64e3a6664f6a1f60af8be630493e22189295320e8160368dbe00e86f21af8dce83ba3be1588b526468a360c794be40f90425309366192837691e456390c93ed036ccfa00e8dbe43790e24fa80da386879a59e85622d18b368a896225808c1f3368af3088a162191a389158cdbe036879a00e93eaa0595de28d8af25a2856228d95de36f86f21af96026468c1d2bcca3636f80da1e6803a4faa81657790e2437a1f62ce8b2a324a2a2580a4ce19283767788d6277940db00e93ea33e8dbe03692c62bc809e0288a36944963d307c3761929da52bcce26a05803a4fa80da4b18d6643890de33e8dbe3208dae3568d562bc966a3078ac234fa3be31e4af333e8dbe204831a30e94da2bca3be34f4e273598be603692c600e93eaa0595de33e8dbe6838c1258f966a2658746053886a20a8ece3b48b223afa16283c967a2c28e232678d3d359c03a03692c636f8d1e4fa8c831b28c7b0c694d92ccccfa2698b3234f40db43890de33ea81636f80da29a8a82339899e34f8b369e39dc9036c0da01b8a3600e93ea193a8165778dbe1bc86be5808392772837634a89f773583d777783d676940dba058dbe27d86f21af8e028dd800a036839e10449f75888d4e00e93eaa0595de43890de33e8dbe2c28d2a2b08b522d6a2d2827a2a25a2963e1a286ca88c9602536a4760af86f627d867202682be09489961918582566866a24e8e9a3a78ebe3a08e2a1dc860e7d68c7a13d9e0127dd4da36f90de438a2a227d840a8dd800a003820a07d883206849f758082522f990e2437a09e5778a4e0dfa3ca0e78206025884e25e929623aa2a900ecdbe00e90de4388cfa9e198ee2b09e222cda09e27d92c603aa0368f2a01927dcdbe00e90e24378cfa9e198ee2b09e222cda09e88c8be64da963e27d8956536a2d21af960258882be353968a1a28b0aa0595de15981462269f5a3888e265648f4e3208d6662062932618901788c03a36f8cfa63b90de438a7862b0a2d21af89aea059dcb28d960258895de36f8e377e487d927dccfa36fa78663b8ac226ba81600e95de43890de293a76aa079a0e2ff8a369de8c1233296221f69602099863a8bd80968a447db17e8376190858227d9dc100ee8163739e221f690e6429a76a28d803a0cf834636f8e368f99dca42b5e239ed90420c883e23ef47db33e8dbe9e18cd64dba7b626b87b28b486be1f6a76aa079a0e2ff936628d89f601b8be63048cde3329c2a53094c653494ca2188b8570ade2257395fa57c95fe0548746218882a70aa7d23b366cb2c8a359788de22574961a584837619088627765e232968b8716086427cf47db36f8cfa4dba7861f6a2322818d567888ce51f6e7b637394de36f87b233e936e8b486be033825258982be578869a9e18be62bc87da3078aa659b8b862dc81527d68e263b5a6ca59683224b28a5a4a5964228ca82322f88051f6d62653782be35395e21a68cd62868a3a2a38cde30e967e0c8867a16088de4b2866a3a68e9e3a492ba3bf8f6a9488d7e1c387da81d96598b4ccfa347a2d236b681f33ea1f663b4c2b33e8c29a06cdbe1bc681736fa8131b186f1a03ddaa6f984f678149f7293a4ce99089f688c68073fe831e40f42c70b1805608f67d70c793d19ebd3f637193f19eacdc6968672f582869658a5dc78f8858a77142731b08271565c5820af867a5664313565860d0c3c3120c38976281a3b59a3c392022838e2a1800a) (ReplayFast.packedGroup 6 0x29884e36f89ae3c0898e43b90f2389a7861e6896e33a8cf684aa2162c28b3a3268aa6140807a9f296720c8a0f25388eb6320957258a94ba5794e2736f86f228d8b1a36f825e32086ba58a9ffe579960a2dba79d1dac84e230965e1da8dbe50ba4b65a0476b22d96721d18dbe1bc88c259790f243b89ae0b394e21bd884e2638cd63898b0a3268eba5798bf68968ed23af876a1c387122c396813aec7461a28672213962a35482be3ae82a202681f283c85463ad841a9704ebb087a10e08d9681389ca3a36f98ee83d8cea84a960a087825208d9682237a1668d7420736f89ae3c0964628d8e264b38a5a1bc8eba081806e38d4f0333f8b2a34f42070818c6e3b8c6b67f442070e4839a14b80be0814ebb36f90ee43c89ae9e1879a839a01e25b8cf684aa2162ce8aa60de9872870a71638d4e275918a3626b8dbe22580a6389879a8398df228d8e3661c8bb1389d0ee43c8dbe38998ee3a2ccfe33d8af1389ca3659180a62258dbe2ca8df23898bb238d994661c4e3738d9ec277683a67574e3738d9d1e0ed9cd938dc3aa0f39dad389ca36579855e6889ec27479fd20ea9dad37ce4d60114c2729590ee43c802627d8dbe6838b4e33f8cf61e68af236f802627d8b4e1e6836e683897629588c64b39ffe9f8896625790ee43c86f60c894e25d582c281582da674a77e81a4c13295836e00989f626b8dbe895897688b92ce3409ffe1368c822c64a5700989f60db89ae36f8dc630494e6295a25625da22e0c892d12bcccbe8ae8cb9295c0263718c1253989f60db89ae36f8a568c3a0f6839964a2c28c262bc887a218966259d9a6a019a075309e30e59290f643e832269a8c6e4b4821e08d809a79d96863b89661295ca360098dc6286836e5838c263358a5a37c821e08d968629589021908eee39da31a58b4df3009836e3718c1253990f643e8a1a27d89ae36fa12a7ff82a26838d3e098809a5928b0a0c892d2035a19e99c96623ae9685309c36e36fa78684a8dc628d80260db8dbe9e18cf658382365a19ffa58b8cda19085827d14c130098dc643d90fa27d836e26b8dbe097962e7ff8c820ac95ea0158f0a58384da28d9f2e0dd8c129e18cf67fea7a1304d62e2dba7a1136e2568938b5233fa37a380436f009836e13689f727d8dc6373969927dd69e3729695136c0260dba7ae30489f63098df21368a3658395ea0dd864e2648dbe29683264b486f2691868a0e3962e776858223188b61839dc259296763a29f9202a87463b0a1cd37cddfa8f34c27309a7ad27dc0260dba7ae30980260dba7ae3048dc627d8b4e37c9dfa9684df30db8dc657980269eb8a3659180aa1938992582824a3c18e8a37ba5a23c0a1fa5a0821e85b49f7371a7ae3048a36193899236f879a335806e30995e627d96822848222240831e3b794e239e9dfa5828d67092a72127dcdc65798a3636f88e22678d3e2598d02582a6420dd89f5309cdbe32084d9304e7ae304962e8f3969e36fa24e3358b5277e8c825838626191899e8409685304cdbe8938cd62d48992371962a1368d5277e8c821bd960a9cb862619c824a33c8646160899e185959a5a08e7e26ea1e9136e7aa8f3436f0098dbe5a4968e4fa8d4a370968a13694da091836e28da24e2d48c128af9622580a61a0af867a1608cf21919599304c4da53680265a495de1ac8dbe5a38dc25a2836e28da24e3358b524fa82463528626267967a1bd8a2285886723b792ba5888e1e3dd82be0be8d7e0c681522e692c659a88b632f462734f8d0233f8cf63808ade8dd8ce628ba42d0dbd3ea19384da53682465a380265a48d4a36f836e1bd86f219c868a1ad962258082be1608cf2566436f4fa84da53682465a380265a48dc25a295de1898c260db9679189c4da53680265a495de1ac93ea19383a25a38dc25a290e24378dbe2678a2e3048e363898e1a34f806e3378ce22ca8aa635986266538f66690462723883a24a586260e58df2025987a25e52970e88ece6308f672388f713b3da1667a83a66734d67577864e0e880265a496026468d65389c02626788e2577864e0e896922598d023894e37009899e23895de19383a25a39692370968a36f9a0e8c38966389d6029908d671b699e5304cdbe02680aa027963e4b19a0e2d388c689e436f193a1620888ede3bb8e7a0db8f060a5960202aa30e58f44db4fa8dbe77e8c821368c1228d44db009969277e960236f968e370968a32095de1aa8cf20928d4a89386f619c9f92588864616086167a38e7e3a095923e386621368d99320c6c21bc4c13580864a0e880265a48cf20928a525a38d4a57786aa0dda72239f8e825648b223e3a162366967a238899e990962219e858219884da7694c0b39a8e7d2ffc6aa1a595d12cfc59618d4af34b4889659249570c793e522ce2fa5a64833940a4fe4e344eb0c793ed048e2363cb402700984ea2bc90ee43c8dbe33e812253886ca8efa2c9048c1225a589564b38b3e58a8cfa43b90f223c8dbe0c793f247a936e)) (q (ReplayFast.packedGroup 6 0x5674ebb50695aa0d3864675b4eb70b086c21b2868a0b38f9a2d9882e39dce7614f96dd39dccf28608f8a2c88d764ffa1625b34d7733ca1823e299a231087da501482f134867e14f8dc6503970e5be95a20d386462628222336a48514fd71a5068a222628222336864666344d35b78dc65b442d3260a3090b3c0260b384d20b4868a1b286c257a93ce1f695d10dae5aa05ea4150b4c4d20da82ce17e82d242aa10a14f8dd620ba1e65748d4e5778a1a4f3899200982c284b9a5a576a06219c8d7514fce762ff95e90b4ca5205da4c68f0853e27e82d225689760248a7e2c084461524e774f395ea57480261f6453f05da4c614f854e0b4a159134c36a28d85fa1328e769a384d20dd864277544d31348dd61aa868e58b44d328d8e7617e836a132a68e0dd802677d868e1aa962e0099df6132830e8199d9e1349dbd39dca360b3868a1b28eb61908e753adc0264f5962e092a7223a08f8e88a856139dc6ca39d8a360dd84ca00985fa3ad9dea377a64e5a64eb7691838d39dc68a28d83760098f3a3e38e82389c582183436b28d82ce38983420cf85fa0da837642981761b0853d389cdd643d8ffa092802642d8f3a3e3996e3a0a722429436b0cf8346009a3e677442cf28d802617e825e8f082ce26b9ffe37782b20359f2e0da8e7688d833a38990a539dca360098a7642a8366389c37673988b30f39dbd0daca360099dea7b583be0e99fa20da9d6d0b3c56228d825e81fa7b67ff89ae8f085fa2da8e265a490f643e962e22c82ce2e14e27097a07e33c8bfe3528e7643890ea38990c139dc25e81f8cf288d8d4a43790e642f8e272869da135fc25e8714d432fa9361309c86e2fa8825300c6961f6ccf21f64b331aaa6012c6c3aa7b14a57340a25127dc8be08047c71af8d123758b3236b456320b960a1f1856293d482f15893f220ba4f2538482f5a385624fc80260c982c24b3a4c6579882e5a786ca8f8962a17e868e16285823759f6920bc2c293195e615893f20098cf21aa962a1f6cf3a1d6cf8e3a0861b0928582420456343c90ee009968e18692ce1d689822848562538825e1f6960a58aa056853a0aa1a2969e33c8d528c2887259ca1ee061976d1f6c5621f1ddfa53845635a3861a158475b18692ce5a38b1a5d59681186c61a58287da1f18cd6186960a099968e1d68f162c8882e8d6475b1d6964600987c6335968e2638a12869965e23c90f2928a17e56196722139696892a4e120bc21e7ff47c7186960a1f187db82896811f1d68e1d6964600987c6597887a9ec47c723c861a582875a43c90ee28c826626b8c6e69a8d0283980be0359e76089957a34e86de7be93322af8d41186d68e1d69646263861a53890f243b80261f19682284882e597962a1a487da47a969e33c8d52768a5825a5884e79d82091f6c0265a3875a59190ee43c87c65a0882e5978a1217e8cd67e487da3b78f12948a4a21c3a07659c47db00990ee43c962a26b861a5388e1e55c9f5a3ce81425a79a5e30a8dd628d87da579482f284898e21ea5ba9ec47c7877a5691d6c0265a389aa03ba26e08790ee99e96821d6861a53890f2885a14a99d96728b9969621ba17e3c48f162c8a35a33591ea0bd969d1d6c0ee08c82a1186c25e43c90ee16be2367ff43af55c8eca2fa88768cb436f1b59d9508ae42e8dd4207991a32a33da785020cbf620b40272958a36081968e0099692352836e26b8dbe08aa7868398cea580864202094da1ab96220949595020c36e36f822a9e18cf684a89ae8399ffa08196022958a360208c82588a79e577422b00982065a4836e08a9a6a5809ffe09794da1ab8cf227d82a2935825a0908a5628d968e3528b6219085ae7ce962108ac02627d8d1a33582065a39692370968a2d3963e2ce8a5628d808236f836e26b8f02087a37a1bd86f263086721a2a77a304960233c864230992c608a82b23b382420eb861a08d9679186ca228a443af1908ede3bb8e7a39d83ae186422b2cea77a0878d1a3358b4e58f968e35290e243789ae015829a3d6897a1d688b608a8cde59e8a2226189023b792ba55c8f763668d7e2f9a67d08ac8b62a98ce61f18c0208a81722104c2763081a6029a19a3b34c130998b6e18e49f70db802636f98ee84a821e1e68cd6081a0f65808cf633a8a5628d968e5a48dc25a28d4a1bc868a19089f62b38cae2f98d9a3e28e6a8fd4a5702082065a380265a48dc25a2836e36fa24e2d4840e8dea261020c2065a380265a48dc25a2836e36f8082895a24e2d48d0233da2621bc84da14c8cae2b389f708d8ce5020cdbe009836e26b82065a39692370968a3c080821dac2660ac99467f440830208dbe009836e26b82065a39692370968a3c08e25020cdbe009836e26b82065a39692370968a3c08081081c0260db89ae36f89f6295969e3048c263c082061da808363ba0f625d839a02082b11dac20636f89ae3c0876a6518e270e6987225bc2620ac476b36f89ae3c083927f4a271081ca3659182061da92ce) (ReplayFast.packedGroup 6 0x11880ce5b5972e37187da88a94123e29756668a2da5c4446312e8b6604886ba1b08dce17a96a24b5889e18996b25d58461189ca1a9eea2d917acb6612e8dce28681221b086ca1a285ea189975619292da5b796ce2278d4a398464b1a286ca1b0812212e8b6637385ea189825e81597562868d4e19e89ae7ff821e08c8226883a74a01e971a448911e01080ba06189c67f296fd189cdce286941a4ff9222354a22a33c867a2278f8a768a30a668898269ea3b25028cd618945eb2d981221b0864a2d981221b086ca1a287da17a4b6712e82061ae86c21b2868a5ad96d25c9971e3708b66288970e5d587da5034b671a284ba1b286c25c982065c78dc21ae96b633ca1823e299a25b4a2ea577a2ae5be891f19ea3b120bc642185464b0c992d9189d406245940112ec4ba04886c25c892ea0c9975650544bb08186c25ca86c21b2973204886ba1b0868a12e8dca5b692ea5af97163548cf2260a35116bc326039436b6c89ace1149b01081c2060da453f336a359118c3264fe420737786f608186c21b296de04892da19c96da3528dc60c993fe61f9756087a74a5b3420737781221ae86c214f86864ba96be15885820c9941661f8206136823211895a514fc6ca1b086ba048853e61f821e353867216b96c237197569d296b116bc6ba1b286c2048853e61f8b6a26b825e0ac805619c8dde16ba0563b68686160a06656aa07257aa45a1909e1d16bc9ae09782b23718f3a3e299a29c18cd61e6a24e2d3a1e2140453f377868a14f85ae48893fa5068dc61a18b6a7ac858291445ef6689a7914fc68a14f868a16bc5ae0c992d516bc5ae17ac3264bb45af37187d914fca1a19c93fa5068dc61a18f3a4f38f8a35d99a29c1a2da335891e502436b1b096d21ae96b637785820da940e09789ae7ff86f60ac820601596b63778eda1a195a2577846381ca4650dac6c25b486ba5ad86ca5c98cf235481221a2861a3a08f8e3668be65ad861a39f99a2191824a0a085824b88dde1bd86721a1959a5c889ba0da8b522ce8b4e646810a56880520278ecd0dac79a85d8cad048c6ba1b086ca1a2836a048853e5ad91265b4912a5c98cf216b8dde1868e7e6918b22858970e267a4121a184622d4862689345af1b286c20da97265b486ba5ad853e048868a5c78dc21f6453f0da84bb1b09721048c6c2048940e0dac1221b086ca1a2836a12e8a1a14f93fe50690064008d4e160867a371a22a3e2959266886628b68d7a106940a2e6815e4818d764f3453f1b286c2048836a12e85ae5b785ea36f8dce5cba5061a184620098b52893853e267862517ac6ca1b085ae12e836a5b78646691867a1608d4e44f913a26486ba3a8971a267a4121b79f4a2da9f9255d45af0da84ba371868a88a8f960438f8a2c88cf23528992286a30a21386c285887da5b3910a441815e8fe96c697c96c912ec1221b094161b286c25cc86c20da84ba1a287da5b644bb941836a09286721918dbe0da86ba1b086ca1a296da5cc858233c8dca41586165ca80261188e7e8938e6a5648cd67e4866217b84527a3436b1ae86c21b296c20da8dc65af436b04886ba1b093fa26486ca5b096a2354910243f84ba286867a3a896b20b09a46904a12e05786865aa95ce0da8e5e31044bb1ae86c25af436b44090fe297a5f2213836a5ab412309781227ff83e288d41231b091061ae90fe0d1825e35f89ae42181222e182b207ca055048c25e81f86c212e8122449912a5ba970221495ae5be412309786c281f84ba21386ba048820a03a85ae21884625ab45af1b086ba11896a512ec25e96a4123213825e68c86c2080817a12e85ae44a812116bc6c24494123213820a048829e97344bb213820a035a07e16b85ea44596e63c3889221e97065bc8bc612e880117ac84e08280d681f85ea218886e44396ee3c384bb3a984ba1ce45eb2138856218886e5b88e4e5bb45af444886244644d30b08f99118c6c20b384d21189086441833a0d1a461134c6c21b282ce29d803600f8a9a2a4801a422836610e9c9a0f8900619284d25d2a6a62c48bde0b6a4ba72844d31b0910a00f8a9a726a795118c46209785ad118c2c21b0868a0b384d220b8cf2118a12e5b69416569971619d8582191861a0d3822230285e9118c4d21b096da134882e33c85fa1b082c21a282ce81c846219c9416569864618685820d38e7e74d9d12564858e2da866229c8a8e84e845e1168bde6b7446381c84d20b086c20b38b661189416569971619d834e0889c25118c2c22d9a07217e86c20b3a36e2da843a160846120bc6c21b29731134c2c21b086ca0b38eb61a2a12e1348e76134868a3e6a13a1b780623ae44d317e8012162a12e134882e14fa13a371940e5688062192834e1609d353adda460b086c21b2868a0b385fa3ad86de81c8eba1348ed250695aa14f8646160834e28b9d362da82e13b4c5fa0e38dc2371940e568971e192834e7449c2273583ba2d381066734ebb3ae8ed24ef86429b74ed319187da75b834e))) (q (q (ReplayFast.packedGroup 6 0xd802a3b986564168856285a30a3719071195cdde08186f1194d1ba8fc45ef144834a3f7906665b9129144c4f614485ee0c78cf209186a235491fa1919595188cf9e3b9857117bc31e45545131a884f60d2801a2a4803629d831e44a99061ad868611190e282484d913dc34a361819a2a48a863e9900613d8c32377996e3fc8512651900913dc19a40184f6402851265b8ff1144c19a4098d5217c82be40d8a1a371958a3e28f960438e2a9289f5a405814214489f6406451328f87ae249a5f113dc19a17c86b613d8bea863902d13dc19a1b38ff21a886b60669026a0686b63548d927f58f8a3779906668903640b86869d98ffd0d2cd8606685f22a48a86132869e2fd8c46194834a40985ee29484f6050851209d8e4e3988d762698dbe40890162188825144cbf61a784ca2a6803e2a1802a164900a0e78cf252e8f923948512188858277346231339eaa1809ecd144ca9200d84ca112851278e860279244f72a48036132844a2a6803e2a1802a7ee8592402839e18884f61609e3913dc4f61359db9188dbe26f584ce6fc45ef2a18a921328c4600d844a06685f200a8ff206881521fe9c0a6f8841e3ff9bf21339bd61889bf61958686701434b3618a862a484ca311803617c819a00a834a06885ed1feca9200d84ca1128a8600a839e1b69c0a77c84f679a45ef2fd8a9200d84ca11285ee0a29bfe79284d67b345ef2fd8a9200d84ca11285ee7149bb61359c7517bc34a9d18bf63618a922a68d5e17b906647e815262c88e619e9c0517bc69e35487020c78c122868dc646fa4c233585ee3e2434b77e869e0d291561a78d524598dc6273914a8ab8b11194c7fa1948fad1fec19a8ad465377e819a3e9869e17c8fc60d2ccf21d694b90ccc34a0cc44db2d99d1a73e845a6b5419b00f8a9a13685fa16483e226b87020068a9229d8b0e06686868248ce647a8d5e1c590821fe88e619447fb00f8a9a17e85922598d361b7858264c47170978e75066d1c2136871639a803e2a685fa164819a3a9858212e419b2a48a860f884da1c58e6a47a8c3200f8a9a17e859226ba20e16084ba06685df1b686e112ec5aa3ae85de74e419b00a8036066801a2a68a76824835e0ff901e15188d612987fa466a7a612e9f763159f713aec5aa1729d3939ac7023d047171c08b0e2a689ae29d871625d92dd1c5ca921ec8a860f884da39a8c321c08b0e00f8a9a17e859226b85f229d9ffe39d8eba1b68d5e3398d3a25988e61c590831a4869641e47172a48036112a7a61c59e6a7d986567ed4ebb7ff8a921ec87022c389ae2a68a763ae8d5e3398d3a25986e2239c70a239905f0b5a0b93aec3e239d87022c385f20068a9a00f803629d802a339879a36f8eba4198fae41c90623d9c8721894ebb00a83e200d8e760668a921ec8a861368e6a30c85f23ae901e23585721fe919a9e99fe246b8bea7c28c6a7f94ebb1b785fa0068a9200d8a8629d802a0e6835e151844615c84c539dc03600a8e7539ac7022c38a9a29d8dde3398799136c3e226b85f22a488e61c180362a1802a39a8f66136a2f69478d0239386b63c3819a1128c4640788d63aea49a218887221b9339407c0f62d6a5453aed96a62b99161c585064b944db17c801a2a4803e00d8a8600a91563f1887213680ce0c8a4da9ed825e1b0820630ca03a06787163ae44db0068a9200f80362a1802a3778b529da8322936987e1b086f63808c4613684ae32b4f670f88f664558fc6006803e00d802a4074f0f377a255249c9263bd4e6b39a91563c38f6539ac3e2006803e00d802a39a8f663f1901f0c8a14e9364fcf3758d1d3d9ca9a00f82663408b3d39ac01a00f803600a8f0e3f18322936825e39a4f0f2a6803e2a1802a0998d021ad839694f4f0b26ba5163c280cd304c01a00f803600a90711dacdde26b8d0269a876a304a0e53c2cdde26ba25625da22d3bbd1ba1894edb678a17d3b4c24a8a18f393aec8d686c4eb73548bea3644e7f2358bb11fec7021c28a321fe4d772678d0295b4c0b917a54a16885b675a45f3302914e17c91ce39fa7460f89dfa35d4e7f302914e39f9a6a4074ea7101a68539fca762a685f233991ca4748cda006822239f9c32973a09135dcd764174e7f17c91ca4748cda29d8a9a3398222729803e1659c91302c5f2472801a2a6803e29d8c0a407823e08886464748ce63369ca5302c03600a91ce0f88c0a417825e39de14e39ae0561b0819d398c6ba1bc45f31c08b0e47385f24078a2e0c79a5a4174e4f3408e4d17cd1ce26785f24538d023938c0a41745f345e85821c091d2353803e2a685fa16486724738a1a0068a9200d8a761a18b0e28b91be4348446824901e9498cd6191821e17ca46a39b8b9a8c84e4f294827695b4d7f0879a6935dc3223f34c0b0c7832240783e23f34b8703782092d9cb6611f84667824b676ca84526c2464b2dfa4c917acade9d744bb7b09ede16685c67a7a64671a44632a3a60a12d420712e8b6628682061ae86c21b2868a) (ReplayFast.packedGroup 6 0x1bb8baa088984d028c12675399ee0b08a5280189622828a321118a8e8f885960d0a066064809e09c8a6e339849685381762d48b5a235932e37c879e0288cda51d82221bb40a303997ce02894691e7df7a72f85a27e7478f0a19ca51c7da5266e85a268e471786e923e220945d1bbcdf20a49c9d1bac6ce1f987ea72c46cf6a99ab61699aa10c5c68618881261118b7e17ca0667538eb267b8316377819205d8a5232d8cae0b0a0062588a0a2d38a3223343171a1862204984462df8a8e29b85f2819819275381763ac99ee28da3e22949dfa0b0a006164896225d80522828dba28c88d20c586ce07b81da6b19a9e16d9b1d1b3c6ce0759d1e1269f051b3db326b684826e543174a392a64a4929e4a683164a8465f07881ca6cc462317c8491182c806235871e20245f31a182061b086ba1b7a5fe10fa06610ea47629b8a8e003802e16484e6824855d139c5f213984821269aee6cf850a6a044e71399db67c8850a6fb44e711f9af61399ba117cc02672a455f157860a17c802673984e6763460b7339d2a1429bb917cc48e6af84e66b8455f7499ce21389bc514dc2021e381f514ad2a64a68dc64a844fb14a992509dc6d630b8192581a7fa367a2cd067c9ae883409f067809e460419f09d819e027919613dc6ca37586f1067c19e09d84fa17c809e14d8856157a55a13d455f2fa8bf646286ce44245373719191144c856285892e24e8a5e884a12513ec09e45d42770278276414831e0f8901113dca161eb9e264d88d8a3c4892e297431728587ae3529e5d066ccf2066427f2fa8cf2362419f06782770278fca09d832640442770278fca1c58322414419f3b9809e067834a45c419f17c809e462886e2a68aa229d8a922a191ba0f8901213d91960678eca3c4a49e464419f1d1819e21b8a9a2a88a762a48a8646e899220aa18a05089c226fa1f24519fba1889051067cbe62fc8bea44291961b18fcd066cbea5ae412328aa52503fc99a90840fb7629baa1199e81027c5f2048809e21c8512069819a006803600a80fa03f860a40582763fd80a60c5819e401814e157999909dc60a09d8122069819a006802a03e80fe17c809e21c85122a480362a1827e112900614d814e0e784f909fc60a1448cfa293827695b899e048819a17c809e21ca31209f460b0488326027453733e8a9a00f86be2cf44fb00d802a0678a922a1a53a2358c3a6f79bd213e9c1109dc19a048851202780fa33e8dd609d895a34f83262f981a6006802a03f8dd617c88722a48a9a2a88a8629d903640585362d488d640b8bb246e9f1292781ba3c48eca5e1453740581a6006802a03f8a8629d8b5e3fda31232680a60e5804638d40fb1448dd633e8a4e06689a695b80fa09d427f2a48a9a2a88a8629d903640b8eee408427700f802a9bb8db61b2827d03ec51233e8a4e269a56e375a0d63358122069a2e61c18702066802a006a51203e879e2c285f202788722a48a9a2a88a8629d8be630e86c636b8d460c9903640b8ff628691ba15b8c8a3d299a21ba409f1448cfa04881a6066801a2a48a9a00f8aa22a18a7600a902637586ee1b2a3b63478a0609d859214d89a68b991f246e809e8a980f9027c9a645587021c18a8600a879e2d6909a0e6809e67e9a661829a3d14dc122069851233e85f206686ee1b28dd6347a3b628182764559026006803600a80fe468886a0288316067912a053868e66743178c48e7d09dc03600a827618f831614d819d195ddfa19745ef260a1a5144c5f2066812214481a62a48a9a17b8d5e19587da283a2ee94247db066902604881a6942867a8bb9dfa28b91564758a66191858233682228e646ef069a509195c1a621c8dc68ad83263fc86268bb8a2e40845ef47e819a048832640d451340e8326480412304885123fa8dd60668fa617b8fae194c6ca1bc45ef0c78fdd144c12206685f2144903a48089924848a1a17b905636f8dde482886e2978f16668865224791c5194e2ae19445ef4848a9229d90fa2c48bde4718bae2a6803e16585ee45b9dfa194c31e41e45ef19185827d04513375905613d8a7606685120068a9a00f859682485ee9798cfa293801a2a6803e29d86ca1af8d62267823e3398497302a45e16985ba12545ef2a48a762f78cfa3758a4e1c0801a2a6803e2a88a8630e8fe69bb8db61b28d6226789a608f8ce646688ca7fb9cba46e91dd144cdd6a0444f73758ee613da42a1b18b121a186ed13dcdd688c8b1228186863e6434b1c0870a28ca54d048c5f2006803e00d802a0d2851217b84f61948122195904693699061bc868641c8dde2c48a1a41ba7be416465765b9dfa44046533f19dfa3eb4123006803e00d802a04890461ada4d913dc34a14484f617b86523eb8fc219586cf3778c81195c34a14484f617b86521a58a922a68aa22a18a761b38fe1194c69633c899235485f22a48a9a2a88a8629d8656194996e44b86cf46e87d9194ca922a68aa22a18a7641b86522868c11195c69633c8d52006803e)) (q (ReplayFast.packedGroup 4 0x93247db260a6b51ebc9ee3d7479f2e28aa91e3c00a882455f371a705139ca228b644032bd84023b898710fcca6a2a08cfe2cd8e2233943df22e8dde3d843d770e84666a743cb0868f290eec3ba0ed8ecd0f1dd661239acd0f0c3c20f183f20fa83e667d43c70f099ea76983ee77743c30f083c60ee83be69243c70f09a160f29ec50f0c3b60f183c268943b30f583b270883b60f19d210f5c4e60f583ce0f79db1139dcd673383ea73743b30e983b22c6418b2948a0a258830901ad76285b8686062806a0e880a2125855e13986eb2df8de5157c6de1ba44e706286f208186c2819a476139855d1c5dc367069a9670b848e00946ef21593591bac31611186232a38a6e33945f3912923e524888e51b43170d0800e00d8126254418b0d0818a10e84461b08a8e8f88595062c01e003802e00d8e1616240a3014a07229b800e111406b1a199ee0d08a5217ca3e2188a066049819206281767538446027a4de29b8a8e2df831616582c2801827285389623398a0a1258a3201a805a10480a284888ce1bb871e1e78716693878e0a386e91bbc49623386ee1c59a4e1ba87de1f985d66db46ef2d48df21bb8cda19780e51bbc5621bb949e5228baa72e46ef1589a4e) (ReplayFast.packedGroup 2 0x1169cf121ac47e1199e0120ac206853411f141811d1bfc04e1bf465f1a4a0d102bc04a02b41e7079865d209c8be2e1430f1b2830d1fecd1236a479733e936d17bc34a1e544a728585ed10ac4a610a47eb2dca3a91f9cc3602747df12aa6b11c9c1322e4451b28a872504fc51a04f8a7e))))) (ReplayFast.packedGroup 1 0x4bb12e9d3a16a44bb75584b9239e70a23648cf176861217085ca70c486b79c9b2d0dac36a21a9d12))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,7154040715702963204),(9,45154860),(12,55933067),(14,9023791439125193),(17,14315832778760),(20,30646816933),(25,32935873173),(26,13010975932052),(27,32928518309),(32,6021282956211412494),(34,12530342776463),(36,2273100658525699920039),(39,105667),(40,23130362021),(43,9291426235685385),(45,7516303142908893722),(46,1182883746090186468890),(49,3970499860182942865),(51,32260022326),(54,4620674625356525218),(56,3500750622851404937),(57,28491950096),(62,4620001234596714541),(63,32805065412),(66,13766483845257),(67,220001),(70,156429),(71,2002345645007969798),(72,28642216084),(79,11842745355919),(87,7508384828440209),(92,3735817411837107844),(96,3500961729889246852),(98,8811238468959898),(102,1807026913035716776464951),(103,41759368),(106,29976250409),(109,18266202639),(121,54534665),(127,8460704588861608),(129,50150958),(138,8635318493599909),(155,16937521868454),(156,14663332742303),(157,17551295594138),(159,6886012574027259447),(168,40183944),(169,27017947271),(173,13479879285156878),(177,14589372738185),(179,6063278250028588),(180,605636479971047366762558),(183,96404),(187,55933061),(189,7444458926604590623),(190,10066995192540174),(192,22279223282185),(193,21381065870),(194,25543128214),(195,34426666638),(196,576701642920025920130074),(197,25546276491),(203,2021313870263504390),(204,16243074091053),(205,13414054901096525),(210,27567425169),(214,16315023723140),(215,30645766788),(216,31853726340),(217,15691170269828),(218,22860034093),(219,34271477393),(222,30646815381),(223,32125832847),(225,12048634290823),(227,12530342776454),(228,15829952975015),(229,15828877659782),(230,15829951401606),(231,15829952974470),(235,7444458926604319761),(236,31182112809),(238,5851894027407911),(240,31182098473),(241,8314789336209956),(242,64317083),(244,15965241806889),(245,5991520191924756),(247,32408443593),(248,51196561),(252,34424082089),(253,2731128867670863398920),(256,31322885769),(264,10387092936347664),(265,6415535634980488),(266,32274470565),(270,23399061130),(271,31452649643),(272,16103756617354),(273,31452124810),(274,31452649098),(280,4385957131157330596),(286,31724750893),(292,49888910),(293,32795871380),(297,4511584128113225),(301,8319617449155236),(302,32798500004),(308,53835935),(310,13079560617005),(311,25544123439),(313,26130613840443),(314,4329517814693255199),(315,8601367571130415),(317,130719),(318,62740111),(319,17209454057099),(320,7048439326118534),(324,4511792034520653),(326,60140237),(330,8948394743844880),(333,4203276292079553668),(335,23381424777748),(343,13378805574976060),(344,45152300),(348,32274482719),(349,51728549),(354,47802002),(355,63532211),(356,32528492178),(357,63530642),(363,14587881891865),(374,16792828323896),(375,17480027823262),(376,6130962631278638),(378,32939009701),(379,14664815953041),(380,8458288513458712),(386,2217868441639023353989),(387,10911423485731878),(388,16792828277269),(390,10915272582786585),(392,64345812),(393,4512202603405371),(394,12530075127439),(395,25549431974),(396,8811239547181722),(402,16309646347919),(404,67239583),(405,32253993014),(407,4472477235042847),(408,11052161512006698),(409,6733157864130703),(425,4582072751254175263),(435,16791481886732),(441,34409115311),(442,16868134967467),(443,2217325329197302061584),(446,17484601198234),(447,1894190602793263113),(453,4620001372040874004),(455,8597238756468744),(456,55939717),(457,27291900075),(459,14595962014377),(460,14595962014396),(461,8178469798251177),(462,15696547383940),(463,201485),(467,4439684908055106198),(468,8670639898832007),(469,8458639104904839),(470,13483731745271321),(474,16592312029337),(475,5916082302006888456),(479,2273154701721233339030),(483,8174409967804551),(484,8495405637407428),(485,34426702489),(486,67234024),(487,4512023977606601899),(488,2310249450928633876),(489,13839371951271),(491,4439154454211930761),(492,66965657),(497,17550495280802),(498,7297136859622022),(502,2027928063066935140857941),(503,31859234459),(505,17487010552974),(506,32140284588),(507,1797563733255743338486340),(508,2310120247737570400922),(510,9024747328854187),(512,31730014916),(515,16448427742887),(520,11759150178276422),(521,27567399557),(522,41759278),(523,5588619561848558102),(524,6062590115496492),(525,8142874722520726),(526,16383207118022),(527,14321487285390),(528,16383207117966),(529,16589228957329),(530,16383071587470),(538,8598475693645836),(556,4617535427948334117),(563,16792828323901),(569,4331774300477556880),(574,11970670340647492),(575,1607637500245367379241492),(576,11970670340647444),(577,8636831934535845),(578,26757124263),(581,32805067465),(582,3970782161138690185),(583,13378874293656123),(584,16796194261652),(593,7588219999861902358),(596,6838846670838916),(597,3825114654411085855),(603,29031207047),(621,13378874294458428),(626,3396511158398367326225),(653,23129511976),(661,17624589233833),(663,12393708111573072),(664,24754071572520),(685,3753896878814827056),(686,32677140652),(696,15764327856301),(697,6489096157701104168),(700,1211189913743505406133410),(703,32130567823),(705,8953355323399339),(707,55937177),(711,7259959083209865),(712,213845),(713,181077),(716,1182883607760434654767),(719,8672011196640402),(720,48055961),(728,32931145362),(730,47802005),(731,64317077),(736,4530145099213014178),(741,8812479994763946),(752,1182846133996286138906),(758,32274487468),(760,24474638501),(767,6133917555650092),(768,8813154168345),(775,8601358593561),(776,2365785724841891552930),(777,2310319202811289102),(778,17549550765209),(783,17487022103726),(784,13378874284209709),(795,48050824),(798,6062582573052433),(800,67198623),(827,3534861739570479020109),(833,11565311006345),(834,13081306016914),(835,7444104811786046486),(839,34426707134),(841,27025822361),(844,16731107346604),(848,3811562971044455161421),(856,4439367833563511960),(857,10915890115400217),(860,8530729726726818),(863,48050709),(864,1182847721010469317140),(867,13414054902149200),(868,13449243308645438),(869,13449243307596862),(870,13449173917031486),(875,17626477227198),(876,17626477223102),(888,4511425704497862283),(889,16868142848172),(890,7732335187937758230),(891,219929),(893,61695643),(895,185097),(896,8178604277584548),(897,32930355365),(898,13766481745545),(899,7085412153373329),(900,207631),(902,34424350933),(903,211743),(905,10911423888649766),(906,219935),(908,6849983777411741756),(911,188199),(912,217897),(913,13449243308617247),(914,28637738137),(916,217903),(917,171823),(918,29039080084),(919,195425),(923,215861),(926,211767),(928,215863),(930,2365641434630413452450),(931,196407),(932,211771),(933,1182883855491456064026),(936,2310249451334432793),(937,61164169),(938,8988604112405666),(939,22348889886760),(940,32123213455),(941,6886012572810378299),(942,16792832002105),(943,215881),(944,219977),(945,213837),(946,211791),(948,605635974511324186832409),(949,217935),(950,26336764930640),(954,219989),(956,7444104398663094806),(957,7516303143849202714),(958,7444245549811274778),(959,7732475925962986522),(960,34423033560),(961,5588935808879710742),(962,11634164949046),(963,33080824473),(968,16797136956100),(969,3029666934715924386372),(970,64317074),(971,29032788628),(972,16589230805679),(973,12527378392600),(974,26268053304887),(975,196477),(979,217969),(980,6838365632402564),(982,4439367835569164935),(985,2310247732943287825),(987,66943135),(988,305071053644831503630492315785),(991,6867782594183586842),(992,14539958843403326),(993,32810053815),(998,53835930),(1011,66968766),(1012,3501489495472943766),(1013,4602308243673931426),(1045,131245),(1047,8811376984816277),(1055,17626461465779),(1100,4367733418490394670),(1101,14179607584389),(1110,2180107296821870860808),(1111,22186109061),(1127,2310249454021945876),(1129,16040144767620),(1130,8601229847459891),(1135,64072388),(1136,123580),(1146,66971801),(1153,61954730),(1166,49372831),(1179,6903916944181451290),(1184,6886012574027243039),(1198,215893),(1200,6904026833880381499),(1215,8672016708249767),(1217,310085877745176252183247889),(1221,4330926565714339917),(1228,25549431958),(1241,8988607604163746),(1242,17625256383129),(1250,11566118412328),(1262,3429010225679064615),(1291,4620281530726521417),(1322,605636407630808374082574),(1323,4581790868246912040),(1324,8948396605595176),(1326,13449173369910831),(1342,4584113445245607982),(1347,6885977045511994415),(1349,4582071654166348342),(1372,211839),(1373,32805857940),(1375,34426713247),(1376,7226149640153233),(1377,12393710260369481),(1378,13449243309403679),(1379,6128983214411520585),(1380,213819),(1387,7226149641728657),(1397,1607970815255061748780),(1420,7191378908192300),(1474,3717096917742968366),(1487,1182883607762180018735),(1493,55918233),(1496,53821076),(1501,605636028695670863459895),(1504,605636478632801720622606),(1505,11759150042456590),(1522,7262026296771153),(1526,4330928912239732817),(1528,8458432946422353),(1563,29973614633),(1564,31320526473),(1567,41759380),(1576,17622161227821),(1584,29974153257),(1595,34424344729),(1600,16378768200327),(1601,49376943),(1610,16247741766157),(1617,67202735),(1618,8105004642684569),(1621,2236333553466789681826),(1627,45956753),(1640,213885),(1644,8177645703238280),(1647,2217814751798360351369),(1652,6836921314907270),(1653,13449174318341663),(1656,196449),(1659,53303467),(1660,2364612248773882307631),(1663,16309915047562),(1666,63530651),(1667,34424349385),(1671,26486067365),(1681,41755271),(1683,16237696440345),(1686,57768095),(1687,22722978446),(1688,3500503851210183302),(1690,48050836),(1691,17478126173727),(1693,48053914),(1694,13378874294450235),(1695,8354875116201114),(1716,6733157594376847),(1747,7048439730082438),(1824,14389802781321),(1826,12254093533205),(1834,17616115662885),(1853,34423823077),(1861,10351221367918095),(1875,33733826186),(1880,16655527532197),(1884,8636831934548116),(1885,32400841389),(1889,8601226628323876),(1896,1173570164832963957310),(1905,3429150701311779878),(1918,93855),(1923,8317003665267213),(1947,20218434833935),(1953,3500680253165605508),(1964,17616121954352),(1995,12530342776457),(1997,55933081),(1998,577218187818277472583190),(2003,3429362627613847071),(2004,3753621794744725037),(2006,19661703626254),(2020,64318643),(2040,4295746327935242320),(2042,11759356201950734),(2046,32528492181),(2047,40184980),(2048,31586339477),(2049,49888918),(2050,8706509853774489),(2051,6021285293481301065),(2052,13081309175465),(2053,31452124827),(2054,40184968),(2056,9776431899150),(2057,16383207117454),(2058,27836912270),(2059,8456770901023286),(2060,130748),(2061,8033879312642705),(2062,27022144150),(2063,13353362459780),(2064,66944188),(2065,51730597),(2066,4602202692570930850),(2067,3500503712831706249),(2068,17271987721866),(2069,41757838),(2070,13449243306257967),(2071,16524545479340),(2073,23399061135),(2075,17209454042763),(2076,23129574020),(2077,27836909713),(2079,27017948305),(2080,6903811391202546714),(2081,31317905573),(2082,28506688165),(2083,27432946341),(2084,30646815364),(2085,30646815371),(2086,16797136145029),(2087,8989294401258658),(2088,55930521),(2089,14252498297486),(2090,66928278),(2091,16930540704391),(2092,32274501292),(2093,15695473642133),(2094,4511425016225936533),(2095,2217886738614036568218),(2096,8177645701663753),(2097,3843903803294813316),(2098,17005177570466),(2099,7588217796536591382),(2101,67233943),(2102,1551209559028920158818886),(2103,4329516096571874860),(2104,196465),(2105,34423812279),(2106,3898442266404268168),(2107,34426710232),(2108,5912387943879447048),(2109,34420649625),(2110,16936186504853),(2111,6626902088117808),(2113,25543128217),(2114,6838846670840452),(2116,6147422235541944380),(2117,2273154701721233337481),(2118,4620286152143900841),(2119,161567),(2120,16794581553800),(2122,64828052),(2123,55915653),(2124,28494080647),(2126,53818516),(2127,27567399560),(2128,3754221039612924550),(2129,27970056849),(2130,3897946999360131204),(2131,49888921),(2132,63530635),(2133,24070674603),(2135,17626477198519),(2136,45666839065),(2138,55915668),(2140,6020790444393520654),(2142,6637505421474584656),(2143,24206461151824),(2144,13449243309435966),(2145,6836922120737924),(2147,123582),(2148,12006680018595920),(2149,4510276845343252),(2151,7226149638835332),(2152,1912938048735534195343),(2154,16868546303148),(2155,27971127435),(2157,14252096430734),(2159,7047339814490758),(2162,196425),(2164,13449243309436014),(2165,3068225480511735821),(2166,1182631054821037216304),(2167,7508384828437137),(2171,27824829063),(2175,3527064215588527993927),(2176,1182883608859946290238),(2177,16313948932745),(2181,64828040),(2182,41759374),(2183,28507736741),(2184,20574709896),(2185,27835835019),(2186,13449243309407287),(2187,14866129955985),(2188,34426713326),(2189,6836922121267857),(2190,22722979985),(2191,34288816344),(2192,3970641080187719812),(2193,7473339381654148),(2195,34423825065),(2197,17625266868889),(2199,16247379040923),(2200,17624576897684),(2201,16593123120273),(2202,3811453721503374023194),(2203,27017947281),(2204,29039080072),(2205,31998188233),(2207,3898158517912150148),(2208,16247378249867),(2210,1182883853432964804127),(2211,63551667),(2213,27824827531),(2214,34420634260),(2215,9016002874722825),(2219,53828255),(2220,15967526408840),(2224,2236405857767107429538),(2225,13449243306260015),(2228,4620674075600714914),(2229,17626476158639),(2231,16797136160921),(2232,17555867409094),(2233,64611017),(2234,6849983638355867181),(2236,2898338761683737261077),(2239,3500820990655270020),(2240,7047339142091398),(2241,3284754245112639112),(2242,605636479971047367548990),(2243,63279799),(2244,66970287),(2245,8495405637407368),(2246,5552840766824410644),(2247,32399241873),(2249,16103756617349),(2250,32931145365),(2252,23376050819604),(2253,96319),(2254,14592593963652),(2255,29980716206),(2256,8455127417544800),(2257,21246320698),(2258,6414433836384310),(2259,1034911610443835118084),(2261,12526297310736),(2262,23380216818196),(2264,605636407631978352910398),(2265,21388970456631),(2266,16589222912648),(2267,28494080651),(2268,8947708626795616),(2269,32928516740),(2270,32928516757),(2271,8596684682844709),(2272,25277581357),(2273,1755653235342194531885),(2275,8566322521791140),(2276,3429010225277722157),(2277,8596684682582565),(2279,1182846663342821240346),(2280,5569043063127065),(2281,29577259155),(2283,27829026458),(2284,6849983638351935547),(2286,12942660946063),(2289,1792456623611345179782),(2292,4581719811519201836),(2293,15829952974479),(2294,8313688345028621),(2295,2861375151289443315222),(2296,49888915),(2297,12530072970796),(2298,15969947823752),(2299,605636407174237379394619),(2302,27971632785),(2303,2004972976303206110340),(2304,6849983638758520891),(2305,6837403560780425),(2306,3500961728144154244),(2307,2365785303046307806370),(2308,14663336150150),(2310,8388131031955086),(2311,14045646463567),(2313,27961664133),(2317,3735817413582200452),(2318,12393710260367437),(2319,8985368246166148),(2320,12393708110520397),(2321,8494304916230809),(2323,31854776485),(2325,6274522567694890),(2326,12254091696683),(2331,3068222044403683876),(2332,12393711870980176),(2333,32123738283),(2335,4511953608862423211),(2336,9023439096535588),(2338,6697285596246064),(2339,32123213479),(2340,6266673246263851),(2341,23532479111),(2343,12393711870976073),(2344,12393708111568457),(2345,17625265851096),(2346,31328406153),(2347,13766483585673),(2348,16524814698700),(2349,64072345),(2350,16241730312213),(2351,6904026008852144176),(2352,6886012574018337839),(2353,23529862289),(2354,16103487917711),(2356,15829951401609),(2357,31317904009),(2359,6063482661833860),(2360,1959109093269436704913),(2361,6061620638275615),(2362,8949356799213072),(2363,8947295231459871),(2366,6415392532355103),(2369,96385),(2371,17626474052791),(2372,34424328873),(2373,14868013200017),(2374,2272847681100047266448),(2376,23380216818244),(2377,29583837332),(2378,16240628226572),(2379,29046966420),(2380,55937172),(2381,14175569224269),(2382,32390859912),(2384,15969947824776),(2388,31733160643),(2389,8246085729732746),(2391,33065617046),(2392,8314801683179532),(2393,128660),(2394,28641955993),(2396,11842744554628),(2397,57768075),(2398,16507324363821),(2399,7507624615810182),(2400,605636407174237379393055),(2401,5660923447027194394),(2402,1182847508248383995418),(2403,55915125),(2404,2217217242806245169680),(2405,4331843775197945998),(2406,7048441742037636),(2407,605636534014242895994942),(2409,17551291397265),(2410,27824827537),(2411,1809849245807619275002927),(2412,310085840473209537847391761),(2413,14252096430607),(2415,4581226264739986457),(2418,97453),(2419,88724),(2420,16933634019990),(2421,8493755160682129),(2422,9912272829977),(2423,8811377389573274),(2424,32927468164),(2426,31854774916),(2427,14535410447821838),(2428,12393708110519885),(2429,15102904761359949),(2430,3284189568153697305),(2431,31855302827),(2433,10462162876952),(2434,32677944012),(2435,8811240487490714),(2436,3139863276003811864),(2437,3284750387669131793),(2438,17479199915551),(2439,34426713271),(2440,34157226730),(2441,29175148210),(2442,16524543891627),(2443,6622435321336337),(2444,32274487485),(2445,49371811),(2446,31854777994),(2447,4511425704489997978),(2448,4006810749039628455),(2449,63530645),(2450,66713317),(2452,31854774933),(2453,8989227832695505),(2454,6132957785691273),(2455,605617924223379442525210),(2456,1163753587530411975191178),(2458,7587727005259697220),(2459,7519155002404807706),(2462,28641150105),(2464,2143720895761041934984),(2466,28642218649),(2468,16247378778769),(2469,32400286350),(2470,16593123117201),(2471,32400286344),(2472,6363594879812024380),(2473,22845616173),(2474,67239607),(2475,2310249451334432788),(2478,27961668241),(2479,1959073022195156686921),(2480,66970295),(2481,4403828995791024677),(2482,28671616526868),(2483,16317309628629),(2484,32927468181),(2485,23129574037),(2486,55915144),(2488,57775764),(2489,3500961728144150660),(2491,34426707127),(2492,3396511158398367325713),(2493,16383207119502),(2494,16383072346766),(2496,8636419751910090),(2498,4331774299940685968),(2499,2309813790617566261896),(2500,6849983639568040508),(2502,8176613290488468),(2503,6886012574018330143),(2505,4584111933416849944),(2506,8953343619940888),(2508,32390858888),(2509,6849983777409644604),(2510,6849983639568037945),(2511,32946903764),(2512,31317904021),(2514,2310249452542392340),(2515,12942525943940),(2516,32946890917),(2518,8670227447515785),(2519,32943220915),(2520,8672011196653225),(2521,13378666520409645),(2523,31854512772),(2524,11562219528744),(2525,13012050987653),(2526,64342227),(2527,34157226708),(2528,33734351019),(2529,34424350873),(2530,2787442124183145030158),(2531,17552105893538),(2532,49361541),(2534,8947707548320314),(2541,66928281),(2544,2310249452542391828),(2545,12942525406859),(2547,1912865742651465735814),(2549,3284682699118762015),(2550,3396493143999857844241),(2551,13005177253936),(2552,52769415),(2553,4620181422986845839),(2554,1182847508248787709466),(2555,15832234676391),(2556,2787496765994035334158),(2557,17620688266905),(2559,8318177032639689),(2560,49901219),(2561,6062934520283692),(2562,40183955),(2563,3392699689545523247),(2564,67239599),(2566,97409),(2567,4620674626698691737),(2568,8318657665536657)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29605,get4 s29605 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29605 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d91b21e5a2d21af974e30a96f61a691ea33598066038a1a0af9056594841e7e48ce6160a7ea2a38dce296843e602936678b456b0c3953a0c798050dfcba615aa1d90c3ddfa5d386ca375a7b651a8fce5e498060c3907e13e837e1608c8a5bd836e16b51a319e80b936acb5236a519b46d91b226389925f38e0e51a51979af97cd464c4c612ca6ce98a4e473528cf209486ae3918f8a3e399a23a08d6e35ea73a8f7518b1a88eb52fcd18a60f8bf25cc518b2fb97090d8c3b20f0805a0d849f77189ed216f9e8d100c17a22d8201068c63206843eb0fa910612089f50fac59e1699d850edc3da75b9d320fa83b676084027394e233889f4a75485d27e251076b29d0e1239d49388ce2275b85ba7eb4b13916a4552bac36a36e859e1699079108d0d244143bf0ef84e21088ae922cc04e8d343cf1c28b110eac9da27881350e9d18a0f398720ea9ed60e99de90eac3aa22c518b75b9d320f983b6677987273943db0f39d6e74c83e667743cf0f69a560f39a2d0f6c3da8a7483b1c1870a20e809d45ed17a4629b221229b75462c49e1219ec945edeb66da848e7e34eb31c1870a02788b63ac4c0f986950a54886965584b2f3038b2e32e4eb320e8eb2306872620f51770498201203ccae203840d233ca1e233514b58c966a593887a58d4b131c1914a027463f18f9a6e53d869e55840b728f80b511bc46e45d917a1168b1145ed17679684866c45177122848e1179b0545cc4e2766516f84782f9453e07201681f5452c8b620f51471008639342c6b615f9331254de8e74d84827d0463f69b9521060c1822544383099a0120e08d0a18f821284a513f81ca6d63b9512f372a4392a6ca9a0a1828a6814a9b66a8292710446b2a6846944ac43a819812e0c15123016a4d68dd8799447d61e1a894d5446c45a7179c7a1699c61445c05a0fea071444c48e77f510f4439c4279385be787510f4439c561689e3d443c5d61699c3d442c5a643c5107713910370e848e6a650f37859b161239e7d43bc45e6e950d3434845a11d9c71434da9e1179ab142ac37a29ca645426c43e10e8a6e825508b97a8aa12aad0129dda0912a8caaa2a8508708a8f21420c45211f9b1938ddd3278684666d1446b38d846a126a1d511adac611a9af941edae61169d0541bcdca0335047411906e6234ce372a8ce270d50731209b5e1679b7541bd06e120993a167995d41bd922167991d411d92a411905b63d848e6345047167849a64e503b340863d40bc0f62d6841516dd02e40e9c6216d9e8d40ec5ce1679c5d40bdd127229c193f2cfca6ca502716998d5408daea74c845a7424fe32d58fe1407c5ce623501b0f19d11405c48e759501329b8a728548445402deba7bd85a67a550077ac9e521169b7d3fdc3fe8214feb016a0713f9c58e1628a8e00b84453f8c3ca2824fd3120848e65e4fcb6e484826b54fc3920848211f9ba91dce1fe1dc4c8f2278c8d3b6ceda8b14faf373a7253e9cdce1894f9f26097753d8c0629918a720d74f5f167866909bc26e8574f4b52c94ad3d0cbee81689cb83889c93bbcdce5724ee703582a13b8ca2a2678f213b3e4e208ca24539fc25e3f4a10539dc0ea80d840a2b284110adc83a20f8be605082b63664e6b1639f92333a785398e10a397c2c284b40e303882a1393ccd61574e3f081a10538dca9a7499e121199b39388c59e1699d91385e01698f4b4b2d2a00936ecdba3859eae1679d2d385c5d21699d0d37cdb1e1699b4136eded274485ba7a34db77a79ec21699f0d36acdde8938e8a34f4d9f35c8799356e77a34b4d57267897912bcad612b83790cdcdce0cd4d133558d5a812a40d2cfd1aa7d5426f3558d1209ba6ee2c08396008827a2cf4d8b16aa64612e4d770cf8342150431319085821a383760c44d472e89f55347c21e0a89caa3a98ce375b85a2754433722183368ec45779b485752b0c99e2b08ce234b4c9b9a88a5d322c68e4ee9dc5315c6468c64c3b16099f130dce5e35b4c132568bb28354b833558d1e1ec87962e04ac32b18ac23c84c0b00481012fec26681f4bb32b08d3d15dc5762b79d712e1c5228194b6714984a291d48eb2d998c62ec8ea62d998c62e188ea238a7512ecd9122d998c62ec98b62d585a26434963258894a0ac4bb323888ee258894a01882b208f4b932b78d392bacaea745435b01783592d9cb6664441bb2af8ca22d740b301c81ba02c4b87257894a34e4b6723a85ce16798b6991990d2d5c8ea23b85952c6c94a9834aef2bb9e6e38f8bf91d8c7621f8928e2d593292c4c4566e14af7113845e0de9a9911bc46e2bd9afa11c9b252bdc49e11d9e0511bdb3a784846e7b94aab9a9a52a1169e452a8e6a67b24a9b2a6847e123845a7404a9b2a19ade1149b112a1c45e1209ac1299c47e12398f127dc5d29b149cf2628d81270cace9de49bf225889e5f5499b238a5dd249c02a00d8195233c986563461328ca241176c5da22388864cd45db4ca889e5f445ab17688ce1849c261749cad) (ReplayFast.packedGroup 6 0x84488f91b4c6d22f256df3ce80cd52cc73a52c46139579e864f0401784e8016280800a18456db2e98bae550401784e8a02850801618456d73648d963528d5233c97415b3cd5219b56cb1269d19422d89611998cd3b4d08a0da40b70af80b5078ca423b441b707881b680841e307881be0759971391ca2639141cb07281d607899855b1cd5282056c33cfa735072da160729b211d5e2261d541838f881815aee16203956b32e894e95abcf3e13956ab0ce84695a9d9a2139535b28893595a5ca6a5a556a3597a0ca683569f1bb93715a5ca7e2f748535f897ea605885260c534b30780cd085c2161624eaf3ab93495a3d23e372924921fd7ca21f50a3016835d425d09e4288dc6425483f2678cde34b470b1c1870a20f5683007a3010b1e5ce0b18f99593c6b610f4eaf3ab8dca59356732d4840d3abd386373964d178ceae59c8dca17856735c98dce5cc565f2b39cf5594c3264e1564f4de93723709375110ca6a29b84420e556471b18bc9135c4d6a035633016a5e134acd1a34aa116040562b014a07229ba3253bbc9e289743030c0a7723bb95bd582ca329a4426f1af826d581e34257ad242579c3224eb4faf3eb94963709499572e532339489b8289145176c89a17640b31d980b1571c59e1739c85570c99a3394db39e08db14cfd33e37193352b9cae64f14d572388d55473d1ce067432f01d832d56dc01e003810556cccde38654fb1a586ae5494ab32ac832d4bbc3f21e651734bb92ea37192e12e2d24a4918dc648f479f149879d2c0e18681544430078441135c4d66f684ce6f344d71359171147cb8a2c0851d4f2ccc62e353c33d486394d2d3824df8dc64dc4d130948d113abd4fa5ca4303570830256d4dff1b4a50d040c10204289ae3d64ae74f08dc64f2430337195c5013c76601340b33ab8301013c04e2ac80b237f8ae54cad32a26fc88a26f46ef1bb934956ac44e81155a701882dd568c44e97a559f33685614cad32a221a591566c44e2f6532b4d288924ca55979b582dd21fe41e5f7887e5ff558f21f934555ed7ba5df868e5c94df737d8a0953aca269cd51d353a985a474981953ad4ea5a28ba2595553b54a8f3a5444d3329c8d312e3cb8e35740b735480b63e2918953acba62eb9815538c0569a754b320087fe2809401243c90e69f54af3528aed405c47e40554ab3faa07201882a151ac4320de546303aa30688b422b268a04608aa2dd517c6aa88a53f34fc949e2eb94714fccba62ea94754cec59e6c749e72798809451c266340a2724cea7f6451a0f54c5c7ba9ff52ff3e38e823c14a573778a5512dcbce12d414f2fd885e05394a9064c6c28eb8192906529324b93f23da47573d4a5d10f3c09e05e83ce1f9475323887521d589793a8c00e3a851cb2b5a4b13a8c7c289040bb35480b92a1c48e2a14c1337591c91bac97630444ab12a86e91e5cdd61e54d131a49f391dfc9aa1df4a832a092fd1f6ca121f6419b37281991ebcdd2a0740bb1a580b90a7c29e1eb49072b78905036cdda0364aef2628ea1142c50a2bb46d71b58bc9308cbf64a443b71c1870a0ed4bcb3448c210e2c27a0e286392e5ca2a2e58bca08a51cf4739316158451f1478c45506c8e29b3a0bd501c0ce5c7837656d483f20f809d4a5cba24a54bbb2eea555500da7e2f453f355ca1814efc09e9024a3f28fa269298c9aa91140032988dfe00047932d387914eec83618e4f8324b8f814dbc26202f82b120dc97a20da7ed4d9e1ca83c53635e3a1965e8535b84489014cecd02099a7f618d47772c587752f2cbca6554d7b1238d79271c866271532f12aa5fd4b9e09e88c52df21894614b3c17a829529f86594e94a5c88632140438a5818e01052930539785482c88621e97e522dc8b697551f3043912d475cf3e8b14f7f3dfa3b1474cbaa15851cf4c58baa61351cb33ea2d5471c05a12c51bb60a8b3333c8b3146de59623451b32fba6f146bc7aa9654e7f0818e7d46ac79a33d8ce50adc2be35486a20ad51a39e0a231466c6b64cc4c9b2868d4e19e8c99465cdd69aa476b3778769415cd029e14e8b0178809322c0ee66f476b83d8b5226b8f021da4b9337799450e9c3a60ec49c7054a171212cdca816456b2eda2c110ccaca2e443b7212809d0dfce8a1e6403b22e80390c3cbba10c84bd067c37e54e83b651a830e6049dfa5d38cf2601980e2868dc615a80e6853868a88aa21a20a825e5e48d5246d91b2067987e01e867a67480ba8a589c65fe887296b456b853868a097830e6049792354980646d91b24668e0e96a91968c243b70c398125e4837e54e9dfa5d398066038dc6300437f322974e15a98066038a1a0c3981237183220398bfa5f389ae94595b2415868644f96520d383b66028b160df43b737783b68635057322974e15a98066038a1a5e4830e6048dc60c880e62fe97ce354990647096f660292826789585322d7920c39812601980e37185af1a882be35491a115ad8060c794690c3d7920c3953a15a946a1ec8dd6)) (q (ReplayFast.packedGroup 6 0x35199221fba2ae6478fae1a1905217c980a0b4cd4a3718a1a0b4867a3ce86263e2819e668a3b252142d333c93fe51092ee0b450530b0a2ae37198b2841882a8869756097987e1a2821e089a22a3e28f923e58b223d3810e414853e47691de067804246e5053371889e2fb856685fa7da0674faf3718a1a414922a48c9242488867a2e88fad414c2c2371a1065d5987e1a280e6087974d1fbcd4637188fe64892ba1a187ee1774ec70a98e491fbcdc61a186e21a2a22a3e5810e3e299a2286905255597321fb939a58194524e847ef6688ec692d8b0e335870e69e87ed555cf9a0b782ba08d939a19e80b9414cdc66499052418973285f951e553819e514c67a26150631a18a323e6830e95d82de98d89fa27b8a022b89451414d0521399061514e0ca46152bb1a1925e49d867a3ce80ba3e282ba6688f9a8ec9265351c68647088fe64886865f4a5065068a528ab82c235192b9506d3b655a952e22786266469555351ca2e392899e50697de51494a251e867a1608d454aed7c220a92ba61f97c351485f2189948d4aec21e2da92ba5eb9852159980d4aeca1a2608cda8d68b224ae8f163dd8a5e139889e5f057d349f924a4c98eae5d5987e353867a039821e9d2578f1a191c1461d8b226b99d23d6a14923fc31e23f99221a1a5060c88252491938693a932233c8f3a16082be3e28f8e02e8b223a0861617285c68d6991a03948ff1a191c26488686941832228682f21a1978e93a88fe64c8d4a88a8f8a668993a5f48982039a4b62c38e4a95a8cd61c0855e35b82a619e8ba246157d364ca22a3e5810e16b97d164ec5ae4c459334d493264e08f7f353867a16082be3df48ff28682f21a18a323e682de0ae8a020878236039898264c8cf2352a22a8c28f8a2138b2223f5933286a39e9e6502f2d6a03a40b80f6887a3e94bfc6424bf59274e984e64e659231a1a031647c68648e4c372e88c3690e591b1a19f350abc2ae54451ab19e83352a0c40e2a08e01333c58e7e48cce34d45ab12e8b6a16a496f46a8d3d032c0ca25b591798580cd4c1ccf22639305644c8968fb56331e683c258c83b1643c67a193a62d2cdcb36524557b55e97ca1a596d11a9c6a61aa86ae53d46a71a99561395dfea395a7f163ddde2779a60a9cf58f35ba8dc25ee58d70338dc25df570726b97061e68d363a9a215631c64218358b72858a120675713496971230058b31a1a79162bc32650c58832bb955561ec31a5255813511949a50aa50616b42a708d87220a94f6f50c947617c8f362858f6e5298cf23ce86966045873300985d60fcc024de86ca375907e5fe582b2648c0219e83364d458138fb8f8e24ca0cd603c67a83f580b28b9a595bad6ea5ec580755697b216b985d5fec58219e9f5d5e3d21648a85ae492576f5db97865e3576f491976e5254aef3538aed1fbd5261fb95195f9c32649d57e30c9a43a49940c728c88be03142a70a9a03d5f7cb6a8e985895f5c32254a573322297315f4d31e90e93112bbc67a2bb57cf8d98615344cd5233c8d115f2c6aa55e57a32e88d815e4e7c606551c7471a74d5e3e5da55757870c7a3a15dbc3224ec574f88a8cda9b28f895d2c31e97e4e8f35986aa3a3a2294bfc2524bf9589391cba2391492724987e5456d15a68642af0c89309008cb6e3ca80220ab4c0b6688985008c022302573322795415cbd39a4e493b68b193ad35accd635aa17a34e506f41b97895cac8ae0df571b5c2956e37295655c5cbf68d8437f377a2e62d3837d5c4d276372927d5c2cdce37195695c1e6d258c82a1401d0067e547770238d55029c0a61dd57032fba3615b0e0fa4ee55c73719321060c6c206054573139f0933fdad207d474f33f874d0e7e24e2d48e022b7a092448800a0e7a5394b7d45621b92dd515d47e2249455543ccf21aa950d56ce6420e488e22a052ef1aa868e5144faf5b08849350d61a585a2765844c272168d412cdcc4a3eb4a872cd92ed252c95e252487f1238a85214cdca30945db21f8851170c1a617643ef17095c5013c3ee01350071b79eb520fccf620f4d5b33d95b12e5ca7e2e547631139005074c1d21d84af789ba4e1252c94a3564a872bd8a852e0cdd62e056ff1ada7612a0ccfe2a043630e8836141ee37e41e43bb0dc83b94a5cdce4a556f72fb96d55b2cbe6050a6f5420c76a37786da1bc490b2e38a09211e36a22d884605f8c1a03a99ee2428545064cc1a0644ee31d18ee1408c87a5334e370e9a4d20f64cb712396c92cace36420902115ac8c232d8cba2ca85695bcc98203956ef11f9a995bacdce37197c107fccfa63ba26e95981fe88c51a393994c537fc7ea11a4d8f3738d8d20dc8e22678835374cdd291d91a118ac2be18a46d31b48dfe0274ee3267a0da3b856e797d8f79363ca1a9d9886e36356b31a482be05196b296156e3561926118ac69a961406b18a806937fcc2e37f56b38479f5936ce47636c4c97325a47611a498737096b123eca2623e4503893850123ec7122618cda) (ReplayFast.packedGroup 6 0x1a188369819446503850e4709491143c1460afa2c62fb85663e28f923e595923948e2a19a850e0be857e0dc824218e4837340868669a8c6e0a78f991d6c0d21a19906177838a0349dfa1a182a652697ba5c9863e19ea0a269a8d4e0af8146612821e13986a79ab8f6a24ca5ed0e2c0d21a19906177931a144937a1a192e20e291c24d1937217ce2c63e299a2247438b17785124de80d21a192e217c8f8a668931a3528fde3f6867a0e286a517ccd4a675a71e4dc9d764d5438b28c86a20af8d023e2959219a857e3e6a5760b789ee95f823a09e838a20d93c1177c5de0c880d277e97860348d021a1924626ba0a269a8c6e45191c264180e60a78dd64df92ea2608f9a4e1934e44b8f1255ca2c64c845df0c885120c780d21a1990603485f21a191c217787224929232490922248a8d4a19e92c24a047238289a6a039821e2608722352a7c21d647ef47c8f951d6d3124c78cda5e847234e0935246a932517ccb423e845df1a18a1a0b7821e3e689ee27e8a3295d80d277e91c22498d02461924a490922248a8d4a4a0867a3e5a74a04380e6561a66248b451303486860a9c6be810414f8d095ea0c797e5034c68664880d2053a2ae64791c203382a65df93025de97525ad98d680b99162238bee3218f4655ca2c65ce42a7034868605391c264882a65e2930a41b98ae1a191c2033991e5af8bee8ab975a458916662ca21a097987e24a822614480425d942af1598bee4a542a71a1814e03491c203399228ab991e0a983261a191c2033889e373991e8ab82ae1778ba217c93fa50785662fba4be8b145f30b0a10620a868a1598bee92f96f5177d4225cd9756189819d0abd4365d597463e997710a9cdce4c392d64bd8d4a2fb88860a99226264a43a3c495728cd8d910a9d7564bc8fa6039414f034814e0ab9779053c0d205382a68d243af336822227342a764880d205382a65df8d4a2909302455950a1a19062470975203398d6303973a28982be19e89863da8f7a38795720eb96d6860975e2f9894224d82fa3bf814246b42a78d296b65df8d4a542868647080ce63592823e299a20b7973a08d84e65da414f0349922177814e5d286860a991c203342a7371868617c889e1c89396412904e418950218982a654147230c885f3371925a4898fc641892f693a92f219e857326192920cd414f034992254540d36488686034814e6188cf215c991e470972261686aa2fb85f252597b6354875a36645f305380d215c991e5c899226188686470985a2fb93768ab981a22391fa47d98b2886987e5ed8b6a089858290d8c3d15cc0d2053955e4dd987a0349922053986255786ae0948cf247e868617790621bd981a5ed8dbe0af85823ce80ba3e28f8e2c88e82185864217295ba646902e61188ce5fb414f1a18572470991e8ab814e034992217ca50655ea22a3e48f4e1c886e20818c025ec91b25e5472360f931917cc68615c91c2647814e03499224de985e5c9864615997ba19e9eb515cc14e0a080d26488686941a37215c8c0254845730c6927216b9319053c68615c91c2647a2ae034992217c814e524923e2cd946e503a6123d0414f33c8686470991e8ab80d264898b220aa21a5d5987e941957a089a22a3e299a21a9872205387ee19e84e626198411fbd18245fa4365e9472306784e65e546a703984e64c645f31a18572470991e8ab80d2648949a5c9a21a5d597ca050872115cc68647080d264885f217785721a9955a54f8dc2303952288a867a1cbcc0a3e246a71a1a50660185ae391979515cc57241990624ea457328c8686604906215ca551177d9221a185dd17cc0d26488686558949a480985e17c9062303a5065ee8f7e60745f364880d247f92024de95621a186a65c9814617c87220a9ce4a0a9a5691c8d922034985e6078ba24de888e5c9856626b984a336872256f902e5fc88da1cb8ab51c8d81e5c9985e0e886420dd8e5660e8a4a56c98f517cd56228c97de1b69f4e5ee40d31a185f2470991e8ab80d226487ee64896520c98cf24ba937e3ab934e1aa8bee28588868d845f303487ee5e140d31a1a50664887ee23fa2ae64786864708bf23518cf20b0892a527941640c903651d85f25138f3621292ee2858f6e354a3ee3e3864276889322608e824f19466187948a2d6837228b8722104a5760b980d2831492b1a191c20b0a2ae62ca10620aa21a5d5987e1a298b60898fae24a898247991e2613819e90da20260b4faf3eb97be96c98213ebc89e5c04d4733c92ea491937e3ab934e1aa8bee5d58a1622196f28d84bf31a188fe470991e8ab87ee64893865299212483982661998b2886987e22297c62da8226160a4362fc8c3f30f88d27dd48ff1fb88fe648868655b93b249e91c2559971a227953a3e5810e85f991a55447ef28688fe64886861fb8d4637191c23eba2ae64783262648c0233c93124c792da2218bee1aaa3613ebc3265c4925d351c7ee23f99221a1a5be8ab91c294183264c9982a4e047ef1a191c2))) (q (q (ReplayFast.packedGroup 6 0xaf8d5260d8f8a3e58ef62c88e2a1eaa3320bea5b65fb435f03486f637586e21b68d02021a63611242c71bd8dd6021842e0838dbe0b1835e14384fa5488aee55244fb0eb97aa5c3819e19e872e67543af3528aee0eb97950d7d44652096ae16642c752697ba2bb98490a9cb164d98eb5083c0d298d86e21bd8dd6973820e10b80860a98a2e0bb8032267822e0ba919227b835e641817e0b1435f26782ee1b68d0210c835e13e90360c790750a9c08610b820e1b8868a1bd8dd636f98b60a9990614489920c7956e551952a55995122219775144d8b651d944e529949e50c948a2218f9d0a9c30e264831e55b954654a95660a994fd0c3d47651394a6527941652288863b6408710b8085083c42e034a5ce087a6361bd8dd636f80860c399060838a2e0bb899e08b82ea05f919227b82c708081f672091be3458cde15d8d62901420f0b1831e1448d4a08385b25418c0254745b316c934a54945b335283ad0b1c5de35282c60d58ba2184942651085ae4e9430f10b808603486e2973821e98d86f63758dbe1b68d020c3844b28b82ee00c899e46484320d784fa2a4844a2f3920513eca2e0ba89ee0bba4123d4a4061d482090c3c30e264831e1448d4a08384fa54791aa55344fb0eb8aee549420f08395190c3c5de35282c60c38357512a7c2521430f2e8861251085f250242c750f820f9f0819d021c0d298d86e21bd8dd697380c63e6856627b8a020838ae20d5830e83282c60bba41205fa49607da4ae0218d550b1c0d29738f9a08386e20b1823e07d806219943573e6820e27b8a3295d856698d84fa1b685c29018d020d581f608fa03e3d4877510bc0d298da5ce9e4822616c817e10b45b303489ae4dba63697383e2674a576275a79280f8f9a1b886f637586da34082662fea51616c9ad20804613352919d177d48e51e94a2260853e2c9a439171c85a3098bea3d18c7d170cbba131442f03486e2697842e07d45b32328a4a4eea6463d8a38d05fc17e4ef459b524a2c650344fb13e859a07d820a8eea7c622a91369d3835e29b8449166d5b6471844a2df8a6e42884c513ee13e22f91c6080812613ea2762c7442f98da74e10b852214983b6813434b26980f22d684122a087a69a040c70d280c5159c70281d809d051c1464ca933656393710fbc3ee171859a707446322893150e2c5b27a342a71fba2c5051c9be17040d303481460a99dfa557927a0e29dfa36f83aa118438b05180d277e82a649e955e0e284630c993b10e2ddfa41d86868289a6a20d9906554821e551a1961a995350abc99e29542a71a191c205180d277e86860ab838a5568dc20a995610e2c68603482ae0519dfa0a997090abc1460349dfa0ab846249c856677e955a4198d021a1838a17794b664395210e2ddfa556953e1a182a60e24567034868664181460349dfa118927255694f61598a320ab8686972952219e90066c9829295d81ae686a65a6f9446303486866418461177c6861ada80280496fe82b858698284be131842e8f14513620952d118c5120ab814611883262648a1a0348d0277e9276495926649f97e22218ba23528bee3c58f1e2c899a23d3898635b8d6a26796b9118c5120ab81460c980d277e892649d927e0349dfa4958d021a18faa28c8a1a3e682de95d925e27ba2c62bb8f96039810e99896e10abc1460349dfa1a182ae49c955a4ea83aa20d8dd6641953e0e2d56253d863e54842af0348686641814614485de0e280d277e84624eb93b64e893922fb82ae3d18f5655c810e874892e44b446314480d277e8926051838a1779732340868662c89ae0998b428289a6a31b821e089941a1a988da11880ca674a57627489d625e87221849526189954d1c8d4ee4a794f1184c5662fb9b327c281ae2bf9be9118c0d21a18e0a184a6463d884611a9da6a2d0826626b8d02349a7e2674a57627489d61df96c1177c38a03486866419dfa20d93ae2278d021a18fee3fc93ae28c8a1a3e682de95d972e4e689ee3e58fa604393a6561a6624e7438b0349dfa1a1921620d82a61c841471a191c20e28146144831a3ab438b1a191c20e280d20518dbe1448b360eac9ae226438b1a191c2051832203486860a98ead051c0d21a199061a191c2177838a4dd80d25c886a660681465fb888261688da159987a5fb981a1a1a0a21cc8ab661141470e285de5c8868603482a6618937605191f647ea30e6168bee159987a26980d28c386860a99dfa0999a6a349a7e2674979295d83aa6fc98aa629874e2c146a720d9879170c5c25fa8882605450f6108aee5ec43af2e883ad0e2c38a0c680d21a19906143463f8b18bee15989c9143c0d2177875a0e2884a2239dfa361863e3528d021a191c21a9a606503850e52446a73528d028289a6a08786a65be971e5c38ba233684e63608f823da46a70af8d4a05188ce61084e619e86a5233cd4a19e850d223cd4a1a1979651196d2289a0a247097aa5ec8cda33b99d5212c0d277e85de1d68d8618f8d4a340838a) (ReplayFast.packedGroup 6 0x21e87121298a5e3358f1a3af84e253784fa3c993ed13ec31e01c44e301c8a12009898210b965a21e8a5e3c4957223782c2195987e33c85624fb945e09295e23bca3ae59b442f10b9762537442f43a90e601c831e0c893ee56092c90c6c42e59b427b30092b105cc0262bb94c501cc56209e94da05c831a5a496220af807258085821a48dd633e93ea19190de43880262bb8d4e19e816619a8a2e3a68e9e2b08e8238a860e7d684fa9f784e259195dd13ed7de5fe431b05c93ea01c9602009831901cc17209e94da46580725a4427b77e856205c93ea09e8e5e05980262bb962109ec27a4b190de438a10a58086ca05c93ea00996920c6cc02588427b09e960205c93ea58880260c68c025a4431b375827a580856205c93ea58890de438802630781660c694da82a86ca09c821630e95dd09ec1724fa9dfa31e4173588802605c94da5d59dfa9ed8166580969208ecf3a3e299a2139856105cd62205c821e08d816615890de4388026353867a28884e6336a6ae1e88f6a24b963e55c822e58087c65a486a2860422f0afa58905cd6220099a6a7ff9602085858215885ae5a487b23758d1e725411f099903901cc562047807205993ea00994ad01cc072047c56219e962101cd3ea2678a2e340824643790e200996220c692c601c95763c8a0e634e822e08e870e3778b0a2b1968a047871a58f899609e966a1eea69222a81721fa884109ec746462886699a8f8d047d68a08e856235290de4388026595a0b647485c61d5966901cd2c61a882be1588d4a2678a2e0348d0229090de43880263358cde13ea52e1c385068608d9224b893a24d8be609e96562898e323da8f7a3878e9228f8efa3b082fa5b3966a04787aa050a1b621080721db963d09ec72a84ea19e68282de09e8ce21b78635141c99e94b8d4a28b80d20098f8a3e495926688ed619a8e3226d857e26c8a262e68ce25958dde1c6960a5a2963e59a886680344fb33586a23528a2e437802624484fa3648f8a3e499a23b58e3226d89b22898b9a595a69217b966a58f88021d1884e20844fb1a882be2f984fa3da8e1e3a482fa5b38142141841a57786b615244fb0098e3226d8a262e696569a4966a9a6a0dd13dcbe69be44f3286a59d12de78a28d44b3691a411059d67a05994d658784f65a184b24f98166535802677e8c0257f44b305994d6853868a097802677e882a9ed95fe5a18f3a1608f8e3e58e8204384b258ea03a28d837663144b343590da05994d677e95fe06780e6009844b225a49e158419f88da23a0b34167009819e5a1816657f82520c786ae33c93e65878f3a0c88f8e3e580e63a08e2a7d68142697858220b8a35059c16625582a726b9145059c95626b961e06796860bc911e00983220398dde89c81662fea51659f809a599963a5f68a3626382a5067d0da4358dd606795fe1afa61e2e08955067c956587858217e8dd643690d600989ae1ec91ea30a8e6a7d28d1e0c8864272580e628da37a518416743690d600984b658e842e06789ae59e936e263887a059a44228d8f123c695723af84b269a8ee67ffa03e090825a0b8844a05c89da13c95d912cd0d643684b658e967a263842e067802621ea4423c68ebe3c4957226b936e0598a3608ca23608987ca535817213c95da12c91965a1856245199d6377967d13cd67a263802622d8c1207d961e59f96860268b16354877112de7e289ba22667444b357f8252112c4ca436875e10b819e57f90d600989ae59e936e26398b621e8a5e3c48e7a0598a360e386420dd9dea3c18dd65a1416788e9a5e05999d110bc8aa3b341df077835d0edc77a1e189790e0c3827c09f163149f190e0c3823198c5a7c843835159f050d7dfe23188c727fc41df3178c767f941c707781b20719b71077dbfa0779a850d2c6b60e0430f1549d1a73a84f273342eb82c8abe32242c71739d2d083c1261c9a05228240df11d9e19034e04642140875e3868602140b70e99f2e0f6408703480861b886ca1b086ba08186f61a283ce36fa2ae0b0a5ce69180b60ba821e904a23628380de083834a12c830e0d789922978f1255c82c65bd96de5ef42c7609985686597f5083c3ce02da236691a412087868a037834a08382c60b48f8a3e58b22043835e858844a0ebc99291c435f213a3fa17642d35bda22a03342c70b189920b4819e5eb91aa61442d32bb9361083c20e0d79482067942648282d10d7cd4a0d796a63e2859a5bd83550d7d44650fa19650e40df88d9a46904a36e33f9b4e6b480de2c0420f177949902dca7a0ce8a9612d408703486f69738dbe375a636083842e02180b664183ae12c835e28b82ee267822e0ba919205f820207d83b6720a40697891bd12cd496618977a30097b50ebc0b602186e2149920647284b10d7c2c60d7850e0eb844b5ea8c025da435f60493a90b1d49a5ee977e307984902dc08610b820e03486e21a2a5ce08786f63758dbe0d782c6557981a6169496618972261197b6291824602da2c62378a1e)) (q (ReplayFast.packedGroup 6 0x531831e8c793d5001c19a0058072009819e33c800658996124ac8322531808a58681922ff80a62229616350a02a2f981423658f92394823a02040a701c898200984f2158408b33c80722608a12009887202286aa5c5408b01c8322531882a020c3264f540070678cf206680722608a122378a3a0098f3a1a58f8e3e48f968fb8e823b5818e21c92ca09f92520b08006020808a20a80a5022c0164ad81e2487825e02241e335983f228d408b80e8a361908f05020c24224f83060c281420208205001c07228489820678cf200986968fb819a063887228e88de3ce8f9609f925200592b63ee8fb23e388161ed81e2251921e0ca8242095824e88689aa20a8e2e80e8f2e132800628d808a2daa6d616083520dd9cd109fce2a09482be0be881a37a418f01c8a122608cf200986968fb884e3ce8f8a35480162378a3a06392ca4af92b61d2827e49482b709482be99b82b509fc0164ad80263ce8f8e3a0869606492aa0298a6228d86420dd8e25063c0263ce8f8a2c88072284898200583220c9818e58d94d24f889aa3cb81c3087959e240418f01c8a122608cf200986968fb888a0c98322005835a09f81c280a90e643a94de4fb818e9f3427f53290c242f827e4f6435b43190ca53393de09fe1ee097a29613a41c301c8a122608cf200986968fb81c20c983222138f3a3e48e520d689a609f435b89d8be63cc8a6208e8a369e294bd09fe2762f98f324f38ffe3fea78a36a8a3508ec82a29884b5067c19a005807200995f203390ae42c95ee4ab8322530819e85f832621c93d257ea1ee9f3a219067cd5200595f223c80263c4957206795ce1a7a4c236495fa2f988ae37789a62d3879289d8caa0d699b1067c072009832253082c28eb95fa21c8626158419b01c8982284802606695ee06792ae227832229794c23c482c255ca2c65738206141419f06695ee42c90ae00595f2009819e5308e0e15881fb2bb93d1067d5ee35480722608a122378a3a009819e93e82be07e8a5e9608f122508e1e3be82f60be87aa96d95f907ec0ee42c90ae01c884e221886e07e95f686895f9066c01601c8982284802633c819a5848562352823a4ac827e53186ae0c7a30a4f5884e851427f005819a5848cf201c8982284802665b82ce2ff80f28c2a13e221961508ecd4a0668cf201c89822848026227832229784f25318f122ff82c255ca3ae09f9619066c02608e40a7300921d005c072284802600595863c599a202986721388561029c0a60668072284802600595863c4957215da05a3ce92b21b882060e3457701c80264ab95ee0c8a2c653082061b8456f0c894c1141c4928eb814221495f9029ddfa0668072284802600595863c4850615d94be0298a360d283e215840a7494807228480265618f1e3d38f1a3af8892312875e260856e2c580a6323870e1c48b9a5338a329c24577005807228480265618f120669dfa14188921d7898215d83220c7a5824aa921e33a86b626b834a94645779398071141d57201c80268b191a10e3c322531419b01c8a1200980165618f1255c8892158819a77e85060e399d6152e2c6531450701c8a12005856206680265618f16668990619c84e3336855d0e3c0723e995d1066c56201c8a1200980165618f1255c8eca066838e56285050e3c0722248fa657b419b009819a8b1a05a57b419b65b8072573820606695d6124418781d93e1005c18601c8026005831a0b09a760e3832609ec27a4ab43f30b09a76377a24e32083f20e7438f06180160c682c269d80722608a12009921e4f488962978f1255c8f3a4f5431b20c8071005c0160c6856206183e20b09a76691996e02dcdde02d8a860e740b70098a360e380b682196310f8c1724e340170c6856206191c2352875e23c8072009867213e8ffe4f586269f088fa213821e4f78016082419f9f58071061c31a36181860bc90820c6819e1588d4a061875e01c898228488f223780260f884e217e86ae33ca28a211a30a1d190ce1449149138c02637789ae3c28b923c0913e38d8a35067c18601c8322061802606792aa2e492ae15885ae4ac419f067876a4ab419f06185fa132802637789ae3c0839e15892fe28d418701c8a1200984e215282c269da21a20a819e3ed8fbe4ab8cf25cf81864af419f886814285386c21a2882a1d788f23618072009856210083ce3528cda129819e43388625e0419f0b09a76067851257d454b1d788f201c8026494903e4108512533887a1298cd6377942d144ca32230a69e3a880be6748015138c0722608a1200988962978f1255c84e21da94c2141cf3a53144e301c8a1200989822258a5e3c495723b282c269da21a20a8c2213890ae42c95fa061e1ee06184eb674987d138c02651785610c6c0722608a1200990e643a831a537865633c842e4fb819e39f92ca589869e644442f195856230796250c6c07210b84ea0098072087a19659690ea1d78a1223c959e8d68b220c88f164b2a4a20c6442f01c8982284802610b965a) (ReplayFast.packedGroup 6 0x1c8a1a0018026029809658b84e61898d4e3de884e9f0810e3ba821e948870e02d964a26a80ee83a40b71c3800601c80261c4a4a2598a07659d409746580a6158816633680722608a1a00980c6025822e42d90ba02d9616129961205ca43a97c96263aa961905cc0723c58b2214f821e89b40b71588166029802601c8a1a33680c6025822e42e90b626080b621388c222a88be297962658696123c48eca2718c2a57440b728c856205980a600980722868cda031809608b90ba42d8a4e26b91ea1e58c2a4db8af602da77a33999d208c94b234c87c2a08409733688de01c8a1a28e802657b84e61898d4e0af8f6a3de8efa3ba87aa94887d602595f5031e7b6531a7b640f904201c8026353a7c20879ffe375879630aa23a09880b607f40a71588166336807228680260318dd646581723ff8ffa4f493d6189822e213938e029a43d05cc16601c831e1948171031c00600993f62bb962d029e4260b3409728c87d9023e80601c408b00191964fd4083266a36d00cc2c28eb809e09c4007001807202083260c7802649482c269d8279001c56201c80820c7808a00c94c601c80820c78006059803240f8a1a2648026300867a530990647094be537833602994ce3e585ee04395865324033001816600c808228b8d8600982c269d9a4665b82e60f3a57e42d8c0242b408b15880060598072020831e28b8d86009817a0238a520b09a76397996e1be818680180c68428216025808a30e90a5061c0060598a2e65b9a4619c856226780d201c80261a2820633380b60b48f8a668855e3358e21023cd4a01c8a1a001816626780820c7802641094c640f8c02530a0e63568cd669e8f6a3de957204383ae023868a1ad8d9252f8be62fda2c653494de5ca856a40894c9023c072020831e863808e5378886533417b19c856201c80820c7899237786de02380c653194de0cd94cd031c0060598a2e36180720098a520b09a76397996e12486fa05ea10a43390ae4318b32429408f001816601c80820c7808e025c56653190b6057408f01c8a1a020831e26480060598026300808a77e8d02a0094de17b94ca56188923c58f1a32699a23af8b9a69e960a3358ee2534408b15994c242b815d020c082001816628b80720098ffa022832248780c64f785ee4f693d626382be1a8899e034808e19c80ba15893d2286809637793ee56188923c48c9a0bd8b9a58293e1025c072286899e4f58ffa17b93da009a0e63359a7a9978f7a15f810e338a4a22448185023c56202080c64f7808a3e689ee3ff80060598ffa90482ee00c899e4f588e200985ae19e93d23d48d02641897a4f3843a025808e13540c7158808a02093d61a880c64f48072001816628b88e2009867a340899e03485724fb82ae8c38dde2e48a360f681aa3dc40c702093d600985ae022c0823fe8ffe0018166009938e0b09a7609c93d24f58f3a3e299a2022921e1589a46057867a4f7898602d93ed022c0820b09a764f480263ff80060598a2e4f58f3a3e5810e3e38e821608ffa09c93ce1aa8cf201c808a4f78a162228a5e25f893226380d2185861e4f686420dc8a362d6840d022c0820b09a764f4802600181664f58f3a3e299a201c808a4f68916335856219e855d022c0820b09a764f480264f58f3a3e5810e1128071020c0060598072009975682880820c894c25318f3a3e28f96668810e02294ce9a2844a532408b92d8cd601c80262859a7a15840830018166828808242b80164ab40830018166828808293e825202292b20af80264ac8f3a3e38e8233c8006059823692d8a2e08a9f9216080ba18586720fb408b33c8006059a0a208d802688e8a36005a3e642d86425f340172c38702005408300181662c387025d5903e4948017877a67a95a40070208016001808a4f640070018d7e020801601c80261588d4a9f09611020c0c600189aa09982aa0878bfa02085623528072009a7c293940c70018d028b9808a4fb80c6087856201c80263528cda06393de28c93d61398f7a84e8a021f6418f2608a1230d40c701c80261588d4a9f093d5022c4fa020c00677e801601c89822848026532808a49480c6537889e2978f162c8808201c8982284826626a81c20aa40c7005800677ea30e532408b0228561029ddfa0098549022c00677e80165328bfa0f840830c9938d001c016009819a001808257c80ce57b8562029808a33a8dde2d398ee07e40a71a8869e530996e573408b001819a020856257b80265aba181020c01601c898228488de28e802633c8082204809e02290e659096263ce86963e5a3ee09f94de10b8e0e4fb408b009856202285623528cf200580722608a1200990b658480a68c2885658580c68c7867252b93d5029c6ae2ff996e531408300580722608a1200980a62978f1255c8f3a58996122318081029c01601c8a122378a3a009884e0299642589966e3ce874a3e2818e8fe94dd063cd5233c82b5029c84e00580261588082022d6ae3ce408301c9612586a3fa)))) (q (q (q (ReplayFast.packedGroup 6 0x6d743274349c4d0c6dcc672385a6728427f02180060c1827e19186ce1239c610c5c5a27e1430f75e8fca031c47e7bc406b02182c21249dfa0c580c60b680690c1c0ce2ea8ba65d642ef9ca8b350b4d8d65de419f06782d20bba632021901267b80060c18f2a2dba75e00b830a28b9d4e17382f63f84307021800607885d217983060c2e3da958430702199ee2d5800699182d60b68cd228282f764a989d078c1e21269f2611f81e10bbe63206782120b4426b3569a0a85a421302199ee2d5800640682121658f2a3349d86175826a086d05e416988d084c0864048fe6001821a084858685a8ce676185d609ac26a70642e71b487f90b4e6320b3c08611a8005067e632021800606784690adc31e4fc42ab0ad82aa5ed974237291965f142b75ef80ce46596e90aacdce63c91965ce427f02180064fc8222473427b95e979a2e9979d09cd71a0c7a729067e6320218006090819d070d8e663a8a09067c1c2067808667ba632001826e0b682d641181fe1bc8a0a3318dd62e3426f021800616d826a92e848e6b285a26b3426b0218006093dc2e123a561090c242093849a4ce9b21093dea61679ec9090c47e41c41c31b7819e02199ee98c800608e81c209382424118255090c2d609042572828b1a2578bb29de424f0b6824316d847e120a4ba95841c3067823a0218b861b799ee98c8006411910607082da1c585b616883c5070c086001a63207f86de9208e16282879e29b8a8e0b5a2320708ce675c81f6080899e1e0891908ec0869e0822b1b193c9067c08698c819d07fd8ce299988907ed5662ea9545078dba61209b41070e59646d8eae05c817a06b9ad906ac086067c006066cdba0fa89524059b7a16e9acd065dd4675f85a6757419312b915e97a418f9249e8d061caea2c4417b021800698c9c0e6a3848e6fa417305e8172061885e21c9815061d69e05ee53605e886e21d934505ee5364d0889e5ff417360c86ee2229801059de0e6c340fb41ea39674b40ef7c79b9e1169e79031d9ee2e19d4e06240b792d80e5029ca9602d8a7a02180a602180060d096a902dc0c602d808600180ee0d0833a0d190921608b1103bc3420ce86420da40b702180062a78a960d0833a2a28a7a02d80c603b916242786b60d3913291b918d03bc0c602d808600183420ce833e03b9152423834e0e98dc645a86c643fa46e45040ef03180b602180060d0833a1ad826e2d080fa42580ee0d39d12193900291b900d03ec3420ce8b2903bd09615491263719139031c33e0ce840e02180062a5834229e8b522f4846902dc33a0cf80b6a009152458967202180060d0833a0cf908e0d3830e43f8d76305916a3718b2902dc0860018a9629e8bd2a0083420ce916202d80ce2e980f902dd1520338dce45840a73778bd1020d9ee9e0808210e409f00683428bf4097049836901ce44e022404300689ae4db82a269882e100fc4129d0840900dc01a88e80ea08982329b9402b3ce8f8a5648696021800619d858200a86620ae841e38f402b19d80b9006c07201085662a48a760218bd6006803e00d802a025407301085662a48a760218eb22f78071010c086006803e00d802a0108097937807302180060068a768248469010c0860278a4a2a4870600d8a7600a8bde2f48a328b8807201081960b086f9023c47a001408b11b84be001407302788a63068839010c09e1f988a61c240271308332001c0720238006025808a4b483264fd97560598982284825e88690f643e802661f821e0898232010959e59da35a21ca191025c08e77e8072009a7b682a86ca158826a162809602983264f493d63758c3a4f3803230481663d993e1029c08e9ed809677ea0aa09a858a15886ca022802648792ae4ac8aee05980323758c3a4aa409702280723fe83263ed408f001808e02591965394097022800601c832246592d1023c08a01c808e15b92ad023c08a0c6800601c802602394e637587b239a94c634785623538582725a7c208d8165023c08a001807200983224b491ea4ac8cd61588a1a08b408b1588096022a4b6335a0a2023801601c8a1a00990b608b90ad023c08a02582362688f2e40f8015022c0a602d8cfa029809602d808e4e393d601c856228680260228dd626793d208b8cd634d408f02980720c7904202d808e0258562031a78e28b80b601c831e53180ee0098a1a69e8f7639b904202394c2315821e375899e3f3907e55d8fd630e94bd03bc02601c8a1a69e8f7639b8f6a3a48e7a19e831e1a286c61af94be53086461608c569fa860e198821e0ae84ce9f782e5031c0a602d80963358dd6267a0ed02dc0068f48071029c09628b80063979dfa02980c643d960e02d84b2398815e0b38cd61b7879a2d6a119031c0a677e82c293186ca90fa3e613790a502dc56202580b60298072286800600990f64fd962e59d815e2649a7a5b9966102dc2c20018072100a5aa969969a25c93f658b92ce264867a0cd9661029c2c2001809e96990f9025c5620598cda) (ReplayFast.packedGroup 6 0x21816e08180062ca8b7e817879905bc2060218d3200b842a2b584ae2f48b762de808600198a228c82aa7ac816e1169bae0639ab90c0e12a9e1427311698d109ad01e62142070218d3209ca73e2708dbe5978bd22df8b7a2dd804e081826a0dc4207267808600b8a2a0348dbe001905e08d89122598a4a1ff82ee08183020d3864e638420794488d608186f10dcc08636f965e34c82729cf899e00b8a2a0348bd22df80060b4cb1216d836a16785a209f42730218dbe5978bd22de8b76013802e001a0d607c82720aa82d2125912288882ee0d8818e0a1871d063c5d616f818d0d8d11a1b343073fd85410b4cdbe07c80865978bd22de8b7600b8a3241782d62c6895e34d42ab28c8b5637d427336f81f2021965e2f48b7e2de8b7634c802e28c816d07cc94e2598d3505bc8ea282905e682910d058c162793859e78f416317485ba787407b0068086001a3828c486de11a965e0da8b2a02982720aa807a07d820a9a7816205b8ca22f783621e68a8e7e4a73e2c4a6da95f85a21678ae60a499a501ec01a021800611aa38209c82aa1b7965e02981f2230a6960df853a01e856a8508d5a84e85126d341f3006808600180a611a8bde2a38b721638546640816207c837e88181860adc01a2a380a69cfa57e0cc42ab14b81f69a5969693442730068086001a3821b7846a59780a62d4a24e9cc838610380f2901852e9a587362f783322a38b7a9cf813695f420702180068e086de11a8206597804d081c08608189ae03a8e76697a51614b8425081c086001a3820678a321b7846a597836a2ca82ee19182aa0ad841e08185e209c86b60b442b70068086001846a2f48b7a2dda38202988ea0a29402417a4062a641a30068086001846a029a73290186de2d48a869cc8e0203c80c21ae81a10abc0ea9ae8ca2105428b62498ca11f9909068c0861b7965e2d4a24e2a18e0225286be0aba77e3398a8e2f788c228c8ea2068a69504bcd021ae81ba377808697f8b8610ea47667b843e9e0a156007800e04b8cae29b8a7e2a38b5214d8d064e2839661b863a570a0d509fdc161169a9506ec76a8cf8dde39a8086001827e08d81ba25d8cf633e86da44a81869cf846906ec01a021823608c876a37789ae3c0839e02980068b998ee9e180662cea77a3398a8e10f846a06e8de686b8512040a14909fc0861da8dde001987e84aa5661b698ee88c8dd237f404f006a0b22f48a962dc92e500bc086001804e0a291d200b827e77e81fa0c790564fc427f0218006013827a0c185820678be200b91d20a2a04698c80a619c86f21a2827e10680a267b909a2e18b6619886c61b08e9e07e810e0c783224fc8b0e00d80e69658eae05ca17d09fc08600180ff0ad8aa100bc086001804e09e828a067a63200b80fe42a8aa209f830616082b70d4845e11d8df109fc08606780fe42a804e00186de474862e9899dfa445a2720ad81f903fc04e021800600b86de09e91d20a2819e03f8be277e81fa0c793f20a8911604741fb5b681f903fd10e117900a922865a71785d67ab402f00686de0a2804e06780a602180060288aaa426a01200b892203f8a6e10da09200480e209f40ff0a2819e00b892202180a22aa86de426a012013800603f827f09f93f103fc19e0218446003a0922b2802e001804e0288aaa1b7909a80483060a2a04688ea71a0dc402f0218006013819e0288aaa1b7909a80483060a2a046800a74200b84460dc80fe8db80f6950437305188da36d848e6e39b7217f9b55059c37243c816623d91010dcc45e11d88690a2c01a013819e0298086001806e8dea3760038012038828a4fc43170c58352168887e70e43534449afd0c5d0d211784761689b1d0a2e632067804e021a37a8dd805a8118ade00380860018332111a6a62a6828a434404f006819e02183168dea376003806e0298012038805a013a63238183510d6d222489a39248a43536938dbe02180061bc83364268b861b181b607d968e4904317013a81a0c5804e021819e98c831a2f886be36f91224159a4e0bb43170678316013433f0cf8aa10c5c01a021a6d60de8a7236f80a68008d9d013c086067a63201383167ea404f021819e811a632001804e2b7a37a8dd8e06003833211183372a8817a16883250ccca8e572404f067a632021804e0cd8aaa0c6c31a0cc9f4216f9fa50cdc08698c80062a8804e021a632001833617583250cdc08698c833600143330c685d61689f81013c19e98c808600190aa0cc804e0cfc17a16983377c99ba61169e7d05edea66d7845a78d404f06780869d0a00242a837a1b7a04698c99ee4268446049802e0cd854e96591b6445817269c817a7f69fe636d804e7f7433729c8a6a0b682d60cd8d5e30c8b1a2928432257905d0cdca4e30b8da22348172659905d00bc086067a002111812600b80629b5a04669791be08f433306780860b6a0020dea632001995e6568aa23858dd699243170cc9ff68de8e060c59cc90ccc5d61699cca42a9f850cac5a2)) (q (ReplayFast.packedGroup 6 0x8d80a607e801a1b786b60e380ce2da811e8dda6520dea07281184322cf80ca2d280663e6827a23681467d4411f02185aa0238d329cf401b07e823200d8086001801a1b8802e03b8a320a7811e0bccfca32d830d0a7c9ae0bc411f00b808628c80ee37580360b3829e67b8c6e047834a20288061e0a5990e3c6761a097bd0a7e61a0c8a4e907ec1fa00d808626b86e200b80ee28c829e0b382f39b5837a81184322d2a7090a7c0a608d82329e0843e67b813e29b880a20187821ce41fb3758086001801a0bc86de1b689ae3408c6e0a78f9a2f6946a11e401b00682c2853a21a02186de2e18f9a2f68089006d55a3758086001956636f8682286803649d956a352801a07e954e828a68a54980ce54c86964c141fb35280860018682336a74a157821e3da9a6a55c80ce53ea229006d56600d9276021800641a802e550973207e8bda7ef94ea2368f7a006810e85f954d0e1c47278241630589cee74185a673c437f9419fcd01cd62a01c40c70319b910ddc086001830a1c542ff0bf869e8b189ba49b42ff475a2e904dc0a604d416b230820205a803602180063fa84da0bf83766d3a139006c01a3b1418300681810ddc01a0df437300696a10bac01a1b542af0068da909bc01a83240e300680e1096c01a2f242430068af108ec01a1eb40db00680d906ec01a85241ab00695ad064c01a861417f0068c29057c01a9e3413f006a70d04dc01a057412b0068d7102fc01a842409f00699d101ec01a8274067006a03d010c01a2a9403f3ce8f3e3104037006808601e822608c80a600d803e80f8f9a04f8bda021809e001403700d803f26b936d00dc01a01e80a6089808600199d2019803667b87ce04a9a5e453846a2f78de629c85960614037006807a029806600b99d20b5a23608c8226010808600d81920ab803e05f820204d8ca632884aa1e6403f021819200ba5fe00f81ba1bc403f02180061b78dda3d284d900dc01a019802e01e80a66748232021800600d80be697812611a803e0de40bf01e82360898086001a6d611a843e29b8a8e1658ce6066403701e80a60198232089808605f8036453802e8c482da0b58236021800602f8b6e9df9046377825502fc02e0218006066876a2da4067006807a02999d208d87c2019a31e144406701e82da08c8236021800603ba822202a08a1ce806611a9012066407b00682a202fa12a3b9a23a021800602994aa86782de00b8dde1daa18e06ea78639a807a12a819f090826d04fc6e21bd80860dca5ea80094aa022813e697409f11e808a52a809e697403f0068a7229a80ea88e8226991803e9b0a2728ffa64a697808a0b6a06d00fc01a88e822603a808600f9a5e9b9a3d505bc08656540430e8808652a804104fc12611140d77c59ee21279b35010c042021800611e81aa0e8808682c80d604f83b2652839104fcbda82c82ea2afa13e2d740d702181aa2f6a0b201086e20e886b626b936e0e683b281782ea2af87ea2d78a962df82b2151882608e404300680421b780a60e8808644f81aa06780068778a3205b846a67b8b86202a82207d80d692a873a0ec8516110404300680a60e8808644f81aa067800603b80420eca1de28c846a67b813e202a82207d80be035a19e1ce829a09690124cc404306a80ee02983a2021913e067801a02180068778a3211a99ee202a822469823201041ab1da81a9078c1e2761425b29a8a6e111801e0e6423b096817d06acdde1bc801a0e88dde5c189ae4db8f020e683b263080a64708086001834e06e8e6a01e99ee2e181f608080d6328a03e06a81fe09b823a82e43731b78086001a38211e8b7e3299176111408f131808d0c1c2ba637996216e992d0aec2ba40998f90aec59e174993d0a1c9c2243a73d09cd6ee70e40ef0218d3205b802e28ca28e03ba05e2df8b7a34887ea1b78006061a04697a84ae0648ea60c187fe826818e443884e1c784ee0d8828650393fe50294123e9941503bc08634c802e001837228ca28e03b836a2c481860b4859e2b3a1aa0b58b762de95c20a2820709c988d062c9ae34e40ef062808634c816e00b8a328a383721b782061f4800619c8b9a811a5ea9138ad612b819224181220168bd20b88b722de82c21ff884e063910e03b871e13b83620a182ba26d8f7a04387da927a12251642bb0e894164ec944e8ac832250c8f361bf86927d8418b021802e062a04612b81220ae418b021800605b86de0dc84da34c802e28ca28e06182d22b3a1aa0b58dd62dd8b7a570818a25a933230342bb0ae808634ca73e0dc800697a84ae0048596063d10e06383610aec16e375808634ca73e00b8a320dc86de081800619c80fa97aa44e2b584ae06480120168bd20b885962dc82ba13b910e0d8871e0a1949a511940e02ea2b250a437305b808634c802e2dfa1aa3758b7e0218a3298e8d5e13f8d3a257896638542ab0aa9b7a16e9b490aac59e1749b6105bc01a081808634c802e00180a605ba1aa9cf899e2dc8b762df8b962ca416f) (ReplayFast.packedGroup 6 0x25884e07180ee08093762968dde75b438311f82a90dfcb628caa809000c766000436f6b285a66b941bb08c809e3d681b90d7c7f61fc435764d859e654432307d91b50bbdf3e75785ba7e742eb0ba889e22595310bad26222492750b0c04e0c7803d09dd2f210792d508fc3660b8422f0168432097421769f8ad204740b702d9229077ca2238c41ab0cc8079068cc1608e419396380e5060c1820649ef21159e65064c48a0e141837ec9e561179ed905dc46a1e6416b9b88809054d0f27c984766d0414b0e081de31a835d04ddebe7b180b268540bf6d99aba16f9bad01ac1360b0a13a02981aa2308402294a36e9a5820a05d805602f823e06488ee01a8802899a4aa1ef8cb232f8da63118a6a2be83b61ce406b0b0a13a02981aa230820a01580be9a581768db814a568847a0688069033dcfe6b6845a747406b02982c284e88c2082805602f814a06aa36e9a5817611e868a05a403f00180ce4eb803e528902a0b081521b29dfa195a0aa00b806a25689760858a3251285828e18dd6504957e0ba836e060827627fa4a6182415308b80ce4eb803e52884d2054422f001949e19f9449033d49e0138a1a033415356693f2375837d033c1525128322033949e00f94a208b8cd63368dd633e8e1a5214153512949e00182ee4908322033803e5288dbea04941218a8e9e38a9f5a054947e941802e03b96090c8c03e46594a10bbc322013403f527804e2868dc6001944a19f803e0338f3a3e299a238c95921a5902a33685ae16094864eb866200c841e504403f512803e28c804e3718a1a352844e0bb84be03b8356189821e2138eee0b844bf77e93ae001867e3e699060b29412057862a1078e926c18f6a35e9e0500fc04e371800600b947200f80ce19593ae64194121ac944a0af8bc100fd4720138dc6001803e512444f01382ee52189ae00691450bbe0a25278d860bb844e490800612f86b677e93ae28b944a1a8899e021990603b82f112fddfa4eb8006352902a50486b251282be18a8e962f08e9e564894224b94720438e2a3e285ee91c82fa364884e5b292dd113ddfa5794073113807112dc44e2aa408311380810b9c44e0b9420f1138ab9034c44e083408711380d1001c086001439f113839d12cc44e37444a71138db1128c44e325449b1138ed1124c44e59344831138d3111ec44e67f4473113880d11bc44e404446b113a741112c44e42a44471139099110c44e448443f113a48d10ec44e3854437113a47d10bc44e2e1442b113a639028c44e0284427113a6d50fcc44e82143ef11386490fac44e24143e31138de501bc44e01b43db113a7810f3c44e1c943c7113a3750ecc44e86a43af113a6510e9c44e97f4397113a5710e4c44e935438f113a4c90dec44e9134367113a3790c3c44e0de42a71139a1d0a0c44e67b425f113a091094c44e80542471288005014c44e01441fb1138365057c44e10e414b2f18005047c44e2f7407b1138445013c04e03391966178656556811e01e9492616808600197b21a8814a5c786b61b8802e03b8a3214382f226780d1052c14a01380ce465985e195955a1a882be6168d4a01e9492091811e021800618a8bc23a795926058e2a3e282fa9c78d9205084f660c414b01e804e195a341047c04e0338dbe01e91ee941814a610815e617865655697b21a8a3425ec804e195955a0af807a524824603b802e6168086001960a60c811e5c7862a054916d052d85a36f807a524a1623b78e92013985a0218006195955a5ec862a5c7811f0139946033407b01380ce828807a36f82a501ed85a01380ce82898423368a225ec9dfa556807a61786a20af8086001867e09984e69978f6a15f8e9218a919a5c7407b0139196033404f616807a013955a05282de08d98429418a22336822e5ec404f013807a48e404f5c7807a941814a013955a9ed97560479841013c086001985a01393725ac97b1052c04e524a34201e985a941980a143407b013937217e985a021800647b867200b97b2160814a5c785561a3841e5ac86625568e9a3a081fa5248c1e191861a610a7de1838cf21468dbe501985e55f8a8601e41fb61697b202180060139372052971e5ac955a107855616085fa5d5825e610912a33681f9052d85a5ec8d4e1608672013937217e808600184ca0a094920c3882a1a286c61b7955a03b8e6a61782520af8cf2344866a1908e9a3a795923a08e2a3e2861e7d68d9a06f814a1428b9e7a9430f0a0949200686f10a0d7b2013985a47b8282307984200ca341013d85a021800647b8036524830e19c802e5ec85823078646353984204d955a19782be1a4851a617866a3758e9e0138e2a5829f5a60c81525c7834b1b182590c3c036524a5065ec86f637598710a7c0861a0800509ee50679842639de89c29c041fb77f9f92785411f556985e195811e524802a5ec411f021800626282226168cda1a09359006c01a7ff82620a882de029802e03b8a320b88a023a28065006c036021800626b8232))) (q (q (ReplayFast.packedGroup 6 0x470a24e0168cbe32b800230684a1014cd860248b8a3ab852a059864e02c8bbe01441d34d78dc64d5410336180921d78eae36f81020168d860248b8a14a80aa1d7810a001837a0d3864e673405b02c8bb62ef80062d491c289382b62a184161e3805a5a0a1be06441032048d863ab80920018dbe04081662d4a24e32b800210381b314782cd059c75e2e2800614a810a02a834e02899da3f499c5028c00601b82a610980a246f80e608881660c9410336191c23ab40531d78b8a001852a042805202a834e673409336f8d8626b8eae063914636f8d863ab818e00180923c3a24e2d491c233d80029cf84720b3409336f8d863ab81d214a80922d3a7e20e69631024cdbe361852a07180060248cf6885a12a7fe84420d3864274d8582571a355024cdbe14a8eae06381d226b800663b8d362ce806e06c82329de834e19098e2040809273583ba74441c74c08dc64c241b3001806e26b82a2382a75a9d781b2064c07a0b4418f26b82362c3a6da84aa262017a2e689f411f139819102cc0b206380062df811e11b8ad610a82820e9820e12a802e0258306125836e417a3122e3418f02c8b7e001820e0478ad62b38d89058c3660b740b3004800600282de004c00608380b22b584ae000825e0048596063910e0d881621169eae1689ed1058c18e0aa9b7902cc00602c80fa07181620a185e609c428700182ca705416302c81c6001820e991816102cc006081820e02c82ba0b58285071c006071845a0a2820e03e82e62c4a6461659c1a00485d612642e700181c6116857e36e41c70a28006081820e62282e60b682d69919a7e02c81c50b9dac600182ba6a5907a0b2c5d60da428b001820e11984520a282ba0f585e66d0428b62582060b682d69919a7e2c480b216e9b41081c28a081846611498990aec006083a73e28b80068a382d10adc37a000a24d0aac18e1b385a26d841c707182aa6b3428f74d98da00742534c897d65ed42470b380cb37780ed027c09e26b80c908fe7e2027415f3e682ca05741732138172809814507ed5a607e42170b78f9a015806507ac3ce0f68de205741d326b8f01073d65e09b41cb37786e506cca6e0cc41ab37184f1062cdc20bf417b0d082e504eccd22e341371248005046c4b609140e310f8005034c3b200140b30f8800502bc07a001405b0d18cca010400b02283ae8e040030d98ade0f1806e56a805a046a77a04e82169d48cc600080b202b99b661a800a06c40b30e89c72038820e3128b521f4818902bc366046821617aa7522a380ae0ec80d20cd40af00082169d48a8e17a811a02b806e0e883c601695aa0d98c4a2d4841202c87d208381360cd9cb673081ce0e388b26ec40b301b8b52312800204683a256a836605e9cb602c9cc105ec06e2d48c4a00082169d48cc604e8ade9de83a256a836605e80b262e9aaa116800a711417b00082169d48cc604e8ade9de836606a98be0024003085a7522a385ea04680ae16880020ec80d205e40030d9806e56a811a08585ea9d480ae16881ea08f828e0e88c4a2d481ca08381367df9f6e0738001072c06e02b8b52312836656a811a08585ea9d485a207a823e0e887d2074845a03481c908fc3a27a99e9a038820e3128b521f480b27a841eb08585ea0f1805a07a9a11085d5aa0d9a53107ac13a2b7a77a04683c601685ea9d49a3661d9982331845a680800b1f7800a28241d36d680b26d441cb78c80b278a41b366a845a65d41ab712845a6ab418b71b99ae02c9c6504ec9da0d9a6e104dc32a6ac411b0348b9a02b83662b783160d98cca56a8119048caae0cb411b94ca751044db1a1179ba902bc0ae2a880d30f1800e56a83662b781a9002d5aa0f1800e0028ade03440af56a83c6003800a2b780d202b40e35668482048a73d034ca320ad811d02bc23e0f1805a004800e56a806e0d989e22808a060f280ae1f783ea330820e12087d21ff8c4a9958ca632888c256a833a0e881ca1d880e22e2813694980e60889aa61169c4102bc9e256a83669498aa20948a8e9d4404b3408189007c01e00184960ae8eba0b582da0669a7e06180ee4cb843a01ea3123778b8e356a36d007c04a00184960ae8eba02980360b582da066818603b9a7e10a8dde0078372140404b06c820a0e181b206599ca36e81ea0f980063ae84960ae80ae31282da06681c6061804a03487d210d842a0f68112132813a0468579034c2da0b599ca034821675040d31f881d2105928d02bc38606c81966728dba07a83e600184960ae8eba0b582da06681c6061829202b9bbe03483ee1489cd2102862e74f86064a140af012811602b8dfa1cf813a1f4a63106cc3860018eba44181b203b4387001859e17483827ab436f0db85d216799410dbd8fe16998d9071c2aa0db409712e800636e838203b80960719d5e06ccca23298799025c4ba0018dba0e1838275a8cda6b380966f081b204c8306638849603b905e0f6a3122e3820e9a580e63778d590e1c36a00141c712e800636e8382) (ReplayFast.packedGroup 6 0x182de3e68a3227e89ee2818436002404b00080aa0468049018c0a200182da02e95aa00084ae018844a02d83968a0810902ec10a00182460a080ba02882da0b580ca202819a41189120218a0a375a77d02ec0a20b682d600180e62dba6462da8cd209182822c68f85028cdde03b802e001812e0018246067800611b80a202e81e104bd5aa040404b0008aa20128421047c11e17585d2706411f0b19c79044c1e60a48011028c0a29d740ff0828b1e08040a30f2a169026c09a028404b175804902dc33e03f8aa202d85a61238151043cc4e6cf40bf239a70a02f8146007859e06540bf9c280bd039c11200180e604780e60438005047cd220664113348800603981120468282024cb5607880ba9918cd2417809217482f502ec0ba40685d60939c19044c0e600182ce043c46a56a8102042cdde00b404b43c815201290ed040ca3205a40bb179830902ac31a02a848e02e89f502ac0aa1b340e732780ed02fc8da05182ed013cfc201381126ea848a6e280026eb80be0978a727589b661699b7d013c48e121845a7f39e820009ff603980629dd804d039c48e1219fce0009ff61169e820978a727589f861699fa902fc0629dd80bd031c5d2169828d02ec0ba17585a27ab40bb71e85a671740b72a8833e37c845e442835102ac0aa6d885a26de40ab17585be6d2404b116848e01240a317983d5026c47e11485e66a6404b79f809a713830e29c806256a846a2a885a678d9ffa01291be8ce409b1759e45024c1fe086408727c826101ec8ea42284521169889016c05a17285a67a4405b0e29eb5009c33a0d08025010cf0201040530a08909013df8616f9cc900fc02a49f403b00a937900ccea634f401348f922a00c924a00486c600192463e88cfa3758c128c48dae096923600f89de3638ac25bc403300192461a0924600180322eb923200a803a134921500ed24600180322e9803e48f922a0138f8a668855e5648b9a352802a00e86a20af866e19a841a11781821699005013c02a00e80123ce81ca489403300a803a00480323da957248a8f3a641922500cd246352803a9c4923d004d2460018012492802a488922a06291c200f401300480061b28dd61299dfa41f8359004c0064888032156855200f921a376922249184b248a841e19f801209e40334859222491922a1a682be18a8e923da924648a867e3539222107803200f8dda1bd84b278286be48980120c4921900cd24648aa76648f402b013867200e8a42014805a354802a1a882be02e930a286831e489807a3da8f7a3879572043a182364894224b89362f982fa91c8efa050881e21387aa21092f900ac05200a8092489925a294805a029867200e930a52b80e62388a2e001803209d92d607a818a26786560218dde0049d0a0d39285024c05200a925a02497560394093013803a00a80524c2805a4968d5219ca74a087987d00ac05a19c803a3008f3a02e8f8a26e99a200a921649e807b19c811e900402b01685821a5867200e8f3a3e29592198800610799a230080a600a922200c924613980e5016c05a48a807a024925d01ec0524bc86ae01e4093853868a01ed32201680524bc804e19c803a88a8f8a668855e3358cda02d405b01492f233c804e029867200e89920c7864649780064c894ae039899e00c92da3a386aa4a2a7de06a855a21382ae4c74053014932277e927a1a88006340976e26b8c6e1da83aa08b80ee1b782f1014ddfa01480e6828a346001804e28b899e021a0a277e803a01689920c7807a377a30e2959262042924e02a864e695407b001802e49d80ee2e98d8e326926a11882e9016c04e3529dfa001867248586a20af805a488818a961803e3a48dde3da8e4e839405b77e800619c86b62e4814e03ba7662e98f6a7e69d7a3a48f5d014c04e00e8cda19c81de3de810e85f8f6a55c8e92352a74a08794ae77e800669a922a48586a20af862a364a2f2488a7de2e48c62053404f19c803a4dd8d4a001804e03994ae33681de48f8f6a3a495724c68f3a4c09dfa09992721a882be18a866a34292e1013c05248f803a28b80064dd931a300930277e92721a8899e021807a4a68a56016804e03b8d5a3378ba60b386de06680c6084407b193834e75686de75b405b34080064c6937629596fe013818a4b8405300e937626882363cb931a49c85ae828930100ee5063618eae014933e8c381c633c8b4e26980922e2800636f801214a834e193803a45c85523598e863a08e423e383f6026a316074950e52e8d4a4c8403b36180922e28dbe3ab801214a864e001834e0298672014933e2d38a422e481c633c824a00e80b232f8cae02888ae30181b20f48d0601e82cd00ec3de00e805a2ed826d016c9a62d388ba34b8b2e0908cd620f80e6237898a08885f63998e723438dee1d0a0c20a540130018b5289386f2000840e04085321458cae32e801222e8059040c00689380021bc8a860e7a30e04b805a0b340533618eae024800636f875e04081d20148b52)) (q (ReplayFast.packedGroup 5 0x28c81ea0b3404726b801a00b80330ac896a258a2160a880a628ca6da06ea77e1f0813d009c02e03b8a3202980267ff81020b8807e0178065009c01a28c808600489ae02980620a6805608d802625b8ada9c2a28208f402734aa4aa279401b018a7861e6800600483f2009849633d895e07c91ea0064027018a78633da0d64159ffa7ff401b0b682d60148185004c062004830200482a20188006110801226b801a8958e5a0df80ee067401b84a801302980620b6823208d809e004a01a88586ea835a2564da873a18880d28a0802d004c0a6027823608982d60b6806226b80ea03d801289598ee34da75a00c8b469dea75e1888ce60348cc60b3a28223981320518a0a0d581c1004ccf6340859233d896625780f603a806202980120068a0a04c87ce07382cd004e752004401b33d8966029801a2d4a4aa346812a2dd80bd006ccfa018a77e1e64013018a7861e68406885400b0048062002816e02340130e88012022806200280061b8801a0e483fa01184ca148852601680c203c802600180120e4800a0188072035807602d849e6a081226bb4077018800600483920028072035820200d81a66ce9bee76d9f22045807679b8e3a38481560b088c28238ab27bf40270698026312814a01c80d602e9b3a6fb9db67c8811601d9e6e38e8e12056881208588c9016c0621b8808a01185261ad85221b084ca004801a0fe80060e483a2002917a01c80aa0b78b6a028825201686767bb40bb3139eea127810d028c062001807203580ba2e980a26fb9b3a76d9ea619f81ae18092f102ec0620a780b776a9be60489ee502ac0620018162006407302a848e1229b826bc9a8a31a807102ac0aa07584860289dee7f083be70040ab6a49af66e89b9a06f8c5e0ef407306f83bd011c0060228446006c062002808d004c062002808e01880121b88006022842e07d401302a81b60188006002804600482a211a8019011d17a0a4807201140ab001808a018842e1b840730a4807202a84866644073122849e65f40474569989006c01a01886e21a2808a106800636f84120f080461b185221ad86c206d928a4a8924e4a9928619f82be5b18f39011c0060188071006c006018801a2b283fe07e401b02280621b88516001815e02280621b880b607d8006002917a03880ba0528cb205c8046006811102ec08a01886e202d800614583ce0388dde0c840b710b8005022c062002808902ada2a0a49ec9028dee67f08c5e7f1400b01880b2) (ReplayFast.packedGroup 4 0xcc00e0189e5217585d21699c5a742844a790402f12b801500ac00e0188b2a0014027006a75d008c0626ae85d66df401f1759ed5005c00e018804e7ca80de6d1400f00180164cb80b2029806203b8bbe0d2802227a8062005932e03b8c8210a800e9db812602c8b7e04ea62236e80960e0801e0319bca1bca69606f81368d5802a00f801293b402300580b203b8bbe10a800e0a08a321f78b7e02980622c68372006896e328a241006c0a60188d5a2678041005c0620a0801a1e680160248199006c002008819e0b68019008c0020a080622db9f9211b8cca0f2837605e8b8e57082f6173905a09a401b0008282004806206790460b58256020822a1bc401711a8049004c026018802e9fd826683d801a00489ae0298c6e0058b0e1e2802100bc01a7e4802700d802e009801a00489ae0188006063806e188a77e01182320b682d600c829a01480ae0a08e0a09589666834053006801201b89ae018807a0b382062b38d2a25b403300180a600c813e02c82820b34047006801201880260638622001806e0a8a29a2d38e0a064402f00989ae88f80a608e8c920688006006801201b84b20b34027006801226b80a6009800600b80ee01b82b2258896a011817e))))) (q (q (ReplayFast.packedGroup 3 0x8180162b380ee02c8bb60098a320078b120b5801216786f2006826e683a73e8dba13233186320d7802201aa696538a69e03f81062d4a7e5008c11286f997a670845a6714017003836a03e85d2061820601e82ce00580a601880b203b8a322ed8bbe00782d62daa6461bc9dfa03686b63348632282835e1f080ce03f8a5a00e81da07b9ac5007c00e0da82d200980fa047809a175827d005c02a00180020088006003806200583ae007803e7a2401f0088006018803200d845a007402301080626eb802a001802e008404300a8002001403f1169f3100dc06200c9c7e1168021) (ReplayFast.packedGroup 1 0x800a1bd400300080ee0044003003801200180020de80628934013001800e000806205d804a003c00600380a601882ce0da807a)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z3886:=zb 62 5 (by decide)
  have Z3954:=zp true [47] [16,32] 0 1 (by decide)
  have Z3974:=zp true [7,11] [16] 1 0 (by decide)
  have Z3976:=zp true [7,11] [32] 0 1 (by decide)
  have Z3982:=zp true [7,14] [16] 1 0 (by decide)
  have Z3984:=zp true [7,14] [32] 0 1 (by decide)
  have Z3989:=zp true [7,21] [16] 0 0 (by decide)
  have Z3990:=zp true [7,21] [16] 1 0 (by decide)
  have Z3991:=zp true [7,21] [32] 0 0 (by decide)
  have Z3992:=zp true [7,21] [32] 0 1 (by decide)
  have Z3996:=zp true [7,22] [32] 0 1 (by decide)
  have Z4004:=zp true [7,26] [32] 0 1 (by decide)
  have Z4008:=zp true [7,28] [32] 0 1 (by decide)
  have Z4024:=zp true [7,38] [32] 0 1 (by decide)
  have Z4026:=zp true [7,41] [16] 1 0 (by decide)
  have Z4028:=zp true [7,41] [32] 0 1 (by decide)
  have Z4030:=zp true [7,47] [16] 1 0 (by decide)
  have Z4032:=zp true [7,47] [32] 0 1 (by decide)
  have Z4036:=zp true [7,55] [32] 0 1 (by decide)
  have Z4044:=zp true [7,61] [32] 0 1 (by decide)
  have Z4048:=zp true [7,62] [32] 0 1 (by decide)
  have Z4054:=zp true [11,14] [16] 1 0 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4060:=zp true [11,19] [32] 0 1 (by decide)
  intro h16 h26 h70 h78 h88 h90 h92 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29605 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,22] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1025,(zp true [11,22,35] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R Z1992 u70 70),(zp true [37,38,55] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2816,(zp false [6,29,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z190,(zp true [22,26] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1163,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1163,Z1163⟩,⟨Z2178,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2178,Z2178⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1362,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨bk109.1.2.1.1.2,(zp false [3,20,24] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3359,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z767,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z767,Z767⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3735,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [14,21] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1091,Z1091⟩,⟨Z2046,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2838,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2838,Z2838⟩⟩,⟨⟨Z300,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z300,Z300⟩,⟨(R Z1196 u88 88),(zp true [14,37,55] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk43.2.1.1.2.1.2,(zp false [24,57] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 (R Z3104 u92 92) 124),(zp false [17,24,33] [] 0 0 (by decide)),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z512,(zp true [7,11,55] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u26 Z1415 26),(zp true [21,35,55] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3512,(zp false [20,24,63] [] 0 0 (by decide)),Z3512,Z3512⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,37,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1784,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1784,Z1784⟩,⟨(R u124 Z2668 124),(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3825,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,21] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1108,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1108,Z1108⟩,⟨Z2062,(zp false [3,39] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨Z2863,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2863,Z2863⟩⟩,⟨⟨Z340,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z340,Z340⟩,⟨(R u26 Z1255 26),(zp true [19,21,37] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3184,(zp false [17,51,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z565,(zp true [7,19,21] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u26 Z1537 26),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3575,(zp false [20,53,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z967,(zp true [7,55,62] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1876,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1876,Z1876⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3880,(zp false [24,53,57] [] 0 0 (by decide)),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z173,(zp true [21,35] [32] 0 1 (by decide)),Z173,Z173⟩,⟨(R Z1146 u70 70),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2091,(zp false [17,18] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u26 Z1318 26),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3266,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3266,Z3266⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,21,41] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 Z1606 96),(zp true [22,26,62] [] 0 0 (by decide)),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3658,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z3658,Z3658⟩⟩,⟨⟨Z997,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z997,Z997⟩,⟨bk109.1.1.2.1.2,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2773,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2773,Z2773⟩,⟨Z3996,(zp false [29,51,53] [] 0 0 (by decide)),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [11,22,55] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1996,(zp true [37,41,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2821,(zp false [6,39,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z194,(zp true [22,35] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1174,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1174,Z1174⟩,⟨Z2201,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2201,Z2201⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1382,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1382,Z1382⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3388,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1742,(zp true [22,41,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2640,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2640,Z2640⟩,⟨Z3758,(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1096,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1096,Z1096⟩,⟨Z2050,(zp true [41,55,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2843,(zp false [9,20,54] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z320,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z320,Z320⟩,⟨Z1202,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1202,Z1202⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,24,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,14,21] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(zp true [21,37,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3540,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u26 Z897 26),(zp true [7,37,62] [] 0 0 (by decide)),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u124 Z2672 124),(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3830,(zp false [24,29,39] [] 0 0 (by decide)),Z3830,Z3830⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1112,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1112,Z1112⟩,⟨Z2066,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2066,Z2066⟩,⟨Z2867,(zp false [9,24,57] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z346,(R (R (zp true [28,61] [32] 0 1 (by decide)) u93 93) u126 126),Z346,Z346⟩,⟨(R Z1304 u90 90),(zp true [19,21,55] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3235,(zp false [17,57,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,19,38] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1584,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3589,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z984,(zp true [11,14,22] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1884,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3884,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z177,(zp true [21,38] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1150,(zp true [14,21,38] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R Z2099 u112 112),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z366,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z366,Z366⟩,⟨(R u26 Z1322 26),(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u124 Z3295 124),(zp false [18,24,63] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,21,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1616,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1616,Z1616⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3683,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z3683,Z3683⟩⟩,⟨⟨Z1001,(zp true [11,21,26] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1943,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨(R Z2782 u126 126),(zp false [6,18,39] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z4026,(zp false [30,54,57] [] 0 0 (by decide)),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1063,(zp true [11,26,37] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z2017,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨Z2828,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [22,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1188,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1188,Z1188⟩,⟨Z2206,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2206,Z2206⟩,⟨(R u124 Z3089 124),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [7,11,22] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1397,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1397,Z1397⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3462,(zp false [20,24,29] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1772,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1772,Z1772⟩,⟨(R Z2653 u60 60),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3762,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1100,(zp true [11,35,55] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2054,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z2054,Z2054⟩,⟨Z2850,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z329,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z329,Z329⟩,⟨Z1208,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1208,Z1208⟩,⟨bk107.1.2.2.1.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3169,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3169,Z3169⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,14,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1487,(zp true [21,37,62] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3547,(zp false [20,29,63] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,(zp true [26,38,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2681,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩,⟨Z3866,(zp false [24,30,33] [] 0 0 (by decide)),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z159,(zp true [19,62] [16] 1 0 (by decide)),Z159,Z159⟩,⟨Z1126,(zp true [11,55,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z2076,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z2076,Z2076⟩,⟨Z2878,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z352,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z352,Z352⟩,⟨(R u26 Z1310 26),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨bk107.2.1.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3239,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1588,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3596,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z989,(zp true [11,14,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1888,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z1888,Z1888⟩,⟨Z2748,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2748,Z2748⟩,⟨Z3974,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z181,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z181,Z181⟩,⟨Z1154,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z2986 124),(zp false [17,18,53] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1326 26),(zp true [21,22,55] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk109.1.2.2.1.2,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3318,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(zp true [22,35,37] [] 0 0 (by decide)),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3708,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3708,Z3708⟩⟩,⟨⟨Z1005,(zp true [11,21,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1956,(zp true [35,38,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2786 u126 126),(zp false [6,20,54] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z4036,(zp false [39,51,54] [] 0 0 (by decide)),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1072,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1072,Z1072⟩,⟨Z2032,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z2032,Z2032⟩,⟨Z2834,(zp false [9,17,57] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1192,(zp true [14,35,55] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk43.1.2.2.2.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,11,37] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1408 u92 92),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3498,(zp false [20,24,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,35,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1779,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1779,Z1779⟩,⟨(R u124 Z2662 124),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3794,(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1104,(zp true [11,37,55] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2058,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2058,Z2058⟩,⟨Z2856,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z333,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z333,Z333⟩,⟨(R Z1222 u32 32),(zp true [19,21,22] [] 0 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3180,(zp false [17,29,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1519,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3569,(zp false [20,33,53] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z936,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1862,(zp true [26,41,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3875,(zp false [24,39,53] [] 0 0 (by decide)),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,(zp true [21,26] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R (R Z1142 u70 70) u88 88),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2082,(zp false [6,54] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨(R Z2889 u88 88),(zp false [9,33,39] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z356,(zp true [37,41] [16] 1 0 (by decide)),Z356,Z356⟩,⟨(R u26 Z1314 26),(zp true [19,37,41] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk45.1.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3261,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1592,(zp true [22,26,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3641,(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z993,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z993,Z993⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2757,(zp false [6,9,53] [] 0 0 (by decide)),Z2757,Z2757⟩,⟨Z3989,(zp false [29,30,53] [] 0 0 (by decide)),Z3989,Z3989⟩⟩⟩,⟨⟨⟨Z186,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z186,Z186⟩,⟨Z1159,(zp true [14,22,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2155,(zp false [17,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z386,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z386,Z386⟩,⟨(R u26 Z1330 26),(zp true [21,26,35] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3326,(zp false [18,30,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z724,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z724,Z724⟩,⟨(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(zp true [22,37,38] [] 0 0 (by decide)),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3716,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z1009,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1009,Z1009⟩,⟨Z1972,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1972,Z1972⟩,⟨Z2797,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩,⟨Z4056,(zp false [51,53,54] [] 0 0 (by decide)),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,22] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(zp true [11,22,37] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R Z1993 u70 70),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2817,(zp false [6,29,54] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z191,(R (zp true [22,28] [16] 1 0 (by decide)) u93 93),Z191,Z191⟩,⟨Z1164,(zp true [14,26,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2195,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2195,Z2195⟩,⟨bk107.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1365,(zp true [21,26,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3372,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,26,55] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,38,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3738,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(zp true [14,22] [32] 0 1 (by decide)),Z35,Z35⟩,⟨(R Z1093 u93 93),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2047,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2047,Z2047⟩,⟨Z2839,(zp false [9,20,33] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z308,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z308,Z308⟩,⟨(R Z1197 u88 88),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2225 43),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,(zp false [17,24,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1416 26),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3517,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2669 124),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3826,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [19,22] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1109,(zp true [11,41,55] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2063,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),Z2063,Z2063⟩,⟨Z2864,(zp false [9,24,29] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z341,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),Z341,Z341⟩,⟨Z1296,(zp true [19,21,38] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u70 70) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3211,(zp false [17,53,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,19,26] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 (R u78 Z1559 78) 96),(zp true [21,41,62] [] 0 0 (by decide)),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3577,(zp false [20,54,57] [] 0 0 (by decide)),Z3577,Z3577⟩⟩,⟨⟨Z968,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z968,Z968⟩,⟨Z1878,(zp true [26,55,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3881,(zp false [24,53,63] [] 0 0 (by decide)),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z174,(zp true [21,37] [16] 1 0 (by decide)),Z174,Z174⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2094,(zp false [17,20] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z363,(zp true [37,62] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u26 Z1319 26),(zp true [19,55,62] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3267,(zp false [18,24,30] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u96 Z1607 96),(R (zp true [22,28,37] [] 0 0 (by decide)) u93 93),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3672,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z998,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z998,Z998⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2776,(zp false [6,17,53] [] 0 0 (by decide)),Z2776,Z2776⟩,⟨Z4004,(zp false [29,53,54] [] 0 0 (by decide)),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1997,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1997,Z1997⟩,⟨Z2822,(zp false [9,17,20] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [22,38] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1185,(zp true [14,26,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2202,(zp false [20,39] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R u124 Z3079 124),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1383,(R (zp true [21,28,37] [] 0 0 (by decide)) u93 93),Z1383,Z1383⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3437,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z776,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z776,Z776⟩,⟨Z1754,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨Z2647,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩,⟨Z3759,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1097,(zp true [11,35,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2051,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨Z2844,(zp false [9,20,57] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z321,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z321,Z321⟩,⟨Z1204,(zp true [14,41,62] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨bk107.2.1.1.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,14,22] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1471,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1471,Z1471⟩,⟨(R u16 Z2454 16),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3543,(zp false [20,29,30] [] 0 0 (by decide)),Z3543,Z3543⟩⟩,⟨⟨Z921,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z921,Z921⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,37,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2673,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z2673,Z2673⟩,⟨Z3831,(zp false [24,29,53] [] 0 0 (by decide)),Z3831,Z3831⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1113,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1113,Z1113⟩,⟨Z2067,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z2067,Z2067⟩,⟨Z2869,(zp false [9,24,63] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z347,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z347,Z347⟩,⟨(R (R Z1305 u90 90) u93 93),(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3236,(zp false [18,20,24] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z589,(zp true [7,19,41] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1585,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3591,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z985,(zp true [11,14,26] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1885,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1885,Z1885⟩,⟨Z2731,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2731,Z2731⟩,⟨Z3885,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z178,(zp true [21,41] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1151,(zp true [14,21,41] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z2100 u112 112),(zp false [17,24] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2946,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u26 Z1323 26),(zp true [21,22,38] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u78 Z703 78),(zp true [7,22,26] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1618,(R (zp true [22,28,55] [] 0 0 (by decide)) u93 93),Z1618,Z1618⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3684,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),Z3684,Z3684⟩⟩,⟨⟨Z1002,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z1002,Z1002⟩,⟨Z1944,(zp true [35,37,55] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2783,(zp false [6,18,54] [] 0 0 (by decide)),Z2783,Z2783⟩,⟨Z4028,(zp false [30,54,63] [] 0 0 (by decide)),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1065,(zp true [11,26,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z2020,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨Z2830,(zp false [9,17,29] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1189,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1189,Z1189⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u124 Z3090 124),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,11,26] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z1403,Z1403⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3464,(zp false [20,24,30] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1774,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨(R Z2654 u60 60),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3763,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1101,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1101,Z1101⟩,⟨Z2055,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2055,Z2055⟩,⟨Z2852,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z330,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z330,Z330⟩,⟨Z1211,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1211,Z1211⟩,⟨bk107.2.1.1.2.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3173,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3173,Z3173⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1488,(zp true [21,38,41] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨(R u49 Z2505 49),(zp false [3,30,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3563,(zp false [20,30,53] [] 0 0 (by decide)),Z3563,Z3563⟩⟩,⟨⟨Z932,(zp true [7,41,55] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1853,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3868,(zp false [24,30,54] [] 0 0 (by decide)),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,(zp true [21,22] [16] 1 0 (by decide)),Z160,Z160⟩,⟨Z1128,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨Z2078,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),Z2078,Z2078⟩,⟨Z2880,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2880,Z2880⟩⟩,⟨⟨Z353,(zp true [35,55] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u26 Z1311 26),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,9,17] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3246,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,19,62] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1589,(zp true [22,26,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R (R (zp false [5,9,27] [] 0 0 (by decide)) u70 70) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z990,(zp true [11,14,41] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1889,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1889,Z1889⟩,⟨Z2749,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2749,Z2749⟩,⟨Z3976,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z182,(zp true [21,55] [16] 1 0 (by decide)),Z182,Z182⟩,⟨Z1155,(zp true [14,21,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,18,63] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1327 26),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3320,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [7,22,55] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 (R (R Z1673 u88 88) u92 92) 96),(zp true [22,35,38] [] 0 0 (by decide)),(R u96 (R (R Z1673 u88 88) u92 92) 96),(R u96 (R (R Z1673 u88 88) u92 92) 96)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3710,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z1006,(zp true [11,21,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1959,(zp true [35,41,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2787,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩,⟨(R Z4044 u126 126),(zp false [39,53,54] [] 0 0 (by decide)),(R Z4044 u126 126),(R Z4044 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1084,(zp true [11,26,62] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨Z2041,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2041,Z2041⟩,⟨Z2835,(zp false [9,17,63] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1193,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1193,Z1193⟩,⟨bk43.1.2.2.1.2.2,(zp false [24,39] [46] 0 1 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,11,38] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1409 u92 92),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2382,(zp false [3,24,53] [] 0 0 (by decide)),Z2382,Z2382⟩,⟨Z3500,(zp false [20,24,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1780,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z1780,Z1780⟩,⟨(R u124 Z2663 124),(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3799,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1105,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z2059,(zp false [3,24] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨Z2859,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z334,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z334,Z334⟩,⟨(R Z1223 u32 32),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3181,(zp false [17,29,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,55] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1524 26),(zp true [21,38,62] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3570,(zp false [20,39,54] [] 0 0 (by decide)),Z3570,Z3570⟩⟩,⟨⟨Z941,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z941,Z941⟩,⟨Z1863,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3876,(zp false [24,39,54] [] 0 0 (by decide)),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z166,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),Z166,Z166⟩,⟨(R Z1143 u88 88),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2085,(zp false [9,20] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨(R Z2890 u88 88),(zp false [9,33,53] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [37,41] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1315 26),(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk45.2.1.1.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3262,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z3262,Z3262⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [7,21,35] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1603 96),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3652,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z3652,Z3652⟩⟩,⟨⟨Z994,(zp true [11,14,62] [] 0 0 (by decide)),Z994,Z994⟩,⟨bk45.1.2.1.1.1,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2763,(zp false [6,9,54] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3990,(zp false [29,30,54] [] 0 0 (by decide)),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z187,(zp true [21,62] [16] 1 0 (by decide)),Z187,Z187⟩,⟨Z1160,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1160,Z1160⟩,⟨Z2175,(zp false [17,53] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,20,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1333 26),(zp true [21,26,37] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk109.1.2.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3339,(zp false [18,30,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,26,37] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(zp true [22,37,41] [] 0 0 (by decide)),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3719,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z1010,(zp true [11,21,62] [] 0 0 (by decide)),Z1010,Z1010⟩,⟨Z1983,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1983,Z1983⟩,⟨Z2807,(zp false [6,24,54] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z4060,(zp false [53,57,63] [] 0 0 (by decide)),Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,22,41] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1994 u70 70),(zp true [37,41,55] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2818,(zp false [6,30,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z192,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),Z192,Z192⟩,⟨Z1167,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1167,Z1167⟩,⟨Z2197,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2197,Z2197⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [55,62] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1371,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨(R u109 Z2328 109),(zp false [3,20,30] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩,⟨Z3739,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1094 u93 93),(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2048,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2840,(zp false [9,20,51] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z309,(zp true [26,37] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R Z1198 u88 88),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,11,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1421,(zp true [21,35,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3519,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z883,(zp true [7,37,55] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,35,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2670,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u70 70) u92 92),Z2670,Z2670⟩,⟨Z3827,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [19,22] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1110,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1110,Z1110⟩,⟨Z2064,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨Z2865,(zp false [9,24,39] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z343,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z343,Z343⟩,⟨(R (R Z1301 u90 90) u93 93),(zp true [19,21,41] [] 0 0 (by decide)),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3232,(zp false [17,53,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1572,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3578,(zp false [20,57,63] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z970,(zp true [11,14,19] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1879,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3882,(zp false [24,57,63] [] 0 0 (by decide)),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z175,(zp true [21,37] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1148,(zp true [14,21,35] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z2096 u112 112),(zp false [17,20] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1320 26),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3272,(zp false [18,24,53] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,21,55] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 Z1608 96),(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3680,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z3680,Z3680⟩⟩,⟨⟨Z999,(zp true [11,19,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk109.1.1.2.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2779,(zp false [6,17,57] [] 0 0 (by decide)),Z2779,Z2779⟩,⟨(R Z4008 u93 93),(zp false [29,53,57] [] 0 0 (by decide)),(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1042,(zp true [11,22,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z2003,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2003,Z2003⟩,⟨Z2823,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2823,Z2823⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [22,38] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1186,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1186,Z1186⟩,⟨Z2203,(zp false [20,63] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u124 Z3080 124),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,11,19] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1385,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Z1385,Z1385⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3439,(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1768,(zp true [22,41,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2650 u60 60),(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3760,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1098,(zp true [11,35,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2052,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z2052,Z2052⟩,⟨Z2846,(zp false [9,20,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z323,(zp true [26,55] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1205,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1205,Z1205⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,14,26] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1477,(zp true [21,37,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u16 Z2455 16),(zp false [3,29,39] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3545,(zp false [20,29,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z922,(zp true [7,38,55] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1833,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1833,Z1833⟩,⟨(R u124 Z2674 124),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3854,(zp false [24,29,57] [] 0 0 (by decide)),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z141,Z141⟩,⟨Z1114,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1114,Z1114⟩,⟨Z2068,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),Z2068,Z2068⟩,⟨Z2872,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z348,(zp true [35,37] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u26 Z1308 26),(zp true [19,21,62] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3237,(zp false [18,20,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z593,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z593,Z593⟩,⟨Z1586,(zp true [21,55,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3593,(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z986,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z986,Z986⟩,⟨Z1886,(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),Z1886,Z1886⟩,⟨Z2734,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩,⟨Z3886,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z179,(zp true [21,41] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1152,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1152,Z1152⟩,⟨(R Z2101 u112 112),(zp false [17,24] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u26 Z2965 26),(zp false [17,18,39] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [41,55] [16] 1 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1324 26),(zp true [21,22,41] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk109.1.2.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u96 Z3299 96),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1624 u93 93),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3688,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3688,Z3688⟩⟩,⟨⟨Z1003,(zp true [11,21,35] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1949,(zp true [35,38,41] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2784 u126 126),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨(R Z4030 u112 112),(zp false [33,39,53] [] 0 0 (by decide)),(R Z4030 u112 112),(R Z4030 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,55] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1067,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1067,Z1067⟩,⟨Z2021,(zp true [38,41,55] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2831,(zp false [9,17,39] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1190,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1190,Z1190⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 Z3092 124),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z489,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z489,Z489⟩,⟨Z1404,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1404,Z1404⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3465,(zp false [20,24,33] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(zp true [7,35,37] [] 0 0 (by decide)),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z1775,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨(R u124 Z2659 124),(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3769,(R (zp false [23,53,63] [] 0 0 (by decide)) u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,55] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1102,(zp true [11,37,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2056,(zp false [3,9] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2853,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z331,(zp true [26,62] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1214,(zp true [14,55,62] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨bk107.2.1.1.1.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3176,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,38] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1489,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk113.1.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3564,(zp false [20,30,54] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1858,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3873,(zp false [24,30,63] [] 0 0 (by decide)),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z161,(zp true [21,22] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1130,(zp true [14,19,21] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z2079,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2079,Z2079⟩,⟨Z2887,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2887,Z2887⟩⟩,⟨⟨Z354,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z354,Z354⟩,⟨(R u26 Z1312 26),(zp true [19,22,62] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3258,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [7,21,22] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1590,(zp true [22,26,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨Z2522,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨Z3620,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z991,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z991,Z991⟩,⟨Z1890,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1890,Z1890⟩,⟨Z2750,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2750,Z2750⟩,⟨Z3982,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z184,(zp true [21,55] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1156,(zp true [14,22,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2999,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z372,(zp true [41,62] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u26 Z1328 26),(zp true [21,22,62] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3321,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3713,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3713,Z3713⟩⟩,⟨⟨Z1007,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z1007,Z1007⟩,⟨Z1962,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨Z2795,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩,⟨Z4048,(zp false [39,53,57] [] 0 0 (by decide)),Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1089 u93 93),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z2043,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2043,Z2043⟩,⟨Z2836,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),(zp true [22,62] [16] 1 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1194,(zp true [14,37,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk43.1.2.1.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 (R Z3102 u92 92) 124),(zp false [17,24,29] [] 0 0 (by decide)),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,11,41] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1410 u92 92),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3505,(zp false [20,24,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,35,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1781,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1781,Z1781⟩,⟨(R u124 Z2665 124),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3810,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1106,(zp true [11,37,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2060,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2060,Z2060⟩,⟨Z2860,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z335,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z335,Z335⟩,⟨(R Z1226 u32 32),(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u107 Z2241 107),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3182,(zp false [17,30,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1526 26),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3572,(zp false [20,51,57] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z957,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z957,Z957⟩,⟨Z1867,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1867,Z1867⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3878,(zp false [24,39,57] [] 0 0 (by decide)),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z167,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),Z167,Z167⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2087,(zp false [9,33] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨(R Z2891 u88 88),(zp false [9,39,53] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z359,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z359,Z359⟩,⟨(R u26 Z1316 26),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,9,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3263,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z618,(zp true [7,21,37] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u96 Z1604 96),(zp true [22,26,55] [] 0 0 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3653,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3653,Z3653⟩⟩,⟨⟨Z995,(zp true [11,19,21] [] 0 0 (by decide)),Z995,Z995⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2770,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2770,Z2770⟩,⟨Z3991,(zp false [29,30,57] [] 0 0 (by decide)),Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z188,(zp true [21,62] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1161,(zp true [14,22,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2176,(zp false [17,57] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,20,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1360,(zp true [21,26,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3352,(zp false [18,57,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z750,(zp true [7,26,38] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1678,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1678,Z1678⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3722,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z1018,(zp true [11,22,26] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1990,(zp true [37,38,41] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2810,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2810,Z2810⟩,(zp true [11,21] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1995 u70 70),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2820,(zp false [6,39,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z193,(zp true [22,35] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1173,(zp true [14,26,55] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2200,(zp false [20,24] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1381,(zp true [21,26,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2329,(zp false [3,20,39] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3378,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,26,62] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1731,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨Z2634,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2634,Z2634⟩,⟨Z3756,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1095,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1095,Z1095⟩,⟨Z2049,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2841,(zp false [9,20,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z310,(zp true [26,38] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R Z1199 u88 88),(zp true [14,41,55] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,14,19] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u26 Z1427 26),(zp true [21,37,38] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3524,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,37,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 Z2671 124),(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3829,(zp false [24,29,30] [] 0 0 (by decide)),Z3829,Z3829⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [19,26] [16] 1 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1111,(zp true [11,41,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2065,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2065,Z2065⟩,⟨Z2866,(zp false [9,24,53] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨Z344,(R (R (zp true [28,61] [16] 1 0 (by decide)) u93 93) u126 126),Z344,Z344⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3234,(zp false [17,54,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z579,(zp true [7,19,37] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1583,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1583,Z1583⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3579,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z983,(zp true [11,14,21] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1882,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3883,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z176,(zp true [21,38] [16] 1 0 (by decide)),Z176,Z176⟩,⟨Z1149,(zp true [14,21,37] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R Z2097 u112 112),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z365,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z365,Z365⟩,⟨(R u26 Z1321 26),(zp true [21,22,26] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2312 45),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3278,(zp false [18,24,54] [] 0 0 (by decide)),Z3278,Z3278⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1615,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),Z1615,Z1615⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3682,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z3682,Z3682⟩⟩,⟨⟨Z1000,(zp true [11,21,22] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨bk109.1.2.1.1.1,(zp true [35,37,41] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2781 u126 126),(zp false [6,18,29] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z4024,(zp false [29,53,63] [] 0 0 (by decide)),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1044,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1044,Z1044⟩,⟨Z2006,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z2006,Z2006⟩,⟨Z2827,(zp false [9,17,24] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [22,41] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1187,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1187,Z1187⟩,⟨Z2204,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2204,Z2204⟩,⟨(R u124 Z3083 124),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z459,(zp true [7,11,21] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1386,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1386,Z1386⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3460,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1770,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨Z2651,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z2651,Z2651⟩,⟨Z3761,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1099,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1099,Z1099⟩,⟨Z2053,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨Z2847,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z328,(zp true [26,55] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1207,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1207,Z1207⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1483,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1483,Z1483⟩,⟨Z2456,(zp false [3,29,53] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3546,(zp false [20,29,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨Z2677,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2677,Z2677⟩,⟨Z3861,(zp false [24,29,63] [] 0 0 (by decide)),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z158,Z158⟩,⟨Z1115,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨Z2069,(R (R (zp false [5,27] [46] 0 1 (by decide)) u70 70) u92 92),Z2069,Z2069⟩,⟨Z2877,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z349,(zp true [35,41] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R u26 Z1309 26),(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,6,30] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3238,(zp false [18,20,63] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z606,(zp true [7,19,55] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1587,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1587,Z1587⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3595,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z988,(zp true [11,14,35] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1887,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u93 93) u126 126),Z1887,Z1887⟩,⟨Z2743,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z2743,Z2743⟩,⟨(R Z3954 u112 112),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z3954 u112 112),(R Z3954 u112 112)⟩⟩⟩,⟨⟨⟨Z180,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z180,Z180⟩,⟨Z1153,(zp true [14,21,55] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z2975 124),(zp false [17,18,51] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z369,(zp true [41,55] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u26 Z1325 26),(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 (R u96 Z3308 96) 124),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [7,22,41] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u96 Z1655 96),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3707,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3707,Z3707⟩⟩,⟨⟨Z1004,(zp true [11,21,37] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1955,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨(R Z2785 u126 126),(zp false [6,20,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨(R Z4032 u112 112),(zp false [39,51,53] [] 0 0 (by decide)),(R Z4032 u112 112),(R Z4032 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1071,(zp true [11,26,55] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z2022,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2833,(zp false [9,17,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [22,55] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1191,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1191,Z1191⟩,⟨bk43.2.1.1.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 Z3099 124),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,11,35] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1407 u92 92),(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3471,(zp false [20,24,39] [] 0 0 (by decide)),Z3471,Z3471⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,35,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1778,(zp true [22,55,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2660,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z2660,Z2660⟩,⟨Z3793,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,(zp true [14,55] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1103,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1103,Z1103⟩,⟨Z2057,(zp false [3,17] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2855,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z332,(zp true [26,62] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1220,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1220,Z1220⟩,⟨bk107.1.2.1.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3179,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3179,Z3179⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,14,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1490,(zp true [21,38,55] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3566,(zp false [20,30,57] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨(R Z934 u90 90),(zp true [7,41,62] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,(zp true [26,41,55] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u70 70) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3874,(zp false [24,33,53] [] 0 0 (by decide)),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z162,(zp true [21,26] [16] 1 0 (by decide)),Z162,Z162⟩,⟨Z1139,(zp true [14,19,22] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z2081,(zp false [6,39] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨(R Z2888 u88 88),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1313 26),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3260,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,21,26] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1591,(zp true [22,26,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3633,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z992,(zp true [11,14,55] [] 0 0 (by decide)),Z992,Z992⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2754,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2754,Z2754⟩,⟨Z3984,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z185,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z185,Z185⟩,⟨Z1157,(zp true [14,22,37] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u26 Z1329 26),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨bk109.2.1.1.1.2,(zp false [3,18,30] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3322,(zp false [18,29,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [7,22,62] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),(zp true [22,35,55] [] 0 0 (by decide)),(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3715,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3715,Z3715⟩⟩,⟨⟨Z1008,(zp true [11,21,55] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1964,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1964,Z1964⟩,⟨Z2796,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Z2796,Z2796⟩,⟨Z4054,(zp false [39,53,63] [] 0 0 (by decide)),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [14,21] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1090 u93 93),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z2044,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨Z2837,(zp false [9,20,24] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R Z272 u14 14),(zp true [22,62] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1195 u88 88),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨bk43.1.2.1.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 (R Z3103 u92 92) 124),(zp false [17,24,30] [] 0 0 (by decide)),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1411 u92 92),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,24,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3506,(zp false [20,24,57] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1782,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),Z1782,Z1782⟩,⟨Z2666,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),Z2666,Z2666⟩,⟨Z3816,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [19,21] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1107,(zp true [11,38,55] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2061,(zp false [3,39] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2861,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z336,(R (R (zp true [28,47] [16] 1 0 (by decide)) u93 93) u112 112),Z336,Z336⟩,⟨Z1254,(zp true [19,21,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2242,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z2242,Z2242⟩,⟨Z3183,(zp false [17,39,57] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z559,(zp true [7,14,62] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1528,(zp true [21,41,55] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3574,(zp false [20,53,57] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z959,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z959,Z959⟩,⟨Z1873,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3879,(zp false [24,51,53] [] 0 0 (by decide)),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z172,(zp true [21,35] [16] 1 0 (by decide)),Z172,Z172⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [14,21,22] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2088,(zp false [9,51] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨(R Z2892 u88 88),(zp false [9,39,57] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [37,55] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u26 Z1317 26),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk45.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3264,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),Z3264,Z3264⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,21,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u96 Z1605 96),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3654,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),Z3654,Z3654⟩⟩,⟨⟨Z996,(zp true [11,19,22] [] 0 0 (by decide)),Z996,Z996⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u93 93) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2772,(zp false [6,17,24] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3992,(zp false [29,39,53] [] 0 0 (by decide)),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z189,(zp true [22,26] [16] 1 0 (by decide)),Z189,Z189⟩,⟨Z1162,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨Z2177,(zp false [17,57] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,20,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1361,(zp true [21,26,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3357,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z764,(zp true [7,26,41] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,38,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3733,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1019,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),Z1019,Z1019⟩,⟨(R Z1991 u70 70),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2815,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2815,Z2815⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
