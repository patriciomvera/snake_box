import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s35345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 12550660251) (lf 918817891967795224) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957843482) (lf 122608164306980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 846766899831537684) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 9298086841542593069086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 1062965523287736382) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 114361827065936) (lf 1925315) (lf 1925315))) (node (node (lf 2080514063) (lf 954870333587488792) (lf 2080514063) (lf 2080514063)) (node (lf 97318390292645) (lf 123157785346106) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 8781442887394336833544) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167084) (lf 792724801667334182) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013756563) (lf 1966115) (lf 12013756563) (lf 12013756563)) (node (lf 63225878470707) (lf 950367282910494732) (lf 63225878470707) (lf 63225878470707)) (node (lf 132506252353737) (lf 103363489202188) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727732084845) (lf 1062963873886077008) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597579) (lf 3457325) (lf 1597579) (lf 1597579)) (node (lf 88521357615247) (lf 123155503644696) (lf 88521357615247) (lf 88521357615247)) (node (lf 7010609527555859234970) (lf 950367284655325222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820749) (lf 765702107344224292) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261243017) (lf 3342691) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 7600959370658021179432) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 8781280757807751200776) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 10738368616) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 878294296917508126) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915460010125) (lf 139651667968076) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 936823497069035528) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 1071947978564812838) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136283283) (lf 927853686511222860) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061900174174208146) (lf 1004417075643023374) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 1071944681774759950) (lf 1744981) (lf 1744981)) (lf 17114816703))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837821472912) (lf 12482723868) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341815) (lf 116009886187562) (lf 4228341815) (lf 4228341815)) (node (lf 778271) (lf 936839992696242214) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 97318121824393) (lf 139649520484396) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 103364831543304) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353596925313064) (lf 8781415881189735350308) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 79724190736521) (lf 918828892922937388) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449485351) (lf 7822338331533634011208) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125297862) (lf 103364831576076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919390896) (lf 93466273841194) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893331) (lf 86871082516496) (lf 10268893331) (lf 10268893331)) (node (lf 12148056213) (lf 116008409792532) (lf 12148056213) (lf 12148056213)) (node (lf 679959) (lf 792711606722494478) (lf 679959) (lf 679959)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 92369580261406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044446) (lf 1071972721737187378) (lf 139650796044446) (lf 139650796044446)) (node (lf 942181) (lf 103365905481776) (lf 942181) (lf 942181))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1053936882281627786) (lf 7822338320538517733428) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928551710789) (lf 846767998537875464) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 103365099814948) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 97317584773257) (lf 13087752250) (lf 97317584773257) (lf 97317584773257)) (node (lf 3288703017) (lf 950352988990685192) (lf 3288703017) (lf 3288703017)) (node (lf 12396576851988690042896) (lf 7231871351402665394188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 96764808724528) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 109960827043856) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 116011631378500) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 1071934784022577166) (lf 6510288969) (lf 6510288969)) (lf 3457297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 86871619387416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 950373881590972452) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 6567833605142233874452) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 3539291) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540137479) (lf 7822230227550390878248) (lf 56628540137479) (lf 56628540137479)) (node (lf 125908377182341) (lf 1062965523690389572) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 12617777268) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 107212987154460) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460059301) (lf 112163608428616) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 882808890184990728) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007367613317292) (lf 8781451911086266007590) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46730922074131) (lf 16912769148) (lf 46730922074131) (lf 46730922074131)) (node (lf 92487031301390908245950482) (lf 950340894765252622) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8855446076609906966728) (lf 720657313769357326) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16980484317) (lf 1071986466303623276) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 105014032031887) (lf 7822320290746845429784) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 1062965521677123622) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 855774099891798052) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128487) (lf 1080980470076440616) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503777927) (lf 6493893499862860808200) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 6494001601647080685604) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 10940039198) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936768500368374268044) (lf 138552290541646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 6493893502061884063756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374734) (lf 792727000690589738) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 810731505810817156) (lf 131955624009812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 1071979316391034894) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 738668411193950222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114833137))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 123156108083344) (lf 14227767324) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341883) (lf 122608164405296) (lf 8523341883) (lf 8523341883)) (node (lf 1826975) (lf 91270203473958) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11342749833) (lf 100067638165556) (lf 11342749833) (lf 11342749833)) (node (lf 114362699792520) (lf 1071944681372106760) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449960491) (lf 7674638258362913259556) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 12214255651) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228210727) (lf 1080977173957427276) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092016033906830) (lf 87970326315020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 137455262646450) (lf 855787295105073200) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 10671546515) (lf 7527028265980833103888) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680295) (lf 122606687879206) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 936852086116188174) (lf 581655) (lf 581655)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 99517413531813) (lf 94568603549726) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 116011631607876) (lf 614467) (lf 614467)) (node (lf 876611) (lf 96767761514544) (lf 876611) (lf 876611))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8781397851398063046664) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 8781532974780047196196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6493974569610265067656) (lf 13423370312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1369121227708629008) (lf 116011094310920) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858316945) (lf 765688910251900940) (lf 114912858316945) (lf 114912858316945)) (node (lf 8255266875) (lf 855781793520402482) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805780629) (lf 123154966773776) (lf 10805780629) (lf 10805780629)) (node (lf 1499317) (lf 14966587496) (lf 1499317) (lf 1499317)) (node (lf 1007709) (lf 747685509006147604) (lf 1007709) (lf 1007709)) (lf 3293461)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 1279072873654419468) (lf 94568200896536) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 138001394393267) (lf 1071972720797663268) (lf 138001394393267) (lf 138001394393267)) (node (lf 1663131) (lf 792714906062684180) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 127004935774343) (lf 109962437656616) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670170696942895236) (lf 1071986467847127148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1071961175657136190) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124972175) (lf 1597468) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884139) (lf 16107765832) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 1071960074534895624) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1062952877293404198) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801155093) (lf 17046683715) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213615283) (lf 1004392886386851854) (lf 133603213615283) (lf 133603213615283)) (node (lf 696403) (lf 765699907113009166) (lf 696403) (lf 696403)) (node (lf 1139548160517701820) (lf 130849669234792) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843104910) (lf 918826688060915740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 950357389318963242) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386013) (lf 1062939682751217700) (lf 16980386013) (lf 16980386013))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 57727112224777) (lf 102266124582956) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 8781289765007005958152) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7674593222366639472676) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 918841536971112478) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707709974640019669132) (lf 138552693194836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 8781289767206029213708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107217) (lf 936852087995236394) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087049461892) (lf 139654084452478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387172460461588500) (lf 950350790772703252) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120960574963860) (lf 747675610448707598) (lf 120960574963860) (lf 120960574963860)) (lf 17114734817))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 17046683676) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 116010288840752) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 855777398426681386) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959791659) (lf 113261777895476) (lf 3959791659) (lf 3959791659)) (node (lf 7181295691) (lf 6567779555349635563528) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 846774597486788644) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817679) (lf 900827140072210486) (lf 114909770817679) (lf 114909770817679)) (node (lf 7449600043) (lf 9372081013107238862932) (lf 7449600043) (lf 7449600043)) (node (lf 44535523155985) (lf 6272631652368769122316) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329300533) (lf 1062952877964492848) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 94567664025616) (lf 12282159239) (lf 12282159239)) (node (lf 11437512780695877238806) (lf 122607358967856) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728663) (lf 103363623419918) (lf 1728663) (lf 1728663)) (lf 3178761))) (node (node (node (lf 22541129293831) (lf 3490127) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517413499013) (lf 109961766567966) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 14966816872) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 103366039699506) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 878288798956634136) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 7231889363602151653384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 6567806593440074252326) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7674638256168252850312) (lf 13825761358) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132503030800529) (lf 122604674154504) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085573265) (lf 8781442889593360089100) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980598971) (lf 936853188714823742) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 7822320286348798918672) (lf 1269787) (lf 1269787)) (node (lf 12148088985) (lf 14966587508) (lf 12148088985) (lf 12148088985)) (node (lf 1007691) (lf 103364831641620) (lf 1007691) (lf 1007691)) (lf 3375389)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 109961363914776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911211163) (lf 950357389050527782) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 103364026073108) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035920284480454790) (lf 123156577386536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6912811079) (lf 6493884492663606050824) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 1071971071261786192) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 123158389325852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 116561923440716) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 7674728314962298044424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 936839988938145830) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371454885892) (lf 954873085252239432) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133603213598867) (lf 116011094360078) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 882793497424855054) (lf 1745107) (lf 1745107)) (lf 14093884496544365527102))) (node (node (node (lf 2483200005) (lf 3326259) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 11543085084) (lf 123705863954585) (lf 123705863954585)) (node (lf 138551150198956) (lf 950373881993625642) (lf 138551150198956) (lf 138551150198956)) (node (lf 1135030266232471756) (lf 792724804620124198) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 97318121824421) (lf 116559775957036) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135164195684672269221896) (lf 747685508200841224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353597059760168) (lf 846770199440212004) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10035244958226898321416) (lf 1144021518340046878) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288686607) (lf 139653010145376) (lf 3288686607) (lf 3288686607)) (node (lf 131405532717255) (lf 747685508469276684) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177937) (lf 103365502468138) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677910023) (lf 1080947483116503056) (lf 1677910023) (lf 1677910023)) (node (lf 103915996995749) (lf 116011094409236) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 8707628892800135020558) (lf 974937) (lf 974937)) (lf 1974497))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 1135023662652096540) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 950367285460631602) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101206689) (lf 1062942981286101034) (lf 15101206689) (lf 15101206689))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431499) (lf 138550545711156) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 8781388844198808289288) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 936852087592583204) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 1144021519950659638) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449403407) (lf 116009215262728) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395977) (lf 7231862344203410636812) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676543674628493180980) (lf 936845486496284720) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330573011789929414664) (lf 1080962876279521296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388631) (lf 14161510560) (lf 12282388631) (lf 12282388631)) (node (lf 122059885166742) (lf 8781532962685419290638) (lf 122059885166742) (lf 122059885166742)) (lf 3244301))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 123155906297886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 14161510516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1071954578587369522) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401546) (lf 10939990040) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416781) (lf 109963645616186) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 846773496096096264) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 846773498109362214) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (node (lf 131953274978448) (lf 122606285062156) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912724066449) (lf 936852085981970444) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315707) (lf 107764756840516) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 9298086833846011674640) (lf 3959660571) (lf 3959660571)) (node (lf 100067639099544) (lf 950356289404665892) (lf 100067639099544) (lf 100067639099544)) (node (lf 1827037) (lf 87970863185940) (lf 1827037) (lf 1827037)) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 12550627475) (lf 954846689523630104) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 950363985986175012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827019) (lf 7010501419716539875348) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3691323431) (lf 94569274638376) (lf 3691323431) (lf 3691323431)) (node (lf 125908377247941) (lf 1071972722542493758) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 12617777256) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 131954482806808) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511147) (lf 16107651130) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 846774595607740424) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 846774597621006374) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 1966243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225610002451) (lf 950373879980359692) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085524113) (lf 8781532961585907662860) (lf 123709085524113) (lf 123709085524113)) (node (lf 1711436586065756252) (lf 1071971073140834384) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 105014166282395) (lf 16107372568) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029098) (lf 950373881725190182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 792723705108496420) (lf 8389369941) (lf 8389369941))) (node (node (lf 6198790635083801870468) (lf 3178857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 7822320299542938452008) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 630578722407284744) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1071986464424575084) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 819744752982736926) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 116562057658446) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 1071931485487693832) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762366017742) (lf 6567833617236861780010) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235077) (lf 131955087138892) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 116008007041038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 6125057700878335901710) (lf 64327135043605) (lf 64327135043605)) (lf 17114718399))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 123156108132504) (lf 13422362652) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638576148511) (lf 950357389721616432) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 91270203375654) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 11342766217) (lf 7527172396562072010796) (lf 11342766217) (lf 11342766217)) (node (lf 114362699792580) (lf 855771899257929736) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925227) (lf 6567833613938326896676) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992845) (lf 12080930868) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228259855) (lf 1080976074177347656) (lf 4228259855) (lf 4228259855)) (node (lf 8191291231262545068174) (lf 855771899526365196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 801737497674924080) (lf 1990771) (lf 1990771))) (node (node (lf 10671562903) (lf 9297870661063897497616) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 116009483894820) (lf 103915996881045) (lf 103915996881045)) (node (lf 778311) (lf 8781451897892126474254) (lf 778311) (lf 778311)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 7379454321087469649950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796011678) (lf 116010423058482) (lf 139650796011678) (lf 139650796011678)) (node (lf 876647) (lf 855780696961564720) (lf 876647) (lf 876647))) (node (node (lf 81000834017453136398098436) (lf 3441023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 9298113875234985246772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 855774096133701668) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114909770817673) (lf 131954483085370) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288702993) (lf 950356287525617672) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 6567806579146423091212) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523849851) (lf 1071953476122951728) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805780631) (lf 112159850332176) (lf 10805780631) (lf 10805780631)) (node (lf 855784546461073558) (lf 116012436684880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 8781713106670514438158) (lf 6510288921) (lf 6510288921)) (lf 3522833)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 92369177608216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001528627387) (lf 116009483436068) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056403) (lf 846773496901402644) (lf 2056403) (lf 2056403))) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 100066832859176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 1071972722945146948) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 936853186835775550) (lf 7315726437) (lf 7315726437))) (node (node (lf 113809185431691) (lf 100066497314844) (lf 113809185431691) (lf 113809185431691)) (node (lf 95119232770189) (lf 113263120072776) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 936852085713534984) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 882808892198256678) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 16913031292) (lf 15944596496389) (lf 15944596496389)) (node (lf 92487031319405306755432466) (lf 116009215311886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609906966672) (lf 846758103335731214) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980484285) (lf 129754989494380) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 105014031999119) (lf 10603446300) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 1071972720931880998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 882795697656070180) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793767399558) (lf 3342697) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 846754804398145544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 6567788577942053109796) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 10603749406) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709976289488486564) (lf 139651802185806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100948774286038799349235726) (lf 846754804666581004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341966) (lf 801734199140040746) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954846693886673028) (lf 1144030866671910996) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412501) (lf 116008007139342) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 8707601871202370748430) (lf 121510330671253) (lf 121510330671253)) (lf 17114833121))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 69823216705567) (lf 116010288742448) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 792727003643379754) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11879653513) (lf 102266661453876) (lf 11879653513) (lf 11879653513)) (node (lf 114362699776136) (lf 87970057977864) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040960235) (lf 792723701350400036) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 2886000655) (lf 1080987069562224716) (lf 2886000655) (lf 2886000655)) (node (lf 1712209) (lf 1062937482385784844) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 882808892869345328) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 7600815242275805528080) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 116009886548010) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974871) (lf 103363623321614) (lf 974871) (lf 974871)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3408207) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 98966650126366) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 122608701374532) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1062946279820984368) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 6494019600652427411464) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 936838889426518052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7674566190327676371080) (lf 13690830883) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 97318390276241) (lf 122608164077576) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573321) (lf 846773496364531724) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114833147) (lf 936846586007912498) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268876937) (lf 16107307024) (lf 10268876937) (lf 10268876937)) (node (lf 12282306713) (lf 129756533358700) (lf 12282306713) (lf 12282306713)) (node (lf 761883) (lf 765699907515662356) (lf 761883) (lf 761883)) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 116009483534372) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056347) (lf 846774596413046804) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298439) (lf 112161460944936) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 5239505895649074839560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 104464343007294) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955787) (lf 109964249595932) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739125901) (lf 138551887888456) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 103363220766728) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 1071960076548161574) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (node (lf 102816619585683) (lf 950350790370050062) (lf 102816619585683) (lf 102816619585683)) (node (lf 680003) (lf 792721504877281294) (lf 680003) (lf 680003)) (lf 2089087))) (node (node (node (lf 1409392645) (lf 3227955) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843072142) (lf 927833887449874460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 116011094589482) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832804045) (lf 1071946882005975076) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128457) (lf 109962706092076) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 720657313366704136) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 747687705076613156) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 954870333990141982) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707709976289488437388) (lf 139652204838996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967755) (lf 720657313635139596) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 103365502369834) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087250813060) (lf 1144052856904466556) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058227) (lf 950352989795991572) (lf 12685058227) (lf 12685058227)) (node (lf 117112082825364) (lf 8707610878401625505806) (lf 117112082825364) (lf 117112082825364)) (lf 2072817))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 918844280247222300) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 122607358607408) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 882798996190953514) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251147) (lf 116560312827956) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 846766899026231304) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 7010564478907416199204) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 954863187500105782) (lf 114910844559503) (lf 114910844559503)) (node (lf 7449436175) (lf 14966587475) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412361) (lf 6493992581253686394892) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329169461) (lf 1071960077219250224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715326495144419672198) (lf 7527046280379342618640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503480342) (lf 116010423418930) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827015) (lf 8707718964792682594318) (lf 1827015) (lf 1827015)) (lf 3211529))) (node (node (node (lf 22541666164743) (lf 3211601) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229502117) (lf 112160789856286) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 129756533588076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 855781796473192498) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 878300893584719896) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 16107618358) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 7674611221371986198536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 846770199574429734) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674638256168252833928) (lf 13826023502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318323159184) (lf 1062965519663857672) (lf 97318323159184) (lf 97318323159184)) (node (lf 132505178595473) (lf 7674647252368028483596) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114816755) (lf 104466221957182) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080612379) (lf 1080973871395962896) (lf 2080612379) (lf 2080612379)) (node (lf 1482921) (lf 950350791846445092) (lf 1482921) (lf 1482921)) (node (lf 614427) (lf 855771900063236116) (lf 614427) (lf 614427)) (lf 3391773)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 112160387203096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528610987) (lf 116011094556710) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 8781505944386189901844) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 16107503656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528711) (lf 6567671468958578475016) (lf 4899528711) (lf 4899528711)) (node (lf 7852564517) (lf 114359947657296) (lf 7852564517) (lf 7852564517))) (node (node (lf 927820697673220230) (lf 16107724828) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915728511117) (lf 123158993305676) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 936823496263729160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058063) (lf 8781587019075087368230) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840616371656237060) (lf 131954818703432) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6863008549520194945170) (lf 950363984509779982) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 936836692953399310) (lf 1728707) (lf 1728707)) (lf 14093884494345342271550))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954577) (lf 12080021532) (lf 123705863954577) (lf 123705863954577)) (node (lf 1135011022429913260) (lf 116009886089258) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 794719) (lf 801732003874881574) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 11342766245) (lf 123156845821996) (lf 11342766245) (lf 11342766245)) (node (lf 114912455614661) (lf 765699906710355976) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 7231889378995314442276) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389073414974177288) (lf 810742501865848876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449485355) (lf 16913399932) (lf 7449485355) (lf 7449485355)) (node (lf 113813078204559) (lf 765699906978791436) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 7674728333653995716650) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691192343) (lf 9663905808) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995733) (lf 950363984912433172) (lf 103915996995733) (lf 103915996995733)) (node (lf 729111) (lf 8781415869095107444750) (lf 729111) (lf 729111)) (lf 139654890127584))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 1135030259721961500) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 950373882530496562) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714698912) (lf 1071950180540858410) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 139650057355316) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 6272640657369000624136) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 103365099716644) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773261) (lf 12482723875) (lf 97317584773261) (lf 97317584773261)) (node (lf 7449600015) (lf 950349690455752712) (lf 7449600015) (lf 7449600015)) (node (lf 44535388905489) (lf 8781388846397831544844) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523800691) (lf 8781587024572645507120) (lf 8523800691) (lf 8523800691))) (node (node (lf 1261056275853262868) (lf 100065222246416) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819292327) (lf 14966816928) (lf 12819292327) (lf 12819292327)) (node (lf 6510288981) (lf 936826794798612494) (lf 6510288981) (lf 6510288981)) (lf 3293453))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 16107421726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747322053) (lf 14966816884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 97867273240626) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 10201096216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403915789) (lf 112162668904506) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 7010555456314998652936) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 7010555472807673069606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 950352989259120652) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353741) (lf 103363489103884) (lf 132506252353741) (lf 132506252353741)) (node (lf 16846250171) (lf 1062957276816310340) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959676955) (lf 1080987065535692816) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 1004399484933111844) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 1062937482922655764) (lf 1810643) (lf 1810643)) (lf 3522845))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 12550627467) (lf 1008889885857382424) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1004407181514620964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 846770198366470164) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3691307015) (lf 98967321215016) (lf 3691307015) (lf 3691307015)) (node (lf 117111747289221) (lf 116011228364862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 129754989854828) (lf 1990851) (lf 1990851))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 5301739535) (lf 5301739535)) (node (lf 97318390292621) (lf 138550948364346) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 7674647250169005228040) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 7674647266661679644710) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 1966147) (lf 1220629) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 1062965519932293132) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178546321) (lf 8781587004781436207116) (lf 132505178546321) (lf 132505178546321)) (node (lf 1711436586065690716) (lf 129754989428840) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 88521357582479) (lf 138548666662936) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 116009617653798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 801730904363253796) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379382255801213173892) (lf 3211625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 7822338313941447966760) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 720654014831771656) (lf 15503843527) (lf 15503843527)) (node (lf 129757741613220) (lf 129753110446188) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 9346855575561) (lf 878301993499017246) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 123159127523406) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 720654015100207116) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374758) (lf 846773498377797674) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136316053) (lf 1144026468625399884) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 1062965520066510862) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 846766899428884494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555359906676926))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 123156108132496) (lf 13690830876) (lf 123156108132496) (lf 123156108132496)) (node (lf 69823216705591) (lf 1004400585250062384) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 1062940782262845478) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3342709) (lf 11476885643) (lf 11476885643)) (node (lf 11879653541) (lf 7822320301741961707564) (lf 11879653541) (lf 11879653541)) (node (lf 936859236700815496) (lf 936836692550746120) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 846773497975144484) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 12080144436) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449600049) (lf 9298077857433082495048) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092566125297806) (lf 882793497290637324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 8781451916583824146480) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 9371657637358869921808) (lf 10268893319) (lf 10268893319)) (node (lf 846776247694688404) (lf 122606553661476) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778263) (lf 855787292823371790) (lf 778263) (lf 778263)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 1080956280149180446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 116011228954686) (lf 565315) (lf 565315)) (node (lf 942183) (lf 882802294725836848) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 102266795671606) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 7674593206973476683784) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 8781505953182282924068) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559497) (lf 1144021520219095098) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288670225) (lf 1004399483054063624) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573325) (lf 846770197829599244) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389615675) (lf 855787295239290930) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 113259361976336) (lf 10268893321) (lf 10268893321)) (node (lf 12282405033) (lf 122609506451536) (lf 12282405033) (lf 12282405033)) (node (lf 5973286937) (lf 1071934784425279502) (lf 5973286937) (lf 5973286937)) (lf 3358995)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 1279072873654468628) (lf 7822176175558769311768) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399648939) (lf 122606553202724) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 7674638249566820237332) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 100616656707719) (lf 9371765736944066543656) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 1062965524495695952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 104464342908990) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365063) (lf 107214597963804) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125925) (lf 116561655005256) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 103363220668424) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 936852087726800934) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004497941) (lf 17046683683) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619602099) (lf 122606285078542) (lf 102816619602099) (lf 102816619602099)) (node (lf 8855446076609906933904) (lf 738678309348737038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980353213) (lf 1071961172301643838) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1409359877) (lf 1409359877)) (node (lf 8191075032088930599054) (lf 927828389891653660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665325) (lf 116009617752102) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101305045) (lf 936838893184614436) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399556) (lf 3178861) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 7527082324569524437036) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 7674485120582419595272) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 846768000416923684) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 13087522846) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707655931444491223180) (lf 123159530176596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 7674485122781442850828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 855787294702420010) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813074) (lf 1135030264486920288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987297813) (lf 116009215361044) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960574963908) (lf 8781388847497343172622) (lf 120960574963908) (lf 120960574963908)) (lf 2089201))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 1966108) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 122607358509104) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 801734202898137130) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 792726454291169416) (lf 109963242962996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8781442902787499622436) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449436199) (lf 9298167931624653324364) (lf 7449436199) (lf 7449436199)) (node (lf 44535523156041) (lf 1071944681640542220) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329415221) (lf 936852088397889584) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546503) (lf 7822176171160722800656) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503578662) (lf 122606956314666) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038938879508502) (lf 1062952875682791438) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 100066161770526) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 114361826435152) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1071953479075741744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 113261912113206) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 846770197561163784) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 8781587017975575740452) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638247921714299016) (lf 13691543628) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030833321) (lf 950367282642059272) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 7231916387398939181068) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980599027) (lf 1071954575231877170) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805780617) (lf 138548129792016) (lf 10805780617) (lf 10805780617)) (node (lf 1499305) (lf 130856044986478) (lf 1499305) (lf 1499305)) (node (lf 778267) (lf 792721505279934484) (lf 778267) (lf 778267)) (lf 3408153)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 100065759117336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393259) (lf 950352991003951142) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956932425629850) (lf 7010564470111323176980) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 819747502366670982) (lf 113260972589096) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 720652915320127496) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1062957274937262148) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955783) (lf 116559171977244) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915728511141) (lf 139651399532616) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 7674701293364533772296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 103365234032678) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 918844288233209928) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213631667) (lf 950352989393338382) (lf 133603213631667) (lf 133603213631667)) (node (lf 942163) (lf 103364831592462) (lf 942163) (lf 942163)) (lf 14093884496544902529118))) (node (node (node (lf 2483134469) (lf 3277107) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 1008898681950502940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916332548268) (lf 122608164356138) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353237) (lf 90170691846180) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885804043) (lf 3342701) (lf 2885804043) (lf 2885804043)) (node (lf 10920688686960707141640) (lf 112161729380396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857387475110) (lf 8781397866791225835556) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 44533509398541) (lf 131954482855966) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288686631) (lf 16107962464) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967751) (lf 846758103201513484) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194289) (lf 1062952877561839658) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 12148170917) (lf 950356288330924052) (lf 12148170917) (lf 12148170917)) (node (lf 729171) (lf 8781397854696597929998) (lf 729171) (lf 729171)) (lf 2072801))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 954873077803057180) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 116011094655026) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 936842191719497770) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932933) (lf 3441021) (lf 42333143932933) (lf 42333143932933)) (node (lf 7181131819) (lf 123157382692916) (lf 7181131819) (lf 7181131819)) (node (lf 15772262603) (lf 7674584199774221926408) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 801730900605157412) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 954870335600754742) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228177935) (lf 950337595827666952) (lf 4228177935) (lf 4228177935)) (node (lf 44535523123217) (lf 6567779557548658819084) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101522781798452) (lf 103365905121328) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1253401) (lf 1080958478232944656) (lf 1253401) (lf 1253401)) (node (lf 12819292339) (lf 122607493185586) (lf 12819292339) (lf 12819292339)) (node (lf 1826967) (lf 7674728318260832927758) (lf 1826967) (lf 1826967)) (lf 3293449))) (node (node (node (lf 22541666164741) (lf 3244369) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905692565637) (lf 113260301500446) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 129757338894444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 936846589766008882) (lf 1876131) (lf 1876131))) (node (node (lf 918813498284261508) (lf 878301993096364056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 765686710423339016) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 765703203903062054) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3422724115) (lf 14228414548) (lf 3422724115) (lf 3422724115)) (node (lf 131953275011240) (lf 116007604486152) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709085556937) (lf 855787292689154060) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114816747) (lf 1062953978281427006) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378259) (lf 1080976070419251216) (lf 1946378259) (lf 1946378259)) (node (lf 1482905) (lf 1004393987374891044) (lf 1482905) (lf 1482905)) (node (lf 1007643) (lf 882793497827508244) (lf 1007643) (lf 1007643)) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 113259898847256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 102816351084699) (lf 855775194236043302) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 855765300845985812) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187435657) (lf 3195235) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 138549740404776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 846753704886501384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 129753110380648) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764490) (lf 138551552344092) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130304812916909) (lf 16107798604) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 8707800026287440527368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 936839989743452198) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190675) (lf 1135017070347386952) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273753084066) (lf 950367283044712462) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990867) (lf 87970460532750) (lf 1990867) (lf 1990867)) (lf 115457101795695841518534718))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 12214255644) (lf 123705863905425) (lf 123705863905425)) (node (lf 138551150149804) (lf 1062965521945559082) (lf 138551150149804) (lf 138551150149804)) (node (lf 778319) (lf 103365234393126) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 92919941079177) (lf 16107536428) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 792721504474628104) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 7674611236765148987428) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750796) (lf 11544059948) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228259879) (lf 17047617662) (lf 4228259879) (lf 4228259879)) (node (lf 131405532717199) (lf 792721504743063564) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057660081) (lf 882798992432857130) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691241495) (lf 1008885487810871312) (lf 3691241495) (lf 3691241495)) (node (lf 12685058213) (lf 116008409694228) (lf 12685058213) (lf 12685058213)) (node (lf 680007) (lf 846773496498749454) (lf 680007) (lf 680007)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 1144037459110920220) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015844192414) (lf 116010422960178) (lf 105015844192414) (lf 105015844192414)) (node (lf 843877) (lf 93469226729514) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 7527172400960118521908) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634004080183119200394) (lf 6494001586253917896712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1062952877159186468) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817677) (lf 12483584058) (lf 114909770817677) (lf 114909770817677)) (node (lf 11142328850567661928462) (lf 1004392885984198664) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 53331750395921) (lf 738667312487628812) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896951) (lf 936845487301591088) (lf 7986896951) (lf 7986896951))) (node (node (lf 1261056275853262856) (lf 9371765723749927010320) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819292311) (lf 116011228725310) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 8781587005880947834894) (lf 5973385289) (lf 5973385289)) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 138549069316126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 950373883335802942) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 104466222415934) (lf 1892515) (lf 1892515))) (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068262641749675245580) (lf 113262180548666) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 7674638242969750470664) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 7674638259462424887334) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 116011094343692) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1062952875548573708) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372081034555501134010) (lf 1071964476071067716) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10671579283) (lf 10200776728) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115755) (lf 950357388916310052) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 87970863284244) (lf 1810635) (lf 1810635)) (lf 3359007))))) (node (node (node (node (node (lf 548871) (lf 3522847) (lf 548871) (lf 548871)) (node (lf 837756402512576650) (lf 1143997876691763224) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559987) (lf 950367284521107492) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826971) (lf 8781415872393642328084) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6912663591) (lf 7527082322370501181480) (lf 6912663591) (lf 6912663591)) (node (lf 125907840311429) (lf 950373883738456132) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 130854501482606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301854223) (lf 1144021517937393688) (lf 5301854223) (lf 5301854223)) (node (lf 130304007577771) (lf 139650460008506) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 801715507442368520) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298226494919463764140) (lf 801732000116785190) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944596496403) (lf 1966275) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319406406334308386) (lf 116007872921612) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 132506252353681) (lf 936825696092291084) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980599021) (lf 130854501073000) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282383) (lf 139648178307096) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 122606687420454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369933) (lf 103365100175396) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454313395251101828) (lf 3228009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 8265069178910537269288) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 6051171642093026263048) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 6272640672762163413028) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 10603487262) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304812884109) (lf 16107814990) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556239) (lf 6051171644292049518604) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913796814) (lf 7674638261661448142890) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 1071972719321268238) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 7010501416418004992014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2089213))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821472912) (lf 13825064988) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341791) (lf 116011094638640) (lf 4228341791) (lf 4228341791)) (node (lf 2089183) (lf 1071947981517602854) (lf 2089183) (lf 2089183))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 97318121808009) (lf 7822338316140471222316) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514207752328) (lf 87970057879560) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742763) (lf 7010555471708161441828) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059469) (lf 13087703092) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449485327) (lf 1080987069293789256) (lf 7449485327) (lf 7449485327)) (node (lf 8781650092566125265038) (lf 936836692819181580) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 801737498480230448) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 92368640737296) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 116009618112550) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 882808890587643918) (lf 974919) (lf 974919)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 9371702681051725103134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 107764756668484) (lf 581699) (lf 581699)) (node (lf 942187) (lf 936845490254381104) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 9297996782744185028662) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 747672311913824264) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 855774096939008036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844690577) (lf 13423108168) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941055115281) (lf 950357387037261832) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595533) (lf 7231889365801174908940) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523833403) (lf 103366039339058) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954912905) (lf 116557896908816) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405017) (lf 14161281128) (lf 12282405017) (lf 12282405017)) (node (lf 761931) (lf 738678309751390228) (lf 761931) (lf 761931)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 1279072873654468620) (lf 1080956279746527256) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399648923) (lf 1062965521542905892) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056395) (lf 8781442893991406600212) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875314855) (lf 102265856147496) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 14160920680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1062953976402378814) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431687) (lf 1335324) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460059277) (lf 123158724870216) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1062952875280138248) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 103365233934374) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190542357) (lf 17046986878) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816485367955) (lf 950349690858405902) (lf 102816485367955) (lf 102816485367955)) (node (lf 8855446076609772716176) (lf 747685508603494414) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104127525053) (lf 114356994768976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 11274616860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 950356289807319082) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305037) (lf 90170691747876) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3195245) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 100067101294636) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 8707502788712033533960) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 7010510435711887654948) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 900827138461597726) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707709976289488486540) (lf 16107864148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929432590) (lf 639588119879991308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194349) (lf 882808892466692138) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230218758660702340) (lf 138554572824700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 950349691261059092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990909030104334484) (lf 846767998940528654) (lf 990909030104334484) (lf 990909030104334484)) (lf 2089185))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 16912449564) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 1062965522348212272) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 103365502828586) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 6493992579054663139336) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 792723702155706404) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773263) (lf 13087719478) (lf 97317584773263) (lf 97317584773263)) (node (lf 4228210703) (lf 1080987069696442446) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412365) (lf 87970326413324) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329300565) (lf 103365905023024) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282224791) (lf 9371702673355143708688) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 116010289201200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 1071960074937548814) (lf 1728711) (lf 1728711)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 102265185058846) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 14161510504) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 96767761612848) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 107212584484888) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 7010528434717234380808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1071946878650482724) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252850316) (lf 13691805772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 116007604387848) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858284177) (lf 7674638245168773726220) (lf 114912858284177) (lf 114912858284177)) (node (lf 16980599019) (lf 882809993186279486) (lf 16980599019) (lf 16980599019))) (node (node (lf 720660063086346376) (lf 139647641436176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499289) (lf 14161281140) (lf 1499289) (lf 1499289)) (node (lf 679963) (lf 801728704534691860) (lf 679963) (lf 679963)) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 102264782405656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911276715) (lf 1004399485067329574) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 1062952876085444628) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981128999074) (lf 116559507521576) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302198343) (lf 6272523563778688778248) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 114359947558992) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 116561319460892) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390243469) (lf 113263388508236) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 8781505937789120135176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090831) (lf 855775195645329446) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980840614172431630340) (lf 927851487487967304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133602945163411) (lf 950357387439915022) (lf 133602945163411) (lf 133602945163411)) (node (lf 679955) (lf 855771899660582926) (lf 679955) (lf 679955)) (lf 14093884496544902398014))) (node (node (node (lf 4630618117) (lf 3309875) (lf 4630618117) (lf 4630618117)) (node (lf 88521357598865) (lf 131952669949980) (lf 88521357598865) (lf 88521357598865)) (node (lf 138551150198964) (lf 950367284923760682) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 765703206855852070) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 10920940892388331929636) (lf 113261241024556) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 99135754527527676485877828) (lf 738678308946083848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621353597059760200) (lf 6494019616045590200356) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398537) (lf 1135014319085289502) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228259883) (lf 138553498501216) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967695) (lf 738678309214519308) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 1071960076816597034) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 7822104113566684741648) (lf 2080579607) (lf 2080579607)) (node (lf 12148170901) (lf 950357387842568212) (lf 12148170901) (lf 12148170901)) (node (lf 729159) (lf 846770197963816974) (lf 729159) (lf 729159)) (lf 16980517089))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 954875276826345500) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 122608164421682) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101304993) (lf 93469226631210) (lf 15101304993) (lf 15101304993))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 16107601972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758980235) (lf 738665112659066888) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 882808892064038948) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 1135014320695902262) (lf 97316510998665) (lf 97316510998665)) (node (lf 7449600039) (lf 950340894362599432) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412305) (lf 846766899294666764) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724904574675183108148) (lf 855780693203468336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261021641035644936) (lf 98965710602256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282388647) (lf 12617777235) (lf 12282388647) (lf 12282388647)) (node (lf 1630359) (lf 882783599270068238) (lf 1630359) (lf 1630359)) (lf 3326217))) (node (node (node (lf 22541666230281) (lf 3293521) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229436549) (lf 116558836432926) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 130856045215854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 97867273142322) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 10200834072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 8781415865796572561416) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 6567833615037838524454) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131953275011216) (lf 116009215295500) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178579145) (lf 882808890453426188) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114816699) (lf 936856487249707076) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378251) (lf 1080977169930895376) (lf 1946378251) (lf 1946378251)) (node (lf 1384601) (lf 950352990869733412) (lf 1384601) (lf 1384601)) (node (lf 104576584825608356753915930) (lf 936836693356052500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473693)))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 88521357615255) (lf 116558433779736) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001260109995) (lf 950363986120392742) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321693) (lf 747687708834709540) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 7674476113383164837896) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 130852622024808) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764486) (lf 139651063988252) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304007577741) (lf 138552156323916) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 8781587002582412951560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485263) (lf 1071947978162110502) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235091) (lf 1144024269602144328) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 950373880114577422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 1062937482520002574) (lf 1728659) (lf 1728659)) (lf 17114816751))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 88521290481808) (lf 1008906378532012060) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 1071972721200316458) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 855775199403425830) (lf 1040479) (lf 1040479))) (node (node (lf 10403045515) (lf 3228021) (lf 10403045515) (lf 10403045515)) (node (lf 11879653543) (lf 138550008840236) (lf 11879653543) (lf 11879653543)) (node (lf 114912455614601) (lf 801728703729385480) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059530792) (lf 765702103586127908) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10035389090457605734408) (lf 13087637548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288653839) (lf 139654889193596) (lf 3288653839) (lf 3288653839)) (node (lf 131405532684431) (lf 801728703997820940) (lf 131405532684431) (lf 131405532684431)) (node (lf 16174948529) (lf 936842187961401386) (lf 16174948529) (lf 16174948529))) (node (node (lf 3691175943) (lf 6715326490739862650896) (lf 3691175943) (lf 3691175943)) (node (lf 12685058197) (lf 1071972719723921428) (lf 12685058197) (lf 12685058197)) (node (lf 974931) (lf 7674638246268285353998) (lf 974931) (lf 974931)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 6715371534432717832222) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044470) (lf 1062965522482430002) (lf 139650796044470) (lf 139650796044470)) (node (lf 876645) (lf 801737501433020464) (lf 876645) (lf 876645))) (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944578930204834) (lf 7822320306140008218676) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 6567788562548890320904) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1071960076413943844) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559501) (lf 12482797626) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 950350789967396872) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 846767998806310924) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 1071953475720249392) (lf 8523800679) (lf 8523800679))) (node (node (lf 1261056275853246472) (lf 102264245534736) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12282290327) (lf 122608298491966) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 1062927584633618446) (lf 5973385241) (lf 5973385241)) (lf 3375377))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 139648580960286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 116011228266558) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 107764757299268) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 900827138058944536) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786243596) (lf 116560715481146) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871693) (lf 792708308187611144) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 792724800862027814) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 122608164110348) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178579089) (lf 1071960074803331084) (lf 132505178579089) (lf 132505178579089)) (node (lf 2072701) (lf 114361826607184) (lf 2072701) (lf 2072701))) (node (node (lf 10671579275) (lf 900803493189877784) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909018) (lf 116011094540324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 6493992585651732906004) (lf 2056413) (lf 2056413)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p35345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1941d18cad0cfe0ce48114fff8cee1ac41728d1f067633ca7f0ccfd04b2339419f8fe106820cf46568d1f1a2a03047ff50278162049c06c502385ca33ca80ac06b0535231635985d884eb405413a47cd8f9a2312453c8c7114d40863658700a03f081410180268f7b1ef4004501d80ca0b8433b829ca033080c21250118d421c02115c22b022d403e36c8614917f22fc46388b0a017012412983bd05013ff623585110925327e23286990b4611e24e9c253009a0f0c14047c38c6a16c213bc50d09f6185213ac27504ee33f412987c305ce3fc468c8465201609f413d800d005201240268c9f196a0bac17c8cf31a3a342c7fe86d105c634142178d210e0e1a642d189d2a0171f0c1738ff11a32119413a827719fa1a243508d1d1a420be41768c9f19e6342c0248d0101760f0c1dc8cb51a0a03ec2d1803b13a7137c4e984788f871f0c6854831919620c27fbc7a308bd230e307851a8f931f244614f9588d6124a68bc06b0bb12ab645b88c08f870ef43e149d38e8a1f1642b87c511821d5a3e1c2751f4e34644e986a11a3a340464f851909da1f0c5564d0184a60124190827893a7094c13d87c386121f0a4a0c0650531215614a8297002a19dc17247c399e609dc67e8fe106721f0c0328cac8f8733cc13b8cfd04a63f8419d82990d62347a13acd21074a2504129827504fe013465a800f1a02345c80f83fb04ee0eac6828d0b07360c2480842759a02407468082e712821a8481182771a3a34844e982750d1219bc1d28fa71a321194129803709da1b9c45887c310aa11e47f085a10b460a6465a8017036134064a083a504ee33f4129827b04f21a840248d1d204234024a0cd211282402c682494185763fdc13b83ab196a3f841d28f95009a345c80f83fb04a60b8c05d901912813fde13b900f1fed22d63e688b4a04b232c40a4d17849e33cc80782511a0a093c68b8cf2a047403c680501f874a09dc67e8253202a407c173827b04f21a840248d1d20430be464f501f874a4054129901f0d4209ec1918d0aa03f40546908d01201e33cc4e98d1d0d260e947d38d192036407664f83211a15406e05984ed19de0b5a7d3c25300a21a8c13f4d019a4234741d2827719fa094c7f8827b04f23464337800b0092013464f8519196a13b41d58d011a0a0f5c14e49d39a3a0e9412986c30d8e33cc8078fa704f122b645686e69283094c14086a31a321a8468e827719fa327c28c84ed1282274a450c66d0f9a228280cc2e704ee33f4129800d01760a0464f86a105f2347280ac2771fee09dc67e8253202a345415d8ce506820cfc68f8cad0dae030417284091a15405e23680670a7e1abc255501584ee33f412983450686347c65686d70182403c17050138d9a1b3c30a501199e633f47f0833707c23452805d00b19e6345c807c3091a15345e1d282531a2e19c43398d0b081a0e8400e82e29a2f0e941298281001a003c68b83a10cfe0b8a7fec049193e003413b8cfd04a60be46858d1d081a3ff2806c78b0e0d402e16782771fef0aec7f042779fee09da803c0090eae401c3de4ff98572094c804827d0cde19c47fc50098016003414c867705c1401e46588baa00b1b44170438582ea0e1241ac7c51069400e23580510d46123a800c46b00a21a8c2484fff882e1caa7fec6d105c51fa60cb87c98f921fa240cc8cb10313fee2d187569ff30a6428fc01505c1146628f85fd0a313fde18a8d0a9feb135c28d4ff391661f6e44587da8f7f1f6421dc8c710a909de16282531fe234647fa82771fe609ea13bc04d196a012464f8029001a119412986710d121a8413b8d1d1a4213b42d1847910a221543df87c3103222c41708cf3049e1b1c05982f305ae1ba41fd877f0876342a7fac2c504a609e47f9c3bd1a153fc612980510d4609f27f7c8b11fdb231c4064feb8d2e00e41334fe98db6031c1714d17881a342a4a0c0c112820a0433882e09a0333944a0835f1fc20cfc1a08cad1a3e030467bc6d705c133be3738819119622b2675c6a90d71274e64f835f195a05b409389d28e1318b432d47058e0a19c4384411f91be1ff208ec11d002a047a671cce319d633ec1a88d0099d70cec19b8d1699c733ac67b834519dd336e6718cdb19d60cf46774ce39fd2338c19b8cdc9fd30d2419a8cfa9fcf031c30a4fe581821b441724fe38d621b2c3964fe199ca33f419a8cf29fbf190c2c1865a9fbb1cfc1bc4fdb8c863f662cc85d899af0aa41508cd69f6f19147db4fd781760c140794fd58dae1c9a7e9c6d905c13f46214877b8ef61de43434fcf9f4a08d47e6c1ff004d3f2e36a86d30c293f2644786c191a621e235fc6c10cba1afa7e3c1ff01913f1631285a7041621ec46487f49f87187c105864f1f831fcc7dfc8d3111d3ef626784ee9f7738ac1628e6490e334dc1628d3c8f9f1f3c43845c58b9617143cb4fb98c8a127c26985630a853ede24f85469f6b1dc43c84fb389a614527d8c7770e8e0e82395c6d705c91ca639586770e513ebe3fe88df0fd53eb63cb8fab900a225c4734fa983f20ffa439c6db0c29108e42988cd10e51086211861308413e9e00682e09f4b07240fe82349f4708041174fa186fe0f3a7cfc63b0bb618643284f9d837a085a7cdc61b0aba13ba7ccc61b0c761574326c5e30c993e5e05c80bd0c293e563418671009a0a027c9c24b04c5) (ReplayFast.packedGroup 6 0x18ac84751518f722af28a2c7532289453e0f990aa90cf236444b886691ab164431588d4a29306548a4514d8ec618ac3c1514b8ea645261fa8aaaa0b318ec82c48d58f06065446a50bb8c7642ea8a3c109021a009a3fec8df0ffa41fa8a2c62b20b5450e0e190caa28318ec328513f83e641fa89ecfbd156d44ee2c2809d03de175c2645139a11a075a89bc6430472413a89ac3bf07f11dbe32081b7042d1db63b7876d0d0d44ce4648860a26342b40eb512f9132423c3fdc84f0ff544b60eb908b211d44ae0e18237013a07ba46ec8df0c7e23743cb4833918e20ca894c8df11ba4182893c7b5157541863b3863f088a1d843cb48498ec2433487890611091417682e85bb0b723eb2866c767088a4332889d11313a1426e324849f0ade426a878c7670c7e43c2892c0ed004d169e2c885a6a247034410748438c121762400c8011192210c87f50ed8c5243b2890c1850f85416e0ca905aa23f0654106511d875608323e3c00911161f1a88dc61f03e642e632090b899ef095c67b5119836e076a88bc20509ae185288ac18504193e7632084511f39444e55a80f901a215746a350d18a96155c2ae8ab721a22ad286ac73b02e541fe32090d490fb225c43e47e3909e1f8a66ccd2319b20a94674486991be21a2802c771085e41fa0efc2572009075e0ef85bb03ad444622790fe99b701f466d510f8bea17a4106510d8aee1462885c5bb0b720f4a2d6c5990b5944262cc904aa20f012c079510581a20842881c1bb216143662ef90d8a193166431a90c8a2031ecc55e50ff85060f4a87ec56d1f6d209645c8824a1f7063c10650f98b32432287bc62b031a430484581da9f5b18fc7d650f5834e068401350f38c92073c1008234a1e311243cb50ef83f24302876c0d1041543ae2698614a19f18ec30e8763219d43a63fc889711b13eb67d68216a1cf17fc3008424a0df192483748418126022401343ff87fe2104872c8d3109120fe46f883e9103237c44085cca1c717d483850e191ca21be45c886ea1bf1bd42bf851aa1bb01e40ee50db83e6435e32090d6a1b3063c0ed50ab8c82114485550d78c3e194444688df0ffa43562268f9ca1a703446a550d18e3a127c2698540a19f1e5c83b8650a19b0dfc7d450cb8c9211647d150c9834a16c2863c59d0c2943167cb8026a18715cc2a350c1831a083285fc07903b142d631f8761216942ae3b190ab1f3942f62f0855f0c9d1f0e2cc87c2a177187c8364d158b32345285cd06d036e226410b8807909e201a85bc62f0afa196a85ac44f0f2d42ce4648842a163187c2f1906d215f076c856c8910fdf23243f750ab9f5641c283dd07b0ff942a629b8726a14f1dd43b98686a14b011c0d4801d01f5428e2ce87730e9142862cc85b2a13f0d4c7a9509d8c8e1ddc22c87a4a13704442a150998b3218cc2d850978b3216c22d6c47b0b5942567368e4b069a38e2849c5990b59225644b8894a12305f41cd508f83f20832846c20d21171fcc3f6505383e606dc8298216a1130734056c4a30bb102ae055800b0159421e32081010435421603c84b8a0b7164482d50838eca1e0a840c37f1ec941fe1c68424a0fb1c5438c8686a0bb18fc82e507b91be223282ec651111a237c3fe88dd20b941e60ff81090459417e2ef859120bd21164278844a0ef223483ac8df11b941ce10086491f4610940e481cf073d41c631f876108a21e5a837c455039e3e8a836c5e30ca141ae24f84c891a3234c46848d591aa21ec2d45069911e3e7a833c87d112e23643c1506581a201e464a487b919221ea7e4c5910bb616a47e48f9ea0c72344830c8d311c1417e2d481db10f2234c3f6505d842e172c3cb505b8b5221ec46487f5041941663c186511f7f3efc4684805912e201282bcfc104191fce46987f2a0ab1d8c3c15053841a41463fe88df0fe1413e0e18fa28e13190c384504d83fe08ba131c03d04c5412e319847b0b5d205605d8cf68fa3020440a88cb0fa1412636b8724a02b0954359901499cb09542ec86b319c9411e33f868303020e82822c6830cee017c14c5043808e03ea820c831101140fe0a280f281fb031430a40f981f2003407e503d8e6a0dda28fc6b10dae147c14e50358da20b7a818c6cb066140be08b8fe180c6176268ec73506f13466113845c9a2b18b42d84ce580d60a62460c0c105c1124e2498d0a8d0b013c0d844938d0a0f5c67283d51a2a124c20690348d0b124c7f082591a161034203868490b318547cb84fd01f51a166798d15069e0d243428cad00ca3392406c88b10b11d0e25084c88dd30a9467246858692339415f829489273f8412c827519aa092c8179031207a0e741cd86730d0a1d0c007817d1a4232d434d8039075a099c406880f118e22dc45888c11a1610d421b8303063a1dfc6798d1d0eb21b1c2d085a30dd2124c68c503da05e3f841ea83d71a2a33946858435060640d281dc17d2073011c0d4503789fa185281ac34919e540ce35586bca06340bc17384351a1540be1d98d0aa05b143c30a449389be124a815c4a3004d3ffe23285a308ed3f8667e8fe11ffe0f5c12c902b053a1ac468f833b19e6105c1a28d14a0570194656833919e6105c1a18d149fff3f841eb8fff19f940a612c86770cfe0a7400b83a2a04709648114fff84b23ffc811c015003a0a7433c83a29fff09647ff829d002e)) (q (ReplayFast.packedGroup 6 0x21e43848abb150628447e28ab300fa440455f862b0b322f946629149155e3f2680e905286b728447e28ab30bca2a0c03e8a3922022afc315887906b6152c0a88abd0ae615fc2c38ab7156a2aec12184cf092e45ac446889110d244cc29484b908e2424c3009149155e073c11a845b0c9b1c4c560435b86b62af45088fc5156628e48808abf10f21eb43dc8ac11576090c3b190bb0aa615644468ab7156a41d4088863309a6424c2a28543090a1c2c2538fc886b72af45088fc515662a0c51c910106b6052450885e5150601f451c9101157e18ac43c87ad0f722b0455d876322d62234448907522661fbc32684b908e23f3c0eb4cfd8c66424a326c4950b8e125c3ca8ab70e16151a1adc5e500fa2afc31587ad0f722b0455d8d1b19aa0abc67e864d029e1cd42e58cad1a3e0d6c86750538152010402290a0a06b010402285aea03b074480dc0610bb13fae24190929f8b3fac7e25009836a19327e2cfc51472284443c8abd201201bc3848abb0bc616643d690bb158222443f785ad156a406c2a78ab703ba06d42d9501ba01201bc5418e972036399c0a587351d323edc8b0501b855e38b40eb8ff11f9d40263848abb1506132c8ad847b156e2ad42a78cc522c63a5a7e2cfc51fd7161455e4fcf830a42827e2ca3922022afc315887914222af43dc87ad1576090c56090bb0ec62234447886920ea23447e2814902c2023404b8fc90e161d0436f87849f9324f449f87990f2a10fc3b088c9039e2aba7e2c4c90996456c24a847b156e2ad4267854f0e2614a27e1c1cb004d335e31e915c91bf1a5480d48d38c4a416a466c63b2161232e3209052919319247e748c78b223f1245ec63b1f8522e63b09110916f18647e448af8c564302455c6452185227e31d90bc84c71a74131489d8c92422242ac25710a9226e12b901c912f095c81a451f84ae147a445c2a719ad0e1612883849113095c80442df84aa0b7a427c24b1fd5086632082188cab18ec32a438984a20e221c3c251070d0e2e128838a85af093c16b447588ca11d223bc46508ed11e6232847884cf092c133452b8c7a14aa2d4c5910b5116962c885a48ca718ec32947978c7e1e5a10ec6410439085632082148437190410d47998c7e1e623cac63f0f291e7631f879c8a6318f4298452f8c7a14ba294c63d0a5114b631e852c84cb092c13242618496098241ec84f10791fe644b87f88f83231c3e0485d919a2172443c8cd1179214e4668852901723344054885919a22ba432c8b910c9208645c88208fc322e43f048179192205a3e5c8d30f95218e46988629077234c41d481f91a6207a3f2c8df0fc905de46f8176908f237c423484d909a22aa42dc84d10b51276445849c90ef222c43b47d591161f523f3c8b70fcd19b6465866c8f7b232c3de466d913619b2441c89f0cd9217644e866c8bef22242fb47e5910a17da3e5c8870bed173644185cc893b217424e41778fca05da004c7cb00111f063e0800885171aac126c24d051545b60de82178c82085a8b5c5e30c9f18ec32745ad8c6616b28b4c1c3045d1e6e31f879aa16f190c85b504d8c924132848c2592121413e324904e993f00ec64f48c184ae23024a0c2551281205612b88149fcb095c7f251678d623f527e9c2571fa53ec612c8fb08e57095c395428184a60a0213fc25304fd122e235848a892311ac24847498b3a1d220c1c59f030509ee129827a84fb094c13e427984a609e214dc25505350a7612a829c85bb095c16e465b8c86196a14cc25505310a5e12a8296852b095414a45af8b3216ba26ec46f09b91236235848c891f11ac24745438c8a150a255c46d09550b9612b82e49a0b095c16f42e384ae0b8a170c25705c1151632285448a8319142a045478c8a151a2a4c6450a911e9632387a499ab09d466a4493892634121d0c25907410e8e12c83a2873f09641cf439b84b20e6a1cec259073908ce3248232845b19241164fa38c923e8a117c649045d08c63248230a1e711548794fe984ae3fa27fcc3011ff13e963248fa4a2cb07040f751638562132c7f88e2c846b192411a51618e262ada8aad15503b5434632390d0a2bf12842ec515d842a17cc295515b893e15bc2645159802e06ba8abcaaf229306ec326c5e30c760774856864ca27b134c28d504ba0f2009a430c03f014519462a585770ada44f455a45b38c8a127c2ec44b790f2166488083f5087a2aac25b81e303c237c474485b3075a3fc471344b7a2022afc1f78aaf22ae44041fa843d07de12dc43c8599150619248a485d903d207b411b90152096274407c8ab501a232746af82ab1af512de55d84b7156516c622790ce896f178431d88790b32440455f862b15060fd41f7843d22b207a40f186510b6242642d988910bf22ad42388ff1119217642ac8861092a405425b84b905620aac7565159a2022afc1fa83ef155e10f443c85992292455e53481f321562b043d68abca2932f6c1f783f5127a2a0c0e18e830bb2405471e82ab054a3304713804304f141e6324907890f3454443c48d58ea62352881c6430c5e15d432d48799572440455f8abb229221e4508506d8c76440a43cc18f0bb618ec2c8862b20da223c46988790b521d4c555863b07d242c48aac1bb155d452e0f9820ca2932aec8808abf157245242ed862b0c76194444788d310f216448a585a8a2a7) (q (ReplayFast.packedGroup 6 0x404282bd0572175485e8a992159f8242ea909c0bb05c148467cf920fa1c62232906c5670a89218602f8860a41711bc30a4215820e0852904c8951f3d421e2299086a40f186432752058e3a1502901c11f111a227a900d07b1f3d47fe7d5879a8b631d842d851fd8ec642d28fdc6db018e0b82802c201200947e60fd844b0ece41728fbc6a123eb012414051f3871a47c63bb8424a3df1efc23a4879820621e429651ed82060852390c85b10251c7e390871f0d0d47ae34f848ea3d307fc089822c9f3b07cc7ce51e783e6085a8f2c4ab0bb1478e3b287e4a3c31b7c238851ca2a31fc408f886915672acc10a435ba2a20d6a8efd14b1f8245028eec8952281476e0818d9aa3a702dc0794a118eee1e921adca1106b5469624f8540a327223c3c1c7f311a21e0a8c7c8950ca5462626787e4a227012c24651058c22146a880c4972181434630c85db0ab211cc8c450afa31e16a27d9c06505393a5e082852a9c83474c3c84a398ee210bc3c848ad8ace3eca25bc66d11590d6e1ad84b714712afe83d864e957b0e543a44abb8ec2460a55cc6a31f292ad674b8e41054a38b2449c86f11252ace2e4852a9557153c8604a6988e2131a508c3f706b5274622181fb22d921e62f982148ca3127c2c5435b957a1ee48808abf14222aec55e85e314d21944508887913a228e455d861f156601e41ad4651942228e443c89d115762af42f18a69215e223c43187f30c3e19448689105156919465558ab9157a28e455d861f234a21e44e88a11030a464c55a911301a219448ecc471214146c606891baa1a32aac2d68ab8955744045554ac188b608ba555ca111576178c55f8abd14d22aaa55bc04b091d2abe8d888e494d3152c8d2887913a218742af855d0aae2acc55a8ab721a2127c2698ac10a821d8c3859141111a41d43ca87990ec2114c2248a69155d2ac629490e10f2929a6558906f14d1475e05b80f6a33b15b48ce51d5a26612e28e9c60f0a39474632c8248a39f011405251cd88b61e928e5c1050275472602d80a4a38f02948e2c0170351470e4378802815b018c05651c18eda18528dfc7630f2946f6022803f0a31441e05b9106a37718a43f98863041617cc27751b9808e03ca8dbc5f10f29438e08f907521c63e728d2d151234946d6362868b0d7646ce3738885114946c6437852ca35f107c30a51ad8202114c10d8fab0f2d46ae1008234a35300740d451a7818233da8cac451232a41c28d2c8790491468e2e484b8a3431c4c3cd519f88e2146229ecfcb0a7a13728cec49f0a85455e26b851686b70d6c50883ed22ad466e24b852a90bb1ae442e88a4a32f135430a4fc3816e03ea0e8c1d11f8546564739175900a086a43ccabd0f7221e27d7c453223524fe30f914103e624f6446811f042921e655e88790f662afa43cc35b10f22aec55e854b1422187449e917500de027c55985530ab22adc55a84d3232a28e430e85e3127e03fc0888a69036e07cc0ec8faf042945d61ad8879157a0dc42a58a1102e605c406580ff22ea2adc8c88111156629a42ac81b7156a28e48c981f30416414410a493d9576187450885e310f2152c1ad9175156e465c55e91911566156455a84d3127a01bc0a4893f8a8a1c2c38e8ac10ec64504446889120ea1fbc3ca85cb03b124f655d861d22ea2adc43c835b157a46445598559156a134c1b88a110bc6152c49e893f048604440b685430a8a03b42eb84a70e161c744648ac1087e1d8c3cc9199a0ee45028cbc87906b628448c88ab30ab22ad48caca392327063c80e8ab8a323027c8ad51759422178c43c854b06b6154c2a78ab3156a027c2658fcf08e22ae48ba85a7231f1b044479140a2eb0d6c04f88790a963f3c8ba518da1c214a28c5c52f21c21e628c4c5a70d82461e447864ea30b072401351838ec61e5a8c0c23322ff08b4100845e8f07443c3c1517d8192009a8bdc813109a1ae28bcc70b22ef134c2a05175957228440c78a38a2e7133c29551718be614aa8b7c6911f2545ae0e48182a1131ac414e4aab86b60fcc5558a110bc618640c890890c9d458e21f8234a2c31f1c441515d8c56420a8aac3fb0871449e05d80faa187430c0ee511180a21a8c14050c38fde224432a50c1899e14a2858c7f3115d42be30f916aa11322443f7835b14220fb48aa48799422454455d85e306b628448448a39142242c48b58879215d42f6027848e90f30d6c508818d10f142c6315861f224e2afa844c1bb07da2aba326c64d01b9414e2698542a013113c3cd4fcf88f6132a27bc4f70c292de60dd90d890f30fcc555464d8f821f621adca3910f20d6c4e8864d16f2152c3848abb0abe444c2ab8ab308f62adc7e2c49f09852de63268a8314220d6c4e880771472440455f862b10f216647e28abd16f22acc0558fcf156a03e40688c949f9f1794319857b0ace2aec55b916b092e224489984b908e2424a5bcc9d100ee16042bb8abb156a03e40688c9516f212fc80485d89f8b19345418a1106b6274403b8a3910f21c246628abb015616b4889464d86b64544124435b942228e47e28ab306b6152c8808abf0c562af42c38abb22d615cc55b84970afe2ad4267888d10d214a43d6864c86b70d6c51c88790e122aec7e28ab31f9e156455a8a83142201f482990ad2175416e02d80610a85414e0eb901d830a42627e7c35b1472) (ReplayFast.packedGroup 6 0x96412b8428a46b02ec91a5393986a0bc463a539182ae0dca820d041071521860ab8860a71f017c0514b6596ba2d929c6c67705c14e2e30386050c8e19249978424a7130ba46005387802203ea9c2cc7518920bdc60052db80924b6a9c1c5db241d4e060ad8244a6ff02ec16e537d809209f29bdc15504894de602f816aa6ef053c08e53758e8a0e2a9b9c6d1081234129b7cb7f26de3002626c03518994dc600a82e0a6df0bd4624536d808609f29b5c38d08c54da660082fb18e94d9e04d8242a6cb02049b1c7d510214d8633b8702a6bf1cec1ba4c0d8c8e190c39f87ba96e313b45614b5d96ba2dc41568c0c96bb0abc5ae4c4d8fb2099a5b2cbfb16ca0ac4626535d8c8e19244b08993089624b29adc10317194d662258ae4a6af1d140ba838896bb0acc5ae5355967e1c4c59453538d620a5a9a8c06505294d3e2298b06a69b1b143734c2780be0a6260bc05f05292fd660b934d17ea0abc613534d85520a846064c1797f631341528c16951b015c0404a67824a015c03f4a5f94be299c2268a8c94bf114c2278a5ea6974bac3cc53498bc22c323aac69b0e8a1d523ecc7d901b141763b1905ca68f11442228a6ea68b19c41725343888e112453f534185824cfe02f933d8d620a6299dc05904994ce625a86baa66f048c08e53358c8a191c39453338d521aea998c12301e94cbe1ed8462a65b113c2268a7ea657191c9958b0708a64cac3248a6ea657112432384470c9229fa377c6ef0d0d4ca63228647263b1b5c98e53278e661ca2992c0c10e554c8e1fa8242a6432234903531f82460912903c5db240d4c76358872ca617139c985531b95322a542a78a92a6331ac44a05317806a09823dfc6450c920f36060806502410f2e1e685cb0795036e01b84750f7e036a98ac02f1f254c4e03580650a854c4634b930d1fdf3fbc373530f8d521a4493c930ca1531b2c358873121514c3601a8f928cc71304801465d8cba198c373530b805a12c464f930981024c1e42d87d6847b08f485b53058e261e62981c4970aa614aa956c03f02824ab2980c6cb0dfd4bfe31a9092a5fb1c6c2528540a5f718cc26985670de2120c28a52f982263f1a8e0c63723814bde2f085530c9d4bd60bd80bf004d4bce1a383591df94a7e2f0929ea5e3178432a52ef8ae60dbc3a052ed943216b450d52eb91ca239c43788950a5216dc32740938126068c0f752e99ad63b1417d8f50a5cf341417280bb06654b9636886a1061a1c0a964c30b19bb012407d4ccd99ba0abc15482b31999337696482b1054a3372964d2c9199d3c1e76d8d7b05ea3d3a683ccc71c860a8c7174cdf9a0e0ac41528cde9a0f3c1c1518d06a5c7010405452e18376233296ad2e125aa35941788d56a5ab0bcc96a52e19afa3b741778f34a5bf003400e81aaa5bb0a941548ec4a5b71a8413e4ec7854a0aa476352d98fc6226209fc0d1027d4b5e76c8d7905ea3d3296ac2fb1d714b4e0248278a5a31fb4967c7f30411461e3f99186a59b1b5c68252cb85e237ea964c2ab1d514b1e90a90eea58b0b1c13c47fd8c3e07cc8a587fd0fe14b0e00e81b0a583187c0c69138a57f3e5c94180f2a57b424c0d852bb82221c9a95cc6a104f53ece02381b084231ac47d94209841217ac10852b78a5a4ad62f3864ea567186c32752b1822a044c01352af80964ab605b80f4a55703fc0da822ca55322a435d52a784aa094c16652a5809a01442d752a38cf61a0439352a188f6493a907d20f22814a7e30e864ea53b424c94b9096a537422c8a95299a12e424c0be9297809e06a28ffc45123fe3e7294ac58509914a4e2c29002a523231414e528f9f4a4a3411a88c90c22129c2a1528d8bae07342a1928b89b6009a944c5470a8a175c30882348d9f1b3c26e5287997a12cc7325285867e391a941c047009616ba8c6c713092e133c8c6879ca28f49b48a38fcda4da08cc11881cd1f994a0604a808b004d48ee024923aa4ff02dc08d527d8bc6450293dc09f02e149e635d9277909a204a93ac863230d49ce3078514a4030804118516da40245b2938c4a7021e150a927c09f249d49be3b090cea4db07f40e4822e916f1d4c45b50af8c3242ba390c72108e945ae0fe916aa4d71aec04092698faa22a2933c88f217549960dd9222a4c707f430a52618a6e162a92fc03f01e949762a7925b899e14b282fc19120bd46160e69184a4b3160c264525783e61dba82fc62320bd419e83385a8a4ab1dd43d247d99fda1f62929c6e50f0949461948fe50665493e2c284caa4934924928924f1e49494617482f51ac9493e1778d6aa4933b149248eb8a49b0ba417b8f34a4970bc47a8524985d6355a923c17903a545660059158a48b013c7ca52438bd24502920c79b20ee193a91fc6190b5131ee63d8e88a47b1d8446ec8dd0c9d48ee3508325050148e60dd81daa46f10947e9842098f739c41d48e2698af31ec60083a918ad48d618981de85b70b6c3434845908a23a2919c1f90c56083a918cd25194a04c46c9522f893e15b4264522d831a076a456c6f51159237646e888ca4571fe4425522980ee075a834c7f320d106ce31b86f50a2906b60d9800f035922f62ae80d1117923360c788cca44f15fc0b65225801a0292911c18d1199488602480f2a43f0304013489b8182226a90ec5370b19486e3b188d4a4331ff444650118da2)))) (q (q (ReplayFast.packedGroup 6 0x531e35d8475298b214c45248798aae21e2a61c5c90a5d111e22390b8a56b134c2b191a48a57200c08f886f111a4ad429554c18c8a4bf48635431a5f650c2863c6870ef6431aa5fc5eb0c9d4ade401811f10de223495b54bd894a22aa86fc63721bd47562a991d525ed486690c864e9a37346c77582a31e3152a6a5488e0a18b17440e290c4a97712942ec53f38c364fca83ed0a320f952e63889160a96f111c57254b5830a1272a59c18f15a552c60088023035152be7cb80faa95b063c8685457813e0daca2b54ab89a649c2a54d0e50801529e2a98b26a94b1a7c7ca54a385e2393aa50c04d0361527e3518490a93b0614847549b892e4bc444688691555245e0ce891680a7068c0295499a22a425aa4bc25904aa0f8aa4ac6350b321dc420790372125524e1f28210a4f70dc493d4e8b8f463a2aa48c25904ae1082a2bc57928ad523e37c836f0665523632284d325f64bf43bd861524e2407aa45c4530431522622b8a1107c6459c2155165a2ca009a87fc1bd089a43fa83fc69f212520060de844d100241faa43c36f06b543a631586e528d643a43c254858ad2414aa41c4531679496e2a7810724b5485690a9232a90319dc380547f912a4bdaa3ec4850a2d419e31190669fc3019c7f050b98c3a42e2a3dc4a3024151e639d8704a8ef016c01354758af21322a39c57f02e551c60178264922f080c48b51138a0a444aa37c57d0e1151b633688baa8d718a406b820ea8d315fc28c47e982ea1fa2a33c7350f49120e24185aea8cb15fc0b754638d22099a2bdc62f0af6196a330c38b0cc2099a3f4c7e9106d5186067820ea8bf027c0b9545d80ca045a941c3e50531014e240903525064a9402951018a9a4402a2dc5cf0c29516627a8614a8af03bc0b954558c5e159432d54538b061c22a28cfa70659513e80f8614a89b120c75951d5a3aa2242a25c61d2281417e0db905e8a6b14d42ec544989ca083aa23c1072759454608184cf22a2083a534c49514d1511680b85d8a2e7153c8b954438e5e2842a20c71d28754d662289358a85b133ca16543f814248baa1ec30b27d150ee22b8a10a8731a7c24554378c4e494aa1ac6db09b950ce2a88fbca8631dec30a542fa0060cca279c86709e550b62a8852aa8570f642ec54298b8e4302815c46d20554dae3709160a0cf06448334621899e1882087c10f004d0a36214936b084d043e0e8828d0116043ca13c4a700d950961678328a847027c2645421899e21a43f285bd2181507e1b7832d0e7205caa0ec29d094a1ac42a4541b918a0a6a691c67b08da1a042378d22a83315243998542a82f02dc506c05b022d26de506807b136d50560288ab8a8270f04026827e880b093c1288404a82301349f5540f816e045aa06c6710ce61df2a05c4a70bb1502614a829700d22312a03c0c705c950162518fd8a807094c12b8328a80305f41db839ea7ff1a8413f46ff8da21bfa9fec6d105c94fee081852aa7f3016c05153f7860a4fa29fac6730cfe1bfa492c64112494fce267854f0e264bac3cd53f18e26041492d53ef894613229f6c54f25654fae3508280a7d302ec07b53e785b2109a9f2cfa709954f8e2b98544a7c3129c2a452a98c8a127c7ec446788ce4aa29efcfbf21054f763768686a7b7153c5934651898e194426553d98ec623729ebc69f24894f5624f810aa4ab4c0492a86fea7a7191c3bb8fe7084d27ce2ac89f2a7a30b4420053cf8c3649f29e6c5f504314f2e81a81eea793002c00681168ad715ac83553c7a7863a129e2ce610cb23d329e1c6591f014f0607280eb004d45960cf9164a77f129c2c44917871e060e0e08182922b0714036490d9e963d542d18e0a9217016c01f80a68c43164431087ca810f245448b8026810b24344858026800302140008086a3c71e6c870925a924b07ec8f149239246249401353bd838a023c0f7527b8b0a49ea9ddc5710cb54c46308822ca4970bec988522d8c3e483a82fc75320bd448e3149122a3e706ec9165195837a46528a5c2e92495165e22b91f2893b187c8a541778b2e05da233c46709394ee632393aa90c30b0443052f989b64be2964c0bb25914b1602192c4a76f030416e4ac1839e2b02802c4552009098e1258262a76b19fc33c87270e8e1e928efc19523bd4a2e2a38545094e4a2a294c553092e14a229ec615018614f29d9d1450bea23529d8c2010c921dc431b8614a75f080411651df8c32176c8ef53ad899e4c0a9d5c59b08da17629d4c12102dd419e3a990669d6718b48494ce788de1a04236867b0ae23aca66ccce719b20aac1588eb4a40b15e49024eb38e4a1502691c7250a9133fe163827c99cf348c78f82a31ddd33362c292049117333467f888b1d660ab467353a788961e5c9d2c5cb042d06ce2bf81b28833106430a53a3a5ce0caa4d0c5670365265e2a593a1036626564ca854f0ab2265a4cac9a10aa626520d9c46b08de06ca902c46b08da02742624eff8ae611bc236920499ff333467f8ecb05463bfa9d0c46b08da130a6f7c59b08da071c2ec4de79bde0ea46f3539f92de11cc4bb410b8216136c2a1539d8ada3f1283bd0bb20ee41829cdc1f320b941ee329907b0431468640388e923414e662f485f521714e26624938918693ff6025869f1ff94e5e2819002a647190c324932317b52a06080810515014da69b48b7ea72b) (ReplayFast.packedGroup 6 0xaac68d4dd984b60ac468d4cad995a376a6eacde11bb212cc6584cad995a12cc6ea4cf39e7612cc67955838c6611ec28a558186ca5482abfd24906520d6aabed3b9132544c68989140aaf7162c2d6858caaf3006400f811aaaef16741d05575838608b2ab9c0c302353bee69e81251979036e25980da9d8f3b1c77d54818cde5202a38c69b28e1536e2ec8fcb29b543160e090c4a49b1cfc1bb514b82b605141164eb99d7249348a58f249d733b1476e82ed1d7155c60ff822ca7cf009c80f93e6aadf1c5c8d253e58b0a4f94445556d811202740f291e4a23f189488f556b846e450aab4c3910e914dde1139376aacf00b434684b30b4611dcab2d4c50d79558e0f185d8aac307ac02082cb02964fe2aafd54f2811557634b82fb2619556e0e18239275d2abe3898105155e1e52aacc86920ea43042e38794aaaf01040d8542583f248cc20080cb2849111e0fd8446a42f063490b5057831a415a9e8c1f927a13ea63b28fa8a6971c4c267934aa3bb16e48ee546da8da1d5aaaac5c70a61465e8cb868693e30f944f851d5aa4e2232820c5e1092e4752514c0e901e2009a4f8c7a526320f8a32fc65f0cce410413349cd8f461ca24dbc9b7139a01f403b89f0936f26dc514555389ce12c423a555185ce1c0a3e2c5a30f8a3ffa73ecd8d1c520d3c7104e358a4615825efc3a7075638d25eecbdf17ba1762419ce7d07fa393a330c81b1fda20cc330554f87be3392aa6c1c722bd4a1637c8518a2ff405414d80690bb1213e1d6884e9ecf45fc2314ee19dc239b49428da09dc33b841a383591c713b866c983411b1d3b46178884e9c33005400680a69c27384c7008ee107563b42709cf671c260ea470c4f67875a0e9c7b343898e8a0e22aa5c69b075a00e41325549839e1e943098234a1bb179486e5547a056009c04784c4a8b7013c28b523f80b649fa8abc1fd045915c62b8923e8f93071411b810d0459014e04e863308f644242bc8053098a067c81580e722ad065e0ba85a30e8a065c3e4875888f3065ca2d8478aa8b0f541cd46518ca2163aaa1c017003a046aaa0c00b002e06c49de420782f6081aa9fc4ed249524f60f9893d0ca5234e3a988d2969b18a43158b4c922b502448a553d96ca502283dc1f320f53f7e11d8fdeaa774b6409e55398d1e12cc000930708e954de9ff832f04f154d67e09152aa67167c2cc81b0a797068c9e551878c4e03448c39232aa63015c0158125010154be34586ab267154b6165952b83da028aa86c69d1016214ca868264a9cf03041724f1b867a0d1478d52e9a5d2539aa94c2010eee42748d3842697cb1b641714be397c62f9430a552790d241d4a8855258fe2454ca91c1851a295486141835ca85341d4434871328521e52a8fc5410a8a129c08b551d99ee005414c551b855e4c32a8cc05f057a02a2974d51925d20bd46be551985f60bdc6b554e79dba539c9745517918a4792a8ac6d91a09232e0c688ca9f8b158c7e255138c36157432945bd82f606a2292c5bd0a4a1f2aa88c52f0a5a171c8db523f822248fc11d85fd0c02150c870c5d70459086610d82190b92172c2f985f50a6243843ce5407911a501aa87c3db2a0554360c88476aa1700ac34584ed2a1312cc23a5507882e1caa1f0c3e10421541618693eaaa070aec14a5501824653fea6b8b3491a707e446954fd8da22302a7dc61f228153e60c788caa97f0fbc4a55407843608642dd94bea56f200c95b886f0b6e14ba9ddc61d0ca545c62ab85e7a2e222342f3523f84764eea814c5db247d16962ed85a49217050448546db8db6501a811c3e1082e408c81482e4a57f166495f518d8a9a4632946c1c9251953de0dd90f6a0e7524483948df849e237a295c5e10abe040c29546dd89aa1b729efc61d27be512aa7ac06f098d53ae44685c588a61712a72c61d29994e9e0fd9075023e1d9c9d353cd8ee24f329fdc6b120914f3637a8790a38706f4a7245c5823e4f342e245e78206155ca7586550bd6179c2db821923864feaa79c0c128b94f3608093cc90f3040c2ab94eb0ca610fc44687a5023e21a43858878a9e3438c551452b892e14aaa77c55722e153b62af92f0a9d7155c3299171111953a637c85770a354e962f7888099af155c08185e1113e125c446852b10d2335a843c11f20ea1e643cd85f52749171683a811f08a6171484354e785f2355a551c88d0ca527364e680791545120e24182809b7f1d8c3c24d2d9a5a04c46df517588a645d2a53c59f0b3a0e7a8bac763260a45d447385bb112a512a8bad30511ce041c8ba53e189a64f829ccd4a71621483e03b81dc9f5b178c0db84510ec2483c9cc85eb1f5953963b08faca31f463c473488380fa45223a7c74b0e9e220aa71c453260945c6434811f0206086c10c85c922e150a62a79428a7ab15bc9ea543d809250f2a70c4d70191537e37c851b0a321354a038331065e0db47d3520b8b36482aa6ec9e10aae2c2aa6bd4d71621536e3578726a9b3157c2a989e4a9af157c4f5510d8dea4432a6ac4d30a89534e37e8790a9a31d94a67c61d289653367df8784a8b71f9c42b45a58c3216922a4c4d328b61522a65c4d30ace146aa64c5770e814836269920ca863166432284d30ace4bf4a1850eb8c8a43aa559c869023e17d42f88ab2a98712142d749f9820e27e2861c55f00f2430a43cd4c310f1)) (q (ReplayFast.packedGroup 6 0x1a5435e429b8d2a09ec176807f0dbe0b9c71388571cc2012414d829f058e0ae46608e831c7a00c425986ab0696365405b814501ee137cab2950885371b7c03f8e2710ae012413d82ed1cc20b9c13c8e830f1a37c474483a505ce0a6c332c03b0d2a2b743e2880d0cca22a435b478d85ce0124241c3c104f10a6e25684b30f1a330213dce4f13a6394c34a848300fe388436f82e7077a09ec16482c5197639ac72b90372b723a94984427b9cba0ef434a84ad04f2340413d800b001e01340218d3b0cde19cc6f58cbb09da395c2d18add10a240944188adf1cba2a1c1558e3705360f1c1eb93571c992a1e54385ad15113a964528deb00923a5256ec03b1ffd274e03f8e2100a20b9c35189d30501120e03f8e2109060b1456e4e9590a6410a56ece5700fe38841738add009a09e41e18e4e95bb3a5465d807f1c420b9c7f88e5309661b7c6f5937510ae34ec276950b10a24094752800f077a09ec72e86730b462b7456fc3ab1c9a0e7c1e383d71c6e093602c86ab0556093256ecadf15ba18cc9525375809209e44e9c3bd1c9d120e03f8e210dbe0b9c73595b90092393c75282e700fe388436f8e6b2b7201247278e5d0d263a5465d829f0906274c1e186a31cae394c25995c3208700c425984772a12168426f81b1003a410a241c2e700fe388436f8e6b2b7201247278e95197637ac81b8e532006527c28783bd090540de03f8e211cba1a4c81b880d11524c2614f82bb1c6e395c35584b30d7540de0168e5d0d263ffc2598e569d2b01fc71086df05ce010c74a8e6b1c9656e47279037057a38dc19f8d91259705048e9503785ce010c752c3bd04f13a5603f8e2105ce010c36f92c5058e1e341de88568f1b055c3c6407f85ce0bdc17882fb1c9634ec03f8cbb02ae2f3616583728f1f01740f280a28f1b3864079475589be11d203fc6df04b601fc74a802f05e20bec69d82f71c961a5ca3c82b109661d543c684df0f1d1e3625982b1005e1a5cae184748eab048c0a2815f1b22395402b93092aa501fe17386df201a0bc4ae5807f25963a941d6954b1012203c4188aad0f1a0ecc7268f9707f610e43bf87548f1b552c4048831075a0bc417d8d3b00962f3436f94a3201a0b9c21e843507f61dc47cb8e4d081e1e3442c4f9782ea4dd203fc2e70dbe4034a5182f105f634ecae5807f03aa2f3402583bf087a10d40d685bd214a1dc42d5903680ff0bc417d8d3b009600bc17b8e4b0d2e1b7c17395c71bd657147cb826510221f54ae0807e9f2f40340258bcd29460b9c1d28ea5075239340be843d086a06c431a87711f2e525407d55c785e20bec69d82f71c961a5cae383ad1cb9571e025802f05ce571c13255cb8562395aae3c8110faa570403f95c58246012c07c91d30a0a36440968e54ab83015c6c8903f816e40fa74ace951c5556ee3eb884d0d75215e42b8d409d4b39741788ea4a9472f2c1788bea9d2b3a541788e52a5974b2c6f554799cae0bc474e500da9463a123c7c2ef0f1e0b9c8069478aa1b2294454950d0faa020a806c2f105ce403407c8d40a01b03e48068d4aa8f303e469d4cff808633fa55cc04523d50bbe3c782e7157251e4add82f305de403471855bb957251e43c782e71c420bec8068e58a8f3393c1778e26a01b1e2ca3c4ab98f1e0b9c162837294af1aacab248579d0a0bcc727478f85ce56ecadf80d314ae2ae4350878f13a60144021885705d637ac7298cbb026239742d190a113cd215eadf80d31572295c42b95ba95732ae469d82e91a6d2ae617a82eb1c41295e6a0888785d6393a42bcd3b0d420b9c80686cb067635323c7d5bb07730b9cae040d3ab7e56ec1738e4b1a7a0bbc7308e230d42295c3c787070d9639b473780d320063fc40288ab9095a0a7c9f585a11cd20e941dc868d0d52397c35d8745114a221c3ab40d385ce39841778e230d42274c6f680330f1e1c1c737867f1cca168cae289e7019e034c64f88570fce571c14092b915c2003c1d58e5f2b930fb41cf55c7874a0ee40cc81751cbd57161778e231cc20b9c35089d32141570ea6286be94af34f41778e231cc20b9c35089d31bda295cae0c3bd27d5295e73792a500a239942d189e7019e034c52b55bf85ce03e2adec4ad014956ee1738e6b01f256e2735ce6b05f20bcc7254e6b9cb20bac73555b99a7a352c1768d3aab6f08ec83755b580ca046a885c249048a070c8d5486d80f2155409d486ba30a1762297c4970aaa14ba2d4c86b10da1b04859910b0b51462e389918aab671d9c3cc51d5a3aa481aad8d10f0f2d494e3159252a36f4bdc389888d10d241d48db8528ab5f063c2d355ad88924f42433c8670f0950dea3585f5286d56ae1008614a35f10748d755a98bea083aad3d2770d7d569685081850411568e312818f0415568631480d12865567e309822ca25f063c30f85e3225e193aacec7632851566e87a9096ab3318d430a55978fe21fcc83a888f0f2e16e48a055958402070c11b822eab271b7c6df5591838608dc9d7558f8c961eeaac6c1012915562e3b390f10892238487293d0aa7754ec32946fd88621bf431b8fb4a2a307cc068855122a1562636a84dca697186c2a7934aab0f1844300857908fe03b428b4e418c6e1bf472052af8a0a4abaac2c5370e51542634795089e7708043bb8459084d376e7998f0f0696372a6eccdd91d62) (q (ReplayFast.packedGroup 6 0x1e9c4c5476f88d6454c0c2818f214225da0fdc619294611ac4bf88fd0bc607ec4969407129e1114488926f130e262c4cb92ff225e25da0fdc61911fa528c4bf844b03f6178c85c876f023e22347cf8655132e26ba4e8c55323a9269e2f08553150d18664b994a3134e186447689d1125a070cabe897f0aae246455fd18f20c127464bf85570886179a4d3c619294625cc010801b11da253c6f79407125a0464122935a924b2afc8f3461992e6528c30c4919924a24643158625134d2676235899925fe2672492c61d29291866a7c897f08d624944c592ff12ee18645a9811f20ea48f44e8892ca47b501c0e1894f20c255f25a9c97f0aa64c844bb49d193a247e44a781c72af924964bf892512de48144b485e10aa648f4496861d157e2d4a91ec61d0eca48f25a9c9d107de253a492c97f0c3a0fec26789112a122d4c11b93ed125a223408f892513a217044a791e726ba37baa84c97f0bc253e64b48ccd130d2d4e2a7861d0eca2d4c496923da80e070c4a7957d088a48f25a9c4cf0c3a4fb4446811f124a27445a98def129d251e4a38849132553be11d90b6a9471ee44c3549f8f5a269245fc757117e1b9a47fd2f70ca623fc2a593a0a92b187c30c891c932f25cc2a9854b132e4e844ce49af88d626a497f89ae935b16149d049a788d626b497f89a6923b11ac00980250042006c04392ff123944662358eb2a11b07cc8469118a4171dc490550678bbe419aa3cd09d0f5a4a8a9d5c64903864eaa905c6490402482aa18c62508a6232a806d00d1c4d501e32481cf27554e6e229939aa7bb182c30285d8a6f301f489c53758de64f729abc68d09662b728c9d0bb031a464a99dc22714194c261808cfea597049c64a5263a89616e48c152198bc649ba907d3b5073d471e02180a8a2a318dc8754fa1888a1d847d09060a17f1d8422793f2a15b08b4308909aa11723944379100a06b40d405150438c2214527d0c8451f4140fe24090a0a07b0fcc5414fa183763e8269dcd3b2a2540de06895131f8208227ffc1a521413eee1a390869d5f069484c4ea58386117c1174e958ec21e6a73ec761089e4632735c5e5217d394e31290fa9a93089c08e4d459a2e545a10bc1f3093a414410b4d438b3e498a69dcfc1224521ce439842a915b18dc4564bcd8ace1462295c1030a5653bca034adfa1160762546c1bb11712a2602091c6950f187c0f9921893a700c4a8448718af2146a42cc44d0eb9214e77c8dbd06963c92428c5f32aa91f7e1578eae8f8b178c0dd920e8f1b18cca18475d8c56232a1ffc3ff07951d560f085d88ccb15b48d245ed8c4a53e22e6c4eb249514b6314915088f307cc0db90f688ef42b491c413d80ae12cc09e808088cf101c1d9839c85a708a405f829baa3e047213dc5430e59065e0258858827b1f5c42686be81a7057c0cb407f81a609ec17982ed00fe0b9c09e8e271cfe39841628ff0827b04f414d8d4510e23fc214dc3bd23ea34043518fba827b388c09e8d36832f141407c413d832e04f46c6829b1c3e0d3481e8e3285370afc0bb413d81fe04f20cbc1451b1a04f609e8d8d0696387c0c4c2bf0e6a0dd209ec3531c65034e13d82f305da01fc14d80d31c5e39a41de82c51a02352205ac24f016a015c3de40f78b461a540ba81970dca11e2069c29b04f60bcc176807f05ce034c25984af01ee0ef409e8d0104f2010c64a413d858a0b2465e40f79c4634dc65b8bcd02ae057c66240d3853609ec17982ed00fe034c07b8e231a7a34041d283c31cde19946f640f781a60a6c13d80f705a60bcc36382ed049e0b9c0c4837306ea119c69c86ab06960d34692814b192a00c4155813c88cf119c6a184771a4a0d4c6a686b10e6e4de414c447787b64d42233c34906a20d3c69c8d4d263234920c4c3bd1a0103de069827b05e601fc1738d3701ee387c0bb8d8d06a606221c1c3db26a50626719935307b639f20bbc14506e503de13d82f30d8e0bb4127807f0d5603dc0bb8cb705560d2c169834d027905de03f827b05e634dc0ab82f31a6e00fc173818881ef01fc13d82f31a6e0b9c01480310705034e13d82f300fe0b9c0698029006203dc23381771a6e0e0e65b81570313474c1a58d8c82ef03dc23382f305da0b1c1a5817681ef0bcc1768e23197a0af41c1834b1c71034e13d82ed00fe034c35580f7058a01fc06986ab08ed03de71182bb1c71034e14f829b0d2a09ec17982ed00fe0b9c06980f71c4634f41c1804902ee39bcab386bd1bda22941e18e9481ef034c0c4829f0d2a09ec17982e70a5a0ae469c8d8f0d7a012405b8145114a03dc42987548a5b01fc0c48477857e387a069c29f0d2a09ec179807f05ce0d2c23b88a51152214c3ea847509be034c23380570102048c29682b901f234da296c0f91a71034e14f827b05da01fc7118e3901a60af40918a8d197911de14f878c88cf119c65c82b9196d119e16082c71c3d0e0e1738e231a7a364c02192ca83130a7c34a827b05e61b1c176824f00fe0b9c169834b069a04f40bb86bb114a214c23a84df09ce06240698d3d02b2399a0c4c2c71a6e363401f815723ad05de1738cb7197a32546528049207d04f634a846500b21e3445188a51152409433687bd10a61f5499d85952aa6542423b8083010206ec1c1875d09c2177c0c4813d0fbe1f8443481770a5a17b423385cc8f1b) (ReplayFast.packedGroup 6 0x1a54aa949f782c254b24d9c2f52a35237e17988de93630c3480849a987563e5a233c3d508cd26960a392ae93470504a0b49a189b255ba34cc69915b9267e0219518933b187c5a6499b9a4600924cccce70049265e19292da932b031ca1a49738c663faa4b2ceff0049258e4d0802492b30d8c1ad4955928219dc46049518eee522249cc63d284115263228548926f08149e948df8d8e237a49ac0ef291d24ce04f929487870f0c02681a8926307b4166492f80d2345a492c6770539248e30f89249243034448fc7f32a46082248ec1f328c1246e0e18093228d24660de8216922700fc8e949098ef22af2483c03f0176056407947218d3a1c841314483809a120a482c04b0a2213248f54903806a13ac09480dc920318cca6148f591ea240476482a91dd5240615282a11eb123d678c8efd055e3ac2479c54f13ed008612b800d004203047e648f18d2e4c52477d0a10c711a063408e47067638da340c341066a396a33dc7ad15e5193e37c857f0e8111de2ed88d4842b187c8c940f58026006c052802101ea23f44b7891111da41944b441fb831e42ba0d9c6352415021e8859200804b0094042d4a312fd00964b986810cf60094043808512de06cc0fd87ad0e5a501c30d854f0f5a26b44cf85e10cf6006c4ac829d08ee08dc3278907042a247a23bc7ad0c36153c4d6899f0bc21a04010949b0c9e223443493ad01fe0d4c1ac8ee11c6e0dbc1704215932e11da0fdc1fb28f226c20fdc1fb12ca1eb44b141b3842a0094042896f12e6153c30d871302064fcc22781b301fe1866a938aa2836743cc4a741038a9e186c2dc85c70c9e224c8604085930e021c0128973135a265408180850f5a1c4c49c408592e6009404389ad132a1eb44d681b30bc202149f6888d10d2511a295c1f3115d021604289a48207040c295949b010a527a295c9ad0f5a06ce042899e820726b4498949b125d021e012897311da021c08181b30aae14ac49b87ad010a26ca295c52b0bcf1eb44c9452b8aae02143b1855712621c4c120c61b099e4bacaac8795111a16e432741b38f66040e325858b0036008408c897311da192c49a89a3048a463a043c025010e25cc476855708d611b44b7898b0c364bfc4bb89110bb60344327888f1132218c3f195a1273e25a4263806f2395021e0fd808712c61dfc043864b28f21eea043c97311da1eb430e85570ca622344b7959d13250216083871308a64adc10c4025804a06cc47640258366192c04393ab048a006c0d98021275604644b98013004a19ec0828b8d1bde0a746c78103036a0214491828307ee2482042c973020a155c120864b00260094010801b123224f404242418aae11342f3410392e64eac082801b0366008408c867b171a37bc14e8d8f0d024ee43968da10aae1c4c1ab8939136214ac481899e810f06cc325808713362404081824908de166c10a93b1120a176c0d980210036046c83788f5040208c4a3c843f24de241a081c9730aae266c4809207111a047c0098025035623bc0d9864b0042006c08c88f10482040c0f98d8923da06540de88f307d223d2043c9090366006c10a86190042476c4b9899b0366004c01281ab003602943258021010e2544042895500f2063c1248cb2810f178c2ab864b1232193c44887ef111a18f400980250042006c0dd891d010e244c48d8591092e1eb44408761123d24760dd85e32472063c86e8998921318642f189730aae192c235846d1206501c48c899b0c9e22443f7891b15e624240dd94f503b12426481818f135118660d9864b12e624644cd8619120624d42f185570c962464327888d023e06dc8f681f3123518662f185570c9e223408f8013004a06ac32582410036029430c81b723da335c0f989128c3324bc484893300f21862481c577274118660c78cb2836706cc10ac1fb12c106ce0d983ef12e6192c481891920f61864942888d023e247410a4957820e522a30cc9030c9641ec48c89730c32247c329888d123b1c4c2299086842b085448348ff831e4b3a46ec55317c51dbe1f782428367240c325897300260094010801b123241ec0d98619123e021422887610ede1d8c46e85e126b51dbe3258919270624720d9d07b0c96246448189730ede264c47f89570366192c48c8af311ff07cc228922d21c63eb48b685e1111a23fc902899c8edf41ec3258919120625cc8ba876f12b206f4083893ca0f74c844964903a6421eb44818934933711ac67e49038f5a192c48c89732546284421f810720f618642a9911b13364814481507ba0f62442990c973264251e4837894f08de166c9d889111326262c3b187610c96246422791b7260a239c44a90bb11fa48144b4535b9226178c90288eea6431a0433d932126b61c9c84e535ba642192c237859b27621eea990c7ad0afe11ac11b864b123211bc2cd93b112e6264c48888fd13161d8c942888f0fe623443c286df28d2145406586330412063c4bb5285a17623fa91ec763299948662279218a3cf42c44474215836e07cc10a51db823643ca8eac61f21f5463e2a891daa25f01e489c50b98afe03bc9424e978a9a133c24b8e9696a715dc37c9582950f08eca3749af88b655224d5c7ad130d265e2358185031e42844d5476f8aa6267c4d689b08c33154c48989ad123507ee0fd89930c3223f4a51897f122242ec44787f30ede))))) (q (q (q (ReplayFast.packedGroup 6 0x6261f3954082ef06246178b61005e30ec34882b10496204440987d5109a05dc32d826500f22dec5338b950d721a9c35587591829196e61d8b61005e0ac41258813109a1a4432d8c390d7a4ccc61f465b82ee2d8401782b10496204c4268691031230bc0148133025a2dec5ca831f187a54bc32d4759857e250235ec189185e1cdc61d817702462d8401782b10496204c426869106f20afc3ac417796c200bc158824b1026213440887d50fb61a440c48c2f02ee00a417386bd187227dc61f8a630102015c02c8b95182a0afc98c4a638e6e2d84256826516f6298c26f80dd01622e540a9921c94c712b4885858e93ef2d84017869105623fac12546bd896a020402b8059172a196e60a82bf12821a9c35d418996c21af45b0835f0cb6062461d465b96c200bc156824b10221f541af9011172a27dc5bd81310102016460a865b187527de5b08c3b055a00bc12588110faa40445ca8813109a1a449998c3f0b861d668198c148cb700a4173825b16f60cb4854930f187d0626014825b04ca196c196417782ee2d8461781890d7b00bc156824b1026213461c8c3b055a0eee25a86be82ef2d840178029077605dc14f82bf049630ec60a8811102601643ea884d031230e425a952f1a4630f418f8b7a8cb7166425684b3186e140ca1c43bb805e1cec61e869718760ac41258813109a1cd439f8c3f18721aa499c417782ee0de2125c02905ce3e4c34d8c4082ef05dc0c4c659179505de5b086090b9e17ec61c865b0476053c5ca854302ee30ec92c84b51542041c5314029877600a40bbcb61056230ea014c02907760a7c0bb8c410d361d6412585fb13ee0dec39d87b70e7e30ec32d8189054a07b435e8c15008a2b0a4fbc5fb02c2059432d43eb8e9e30ca1ddc75907760ddc3dc8176877705dc3ac83eb16f60d6c17d83bb0e7630f21ddc75902ee0fac5bd83bb18760bec61e8c330e0a42dc2be8161029e10f461c8b61172a0e9425a907b2a610eee0bb875906b645545bd83bb07d717ec0af815b0cb50eee0bb87b706ee1d62132c599206105de620869b0eb227dc8c78b61005e05dc61d818907d60994409884d21861d640bb82bf182a30ec8c78b6118821a6c01789f707d6099440887d500b20ddc0918081096a444a0bbc3bb13ee2a0c8aa8b7b231e2d840178c410d361d6455682651022204c3ea884d187605dc0c48b9500ae42bc861837aa15f048c0af90af0101463e4fb83bb0eb20b2c541915527222dea8aac2fb187a1e2c61949f787761d6430585fb053e27dc9af879093ef0eec3c58c3d188218242cc85fb18760a941588c1516c21d3c5d989f7007e01145bd8c370a3a0bec563c5a309da2b1a4fbc05f13ee1d62561c59b0b3e095402f80270c1a182443080a3029603223a7c5990b3e0efcaab43bb98821d6461d8189077630f45618c330e9e0a941588c1516c2017c02289f793ee2f2a3a7c69b0e9d2d161ed8c1695870eec61e875918760624620869b049630dc01e86bd0e7e4554619874fa2f6476a35ecc3708ca30f461d86090b32173c2fd8c390986145425784e7168a2b0c23a8b410dc620343a743bb8eb230ec0c48c410d36463c39d87bb0e0a455426f83bb186e1af461c84af298d1af63ac818918821a6c902880d102222a4aa586bd176612b425991f116c1481664f89d308ea2ecc5b084ad23e30b2c0b281eb01550eee3ac873b22aa463c0c48c410d36182c34f87010d961e9435c88a510160994aa583a9176630cc1dd8c3083131aac3548c15031230fa8edd54b2aba2ecc5bd9193877e15828aac759053e0dd2571c1ed17951d666208c2f06b60bd417b8b7b187a464c3ac8aad874a0eb42b08bb28eb3463c34d8c3304ca20244078831155a1d643bf843d07660efc618915517651d662cc8ffd186e2b8c1d983bf18622ecc3a285a30eb12b8e2cc8ffd186e15845d985a30f162b8a1f5c599074a0ea41d68c311766529c1f581aca3970f9414e5193855e30ea8aad1551351463e2cc803d006a30dc7fe8b7aa30f1b2c393517582a63f72889cc392217059c5e550c38d761cfc857c4b5187141ee3e9880b28e23102832c6a90d221ae2818c4ad096612d461b91131871404602b812b01013fae354917a8ac3011ca9943bb8b3a167c20383bb074100a6014802f00722d845d9856117953f3601f859b0b3e02dca3b45618b32167c0f381aa884711d4211856090eb04b443a4f978c66146a43ac4e710e93d667a88d6b05e63c92607c2f505f2303a20dc6a9005e0ac425a92791f250b4e11382d3029e08fc12287b908c60fac1bc42d3829e089c12286590cae4ddc20d82d29e331cfc2c74c8789da321a169c14f0f460b4c9bb87a10a761e8c0a782270cb2150420dc609083532262758c889dff02dca2e4eeb8abe2d0a758c0a120d514ee32285cf0a76185272dcb110ab627aa6c4c017003a045a20dc41b09b6045a20dc06300ce106a392c725209240c220dc6450bb1020e9b180828833106c20c4d23805604cc0404875954612c421d88751c691c867338e651cd2388c69e84e9095e1c8232ad4e50ca9345e10091f093f304044fc45c3816e051c29b95b48a4b170c2924ce788b254a266bc0312a7124f630f893c996715748c34be38c6e4f325a6c5e521851c8601e872094cf00ac53341fb8bb607ea56ec0c126752af62ef95ae9547) (ReplayFast.packedGroup 6 0x315463c8bb918de306c15486670066095c637859b0b32167c06091a7264a09c41fd80271352015402d88370d7a20343ea813126ae020407b8c688cd30aec1c143fd877a0ed401480050c1a182c212932507fa1b5c12b859d0b361ac434382732599199e19f8b988cbb0cf463243fd97320cfc60d43e1885a0d6a016d46304ce1a6c6474029805200b419a8339066e0ecc6328c1b07c22e621c3c03500662eba12dc33718f906be348868d182503662748c88805300b412d8bb70052315205ac5370e662732014c03305d602cc1c388110fb602d481380e101b22f4c5cb84df024604d462d8733005102d6175803301660e1c40887db0b32173c05a81af18b604d406e84df09d6317ca529439008a13220d7c0b517a60bac1de80cb074a1ccc0d783fd0d961a7c98084330e050ff6167835f065a0ce44ac8b9702a227520d7cbfd05d6137c2818c5f0d2e1b1c7f78ed0816b0bac1de8bfd00660e9462c869d04ce2024408880d0faa318c2328bd3006616642d18c9f01a213a44f38c5b02c605445b38b97055a02d40c38a66805b096c0d783b300590e1e1d283bd17fa318c34d826684b7096c19d8bbf070e0cd45d843878cbe197212dc33b070e096c33483fd07f60ce43e38667066a30b2333c2eb074a4c5c404883102ea0e241e383350ccd1f1e15782a1184919a60ba8387006a096c1fe82eb074a1f1c642869b04ce20244188389078e0ce433447c782ea0e1c01a825b05d60e943f3880f262e0ce440887d50fb60bac059824f0b320f6c1c1865f058642245aa800b00aa04c43e3808101ba119425684df091a2e72407c29f07051f9e1fd83db17da346419c8ba68f830af46134759844e090a335c22708c119a65cd82111905199e60f8b931a322f1a1c3c3870cce0cec19c83bd057631dc98c8b988ccf0e1c12d83fd18060f6c19d8339182208445c7438b8552302a12dc38b04b60e1e1c383bd09070cd460d4387866a2fca12dc2eb01660e9412d8035090605d41c3438b87160bac05983a5070e00cc0ba848306722e3c32f86618676304232fc6b129262502241c65f0cc20b5a1c3c2eb01660e945d7803517821a6c1338809070e120a1c5c38b077a2ee21c5c2eb0166093c0198175071620dc41a881d05ae19a419b87c700aa540c1de83db18c90e2e0ba803305d602cc12783a507160e14335866705ae206c3e082bb078e015414a46bd877a2da234cc7a308c5197619c8b88870f206441882d70672199c19a838707160f1c0ba8b8904222ec232dc0cb0bf611c4304851d0b322dcc5638b5689070cec5df4265824e2e2a0d7c33b18c100b619d8c76800b00145fb81af008630cc0168c2f0c1216742cc859f0bf630ec1328c3709062dec620874f077a0b245d993ff0b4630f428e84ed154a2b8415483ab182a30c41eb839e8ac3010c164952a890700145fb8c33077a00145fb81af18660b246804265800a2fdc61986a304ca0c8480542658b3200145fb9001035e1304a0a8c330c1217ec28d8323077a44420d7cc33005a30bc0028bf716c20ef40d781d51876120c159826506462dec61e81310ac230dc1fb8fa68ac313b466b41af800a2fdc61983bd16c200b46178c3b056609945bd813109060b9c1918c3d0d1606bc61b84b32a1613b440688b31152197435d41af800a2fdc30485990b3e17eca0a900100a2146c0d785770af22ecc4dc89d90322279a241cc3b04ca00145fb8c33077a2d842e79111186e131c2598561282231042418bb28ac330dc5bd802d185e18242fd8c3d0a3a0be45b8448396c200145fb8c33077a444461b84b30b32168c5864265805a30bc5b082b3000a2fdc61983bd00920c841328d010ac20a0488882bb17661a246208c37182a295c9ab43eb89be50521bdc5990b9e131c264850528290a2e2cc859f294100b60028bf7051600b207bc4ad200100b60028bf7188200b4162800509062fda016cc3b176600145fb82c51fe230dc2d183eb16c200b42cc85cf0ba212cc2638ac50cb607540f7837b16f601244cb8279187a0e941da80f718610dee2cc8ac50c1217ec06586991682145c28e81670e7a0dea34cc0d714a9196e2e783eb098e2d8461b84b30c1216642fd89b71796056c0b38b7b1872145c2748b4087d700145fb83eb258a0ef461943eb800a2fdc145c3151865001600283eb176505de161938e800b001462040298cb24982002c177000a00a40a48bca83370114a524029800a00a4173803918761a441d68267102220340bb819b051630dc34c84af1872058c5e5428b82ee00a430686090b36167c02286bd182a095402f93c122f9066e002865b02ed001601482e7007230ec34883ad04ce05dc0028c370336305435e82cb05151af661d8177008a204c426802904b61664617833f172a1af424884ad03311af633a869f1f9a0cb2145c28b172a0d6419f8c3f1a3a30ba145c177008a1af20cdc177008a0b0c02f8ae30145066634882a52065001601482e7007230ec34883ad04ce2044406880f0fce2024812817704b616742cc859f0b46327c34c89e7095a066c14f82cb058630bc60a833f172a1d648e4803f16f603440cc800502ea0a2c61883c7073e0ecc194475982ee0b0c165825b12622f2a0cdc4df0b32279c0558e1903aa066c068925f16f50fae1f581768d7b2b8c9fc465b82c22f2a125c4ad0155)) (q (ReplayFast.packedGroup 6 0x1fa60ca818d143d1f9e00691a88f9b1f2482547c7918a0f8a3bac7770e4b1eb458147038f5a29320d7c76b0eee10dc3ba86130486092422d81cf035e08d47d8814329ce053c00786bdaa6e55fa0c8c191149119ae3b586678f5a2cea32fc1f90c5224e43f890ee8cbb187c963459b801e029a1c4c61f113d05d60ba80330fd20e2206cc0d91e1d0fae42081ee87171abc25541af8c16073c32381ae870f070c11c822e870b0e1400b829c870b06a4005829c84cf07a484b42658c5617fc3f9949884c31ebc12141afaabe0f8a07bc6a1059903761558f4e81b30ac475640958b3e55da016c0d9190e3232014c029000a197c1d2802d070a0e1c0d783eb04c2202c4148813116a03dc04a826506d1025613387af012a199c32e80f7005a00a400282670f8e0e2c2048725049226bc1f88854812b03dc0168385070e06bc1d283eb04c220443ed8029000a199c33586090b9e150435e865d04ce1f1c1c585fb0cbe032c28d840904ae0d7c2cd85990b3e05b402f8725135e215414e8095250219bc7ca80af0e0603745d284eb173d1f1e204843f0b32089c68c83e507ce090c3d88a0f146e2aa42f68a648d7b048c6a486bc8cd7199c32e866b0cb21b0c1338029000a102407b838b0e4a26bc1f988548e4b0f6c22e46c3844e0544122466b81ee2fb40148005068219743338409178e18342e883db08ba08b40608065124a0b92133c65d0cce00a400284090cbe0e940168385070e06bc1f582611026213430685990ba219ac230822d01820b9433886c317d6492ca9f84df17c2122c25686bf17cd099612b859b0b3e04c41328b5917d62fb4060805b0d2e009c133804517c11c0e058834701ba32442768c8a8cd700a400286670cba1024335865d0cce00a4002840901ee117c1ed838a8d7b04d40938b9e8ccf197c1d2802d070a0e1c0d783eb04c2204c42680f70cce3204641869719d631fa333c6bd01ee00a4002870301820d1419e82e5185619dc03286668e070d0c1a28ba68d7b197401681af085a40f232fc65d005200143688311118200a4002865d0cbe03dc35e8343068e320a35ecba7068a2e6a32fc31126e519761c28029000a197c32e83c48cbf0e940168385070e06bc1f582611026213407b865f1906419463f465f81ee0d1463b465d8b3a167c20b83d50745196e2768c6887fb0fec7f240ab83da02aa1f5c38501ee00a400283eb07e62ffc608842d068e2e3c060834105ca2fcc33b894087d70e145ff838501ee00a40028c11068e2e3c9db84090cbd06be17a83850052001460782e701ee3044a7e81ae870b03dc0148005077a0ff413483eb070a196c63b43eb87fa09a41de802d01ee00a40028c7707d6196ea7e834717310ff61de802d01ee00a400283fd15060c341f5c59918e631dc63786c50d521a2c35c88a5110a099c37383eb18d10ff62e782e7070a3fc45dc8c6f0d421974634803304fa1ad4021895516d22e64098813c87170e2c615833f174d0e2e1a0834717250e1617c8c72805b00b41c5802d05520ff2016c02d070a0ef460d4385805a2fcc1578c2484cf1b1427686e6835f0d1c5c7402d8cb60e14133829f01ee00a400283a50a3e00b417382f5181e0d9c4aa8c1118162e3c1d98bfd182606bc0ba87450e060e2441b883910ee1f347fd8c070d3e1af2381c29f0e051af62cc80450922529425684c109be38d4604402d870a147c32d826700660a7c07b83a50d7a0abc1d98c5d005a323c0ba880910620e24381c3c7182d1af628f829f1822305c1ed865f868a300a32dc38517fe0abc637451f8a3e0abc1568b6e8a3f2d6c1598c0a870b0e143e08029000a0e1432e829f0a3e2da45b98b7506120be47f8865b16d9197612b859d0b361b442cbc6a10d0d0e161c2851f85660ff61de8c6e870b1af414f8029000a19bc021827d0b36167c12b805f004e03041848b99053e00a4002866f008609f418480f7068e31da133c0f70052001412b859b0b3e2efc1338bbd05662d5c021805f004e03041a38b8884cf2ebc1578bbc81ef00a400280f704ce0e145c4825706be032c30686090b3a166c2e785d1067e2ec4358851f0e0610b416c833326ea459c39283c5175a150c2cb950726a608d41f8865904850e16133865f17620cf407b8267005200148d39325085a0ff45dd426781ee0e1c0148005074a099c8d3932505ce10b432f8c1b17fe0e2c13088091062469c992842d18362f648d39325085a0e9432e932507f6105c1138c55070a0f1c34c43fd882e0f12133c0f7070e099c1fe87c7067e2e3a3e3c2e7074a0a84130880910620cfc5cc842d07662e5c5d5817507120f1c1e48ff717350ff613382e701ee0e1c014800506be032c1fe8311085a1b5c3818bf3185a2e4c61480b1024e213c40887db0faa037448184df09da308c61087c7001a0b923e3c599091a309425684c1055e40445af47038d621cac00a8667a3960a621fec2e70dae095c1d2859d0b362ffc60d83330d621a1c637802d0d3e0f1463c881118d20f5c4069357052e0b0c5b4426781ee0e1c01480050cce099c28f8c1a84cf0e941d9851f185a30645f982f50d360ff4133451f8d6233dc28f80152505199e07b838700520014333838b85420e2a333c3a50cce0ecc19f8b8f172e2eac17a826107fb202441889a907f64b3207bc029000a0ed41de83fd0cd2) (q (ReplayFast.packedGroup 6 0x4a340139271094e210a01dc29f0222048c129928102da01240d4802700aa49c45de919109a60c2c80187e900763d2c19c8dc680771c5c19c8f4f1c1633e401d813c8e2f37346c58cab1b924c2c6e8410f8ae608cc1b8895302222db40878bb304a64a040b680490352009c38b9096976711cc4a9823104660dc45db815520722eca5dbd2e909730ccc1ad410f92a606b4119837108e604445b6857316aa4a040b68bb30092009ca55857302222db4239823306e21d0438e8953035a2d54940816d1766043c25c4bb38ae60dc43a0871b0c92384c16683d7053a529c0e6940a96ab09641298e12821f043c0248fb5004e1c5e2fe92708973254c0d6857304660dc43a0871d08e604445b685710c721c5c25c47e99e5e3cd479c8e051e624c2c676471784660dc40888b6d0ae61c5c12982c9057605b45f38cdc8e2f080408890f30ae608cc1b887410e2e1c6c2398b6d0c92384c12c839f294e4a0433982cd218e0a7429c81cd0bb112e60878e1307da0e6a087c11104a64a040b68049251e043c22f42338462254c239811116da15cc119836f25de1c5c25c82530fd21cac197815501d62f9c334928e950728ec5098acf15aa2b34a568ad28fd3254c08890f307f112e61b7811116da15cc199832b2746055412b90f317822f9a119c2330ae60d7c3a0871b0e2e0b843f48155177a12e23f4c35f16be0d6a119c1110ae608cc0b087410e361c5c61382e110a508ce2b9823302b62ef43a0871b102a12e614c92d311163ae45414233822215cc0b687350a8a17f48fd835b25aa09e4952804d0466064451d94b3142506463f4819113f90bce2ac92f0846734d470b82f31c0908c60888573176e08c439a8bca846315cc08884730466175c5aa860f16da2ecc3089395039e2edc38e845f046108ce2b9811116da2ecc5db871d045a08cc308909b1ece2eec25c4953822208dc0e18bb704661c741f78f6689731cd40b844738222254c2b98b6d097211cc5d98bcb0e6a2eda5e5c171007e05ba4a9c95306de1ecc21e495397961ecc21e811112a643cc11b84b908e62db42b985710c922fb4940816d17ce03ac9e0931300d64a344214bed95162a745058a9f24322a625f3c11102da03ac9e0928d284d2f2e088895321e60a7c11b83f897834d4c80a88aa977b49c42698ba492a71ecc21b44b9822215cc38e928908b21ea421b447388e608dc25c8953022243cc2b8894b128625ec487926511f126762f1913092a7095c1298435086e0dbc37b832c897308dc129825502b6055416681110ae20fe4879894312ba25ec487865d11f111ce00881110ae61924239816b02e20c6c25c85d10bae2d542fe860f09a652ba239cbb7022215cc239873502dd12e69d7843488e72edc0888571177a175c0e781c316aa17f430884d30462117c5e0897b08e649ec1fc44738e16263c33a8ab7087e01bc487899d296216bc4b689670bc2156495992411122171c3b09133097211cc4a94bc18862007a5dec111045a4ebc119861108be426c5ddc01100320fb41f780a8976f04442b98545115618448704bb38222009c946931124e12ec65ad8fb2975f18042144bab875a3d1a5d2c00b002a03ea5cfc0590d5649aa5cecf37068e36da5cbc77108512e560bf81d296db11bc5b64b938bfa18040644b8985d63cca5bfc46d08de15040124b7b871e40625b7c46d08de00942b98b6e96e71b5c3964b7181760b8a5b7c541234e47ec2a14b6d88da2d54012401f803e4e1a310c63d0c41248e2ac892296cf3d546c082eb1e712d866248c3505d62dfa5afcf5916be2d841758d7c96c33cd45afc2f905da35925adc01d001e03ea5acc33f1de52d5e2cc959896ab15cc2a14b418022008c0d84ae3802e002c0d84ae182224f8a168c76705a21124a5490f0958f134c97e4ac5803a003c0794ac3801a4b0a556c1e7155301040d44aa5808609e2550c35f026e04ac6964a659bd60d246f44a63998632ec1a48cb894af23146134a558ec21d8c0de91ac8d371a6c01c9160946f18dca694a0f91b21fe410449f7820a462a25bc693096d276624790a093ab1be485c80ef0afe24d419790010db63e5a4dcc6110c0203b42b481110a2e01140b549b7911e544a4d7c777085526a69528278927341d444a9262840b0b848fd8d05040a18521e4ce791d220f247234937926e11042268a6e926f52dc53649319a0a24dc17047838c561e0a492c6590995240e22c8d16916b030408d489f913e04bc09b8ca4913f32f40968d92910b399c66281311a8d219e1138120909f1a8418c8cff0a06132480048398d220ac47c9483780163e5241ac66f26c120ce0a2927e906318cc89e422b80c608aa40dc5f30bea219c2784811a53a06b2407c8331ce120368e9800b24fd1dd600591c487ff110414183fe8ee71be4077851a8ed711047d441af8eea1dcc3b58777086e19ac3d081af078e0dfc1ce8810835f1eb40d7870387de2bca06cc0d919c119ae3d68ad6835f1ebc407881b1592284c3b58777086e1c0c33581ad15a6063c6f883ed035d19ae40d8ad514261c0c335877503f2203240dc81b10531eb4511481d8bb6451240dc7af0e0619ac3ba921710331eb459a480f8eea203c1bf87770ee60f1c1ce876b086e1e84408c4411ec9203e381866b0eea07e450987af15aa2024569880d84ca499a404d06923a9) (ReplayFast.packedGroup 6 0x513410181cb0f8e21ca748d1111d65069e0d3890098131c4c6044d8b8aee362cac14e79a2d60faa739c57f1fe939c632294ba9cbf155c38986189ba31c4c4494d8b89ae442423d8577033e551a6b2c5e128950fae0e1823720f20faa205ceb30e1218b42cc864309ea106430a840b065e0cc4162837893b342644ec48738ef621cc3434d499d2638a41d48e729a47397c73783a91c4534664f38d3b05a11dce2bf87729a2f16647e444f38dca035c87492530be613ca0d1c1a312013406319909917774a7494c8179172d085e24e82170fe616ec5dd4cdd831a127232fc7130cbd330e3898cd89923550c7d24c8fa0060cb2646c0d12a2634ec44785f310c63e6a645c0670a7e22d2644c8c50b3225cc3198c878ef6465a642c5771f9d320e0689513206e223c0c287f310c6448c2f991d91f35224e2a7889324b932062cc85f3099a0996132861498ff43aca5d877a98fb40748364c7787de0922632c23708be246a5cbc599172d28e60d9842f1471042e085803a947308042cc86490ee228e431a92ff04ee3ed2341c71321164c1226ec1c3046e41e432482010ee230cc3e486150d06137251cc771040210bc9ca8a38972f0f8c1f6955e9473192431a82010b321dc430a87c325fe013c2178a39034247ac44e8027018e0edc5cb48838ab2220a449c8930ca5318e0cf818298c301442654c5f81aa4daa62ec6012539316e2a1802498b3404c3804c5581de042426b82d91f8d31262388c488c7b18f48c44c49899a1452620d157007530fe04e9294987b0bec6a0479d8bf6182428e44d18aaa125c8cd852f285a13443ce4c3b8b4641025e6c0cb0df22f3261cd2690001274638989d0986f156c03d813e986b032ca3444f989f203e2619c1112b2130c63b091fe985f21245794c2d839e08ba615c3e915e530a60ca87530f051bbe37d86ee90a3116c4284c258c5e159489e4851839e21448794c239f4a0e7a610cdbd213e3c9260fc459040210aa60dce391cd20aac65e4c19802e07048f24c158c1a08b245bc195116d304e088948498231abc2ec453d8c7214f2607d2e115e5302e8f48115004d0a1e143916098130414297406d821a01b2603c459010d300e47388952a252ff6a75951297ef12843964bf381a248cc3f8912915e52fb6224918c97cf22345e5d07523f92d46307861108492c3646887f3286d22e60fc946a904f211cad64381a29e2bca168c2d107de209a0bac3810fe64394468844902e90e0644788e10892498a1aec57f06de03bc11b817303d622e2168cb2f06ba0e040fc8aef06b60b4445fc7ad16650e063d6838091731be42bf836f217208dc8958b0c87030d743d98aef11722d4417381f90c3e2cc4599884920c2238487288d11f52100482a878507021b1c34988be977b17fc3078516961b2ef45864bc180b64f825dec16f264a1d025a8c44516651a0e3418026961b400419642d18ec20b4225bc70f0d8a12da45cc7670eca2d42413c82706ba0fa450f865d15a5209e597835d0f5a2bbc50f8823a0ee2cca1aec35d14911f3e11b906e8f3b1c3c25b435d86ba2bfa295d2032b190d762958b19177a0fbc1fa8b2f12760d722e4c6f90b910d7630f8aef14ee2cc43d68b330ec6113c55d88e111ca239c4688825112a1e1436f835d13ce53b49dd8b0d0a96155c59192b51f723ac438580ff2b022a5a1aec7ad1666070c1ae823707ee0d6c7d185c995060dbc85c80ef081251421aec761089e0fdcac88a9701fe0444141836116461c4c1ae8827104620943e790b311ca22e43ce85c90be214c25dec52b07de2cbc49d87ad03e62bbc59990ab16612a0e85c8fa7126927c6067953a8a5729242958afe90a30e343bb89f08a57287c541864b127614ac83790f30492044459790f301fe0fa43d690bb111a223c43490750fe62cc45698b3316461d8c457871310a21e52295ca8307d2287c49d90bb111e1fcc5988ad30a5629da5ddc88f29f52ece30f939a950724ec50f8a8315dd2d56073912495072cc42f185b116661eb45974a698a0a0cca4a9c7b315e524ee3d98b2e8fd3033c104471b8eca50922cbc09d22b505d60fc8fa90c5645748a99233223a05d229dd47f11cd1366a1684d90b6e49d226cd42d14d23ef2239cf851db60bec6bd4329932a1062118c239038607ba09ec62f21d503de03385cf0c2a14ecab940478c920e7c1cd94a70e8e56aa01dc57302222db42398953046200ec09e8371008e1c6c1948b5525021cbc1b881110ae605b45b6920d2512151494584d901d603dc3d9870681ef19cc07b83db073e384a194c57302222db401d813d06e21c6c11884730b2e0ca40aa92a68653095c92483291275165e2b9811116da00ec09e83710e36254c119928102da1fa41668597022208cc2b985710e3a0a745de86f7021d1fa609e8371022215cc5b6928100761c6c16683db0e5e4a2238dc25324764a040b645979156129c14e404783522ab4023816c84671c6ca5e413d88e6254c01d811116da15cc2b8872f241a4a242a290fd115617f430784d9094a0fe41ea929d0e9206b45418e1316aa165a087cadb14262b5456c9219159100ee087857304660dc4118895308e604445b6803b027a055494092e9066624ea09ec57302222db4239895304660dc43a0803b0e364a9c166813d00161c5e1f6829c827b04445b685730c92)))) (q (q (ReplayFast.packedGroup 6 0x317e94e929903962e5a42cc153032621646448ad515e2063462f4c899912323c0c2818d031e2b643e18ad2991f317c3da8af4991307cc8558ac91903114c3ae48598326054c59c8adb15ee21643da8b3e8327064c0a98a21070e30ba62fc1f3130a438c3f8910e985f2cdc59c914f07de2bc21e7c3ab079d2fb61b780ef28c9064e3da8192930b11448e1419382a6064c4c249d5a74e54924c2c8a30f7225f61c08b3a82a70f2c0a9468396062c4458e8b270ece2fb231ec63d138e01f44f0463d80f201dc54845ef99aa34841d484928b831c4c59342db8ef60b6a2dad1bd021a02a224dd1a31cd512662cc8c8882a7054c1ad85ef14f212644ea8b1b15aa2cdc59c876320ce2cb40c6862b03aa126c0e792a9164a1a0c4f4897d160207e48a987f10c7a17042da90f692fb073c2cc8649113a25fc4bd906f08aa43cc5cb810902a205241c9802712f312042654683966e18ac09180d10492082483787f1160210dc0fc8bd70c79126e24c89d516362b5459b8b3915e2126c4f48761031a113c341840b164a42cc8c88783951a2a62341c761031a1d8c315844f0e262aec20588e10fde1fcc46891f304121e142db84eb1309126e56a8b37031a03441048bcb0fe112664ea8b1b15aa30bc4f48b0f166e2ce43b19067165a16644bc897d09322bc432f8b0120de43cc088814f0935197e59b818d0c5607e41f693791531126e0e786490bb22c3c5928d450a9a126c32f8b0089372c3c2a6906f21e6054480b87130d063c6c7ad44998bca06343b1862b29ee47cc40b81f503ee1fb424d84990fe623443c182090f0a1d343a88c5e985f2c3c2f28ad5031a0754091807901a209245448209086e1fd483787ef23e62bc24eacb3913aa1eea614c495092e304c59249d595aa2cdc3b19067165a16b437c8ad5166e1d8c8338b2d0c66075458785e5185227a4077857f227a2c9424b89d5102e2bc24eac36f185e10dc4ea4c2f8c9211546804c29961e179456a818d12fe25ec59b81d5024601e41248a89086e0804837878d15e22c9424b88178c7e06ec3b088168bdf0ca42f78c098f722b5a2f7c5ef10be228c3b190670f722cba558c7ef23e517be2f7885e951333045448df090bf1ee459d45ef914617bc42f88730c5a2ac47ef886495631d8c3dc89eb163a2c442b895b7164e2c0c490c4490d0521963dc89ea90bf073c7ed818d0f721f1c09184950c562c7449080d110be08243fb88651d6611c4a198b27093e2c4472d85e5210926163b18ab10f2a17cc85888e08f8f16b44c1862b2232063458880790f8e44b458145ef91461d8c2f787b910e62bcc4f58b1d0ae208eca298b271cfa2c42439c7b9150e27aa40bd1f310e653da2f7c8a30f7217bc5798b1d124223848fe45ef91461ee43b1863f031a26144c08af303761d842d68b110bca39aca7b87eb102e17bc83a8881164e1e5424a856522f12abe2ef93b28f8f075422a87c691471ee459e48178c561fac3f6907511a21e0c49087950f0a12de3a684b688171fd447195b082a7054c1e5c7b5070f1ecc59a42b78e26154408291e282a7054c1ad42b58196467a143c7532299054e0a98193037f0fbc510419387de2db20a9c153166e2b5453c8a2115e22ce43158763089e212455d8b0111c2238c47287f311a242cc43790550f0a064c3dd8ad510922c040e193af1f4618ac2278abb11c2234482a8753165a1d343a887630f0a2394412886f11c642cc40b820112fe25ec0df8b1b0dc20a1c4f48c330f9204245928fa51cfa0274587428790922c040e193af01fe113c4bc897d07ee2a641b282832b020f2c38883a90cda0ad415b88a300f61ada0dfc201070e27a41fb85c883272cdc3a98b2d04022ce43b0844f12f225f411b89e903262c6c1c387ba83271d343a891230dc203440fa81f70412064c1d581bf050e0f2a1c3c97f12f61e342d68b2518122c3a0a9c15308160e1c5368a6f14fe21245354387886e117c1c386010c2207f402387b9155e302e56b8c2f16052abe22f8adb15ee2c1c22090808817285c5098a151092289a0a9c15306531ee453d415396da102c3dc8b3b15ae08e42b8955b226e2cf457987630c5610fc55d88e111a230a43c286df165e42dc32185990c5a1c2484994530652054c0a38c8e88171ee456b87b915e627ac89b8b3d087e102c59d8abb11c230a4597440b967608e4384854b038618b49e58761226e10fcaad82010c8618ac3b18abb11c22344490891f19021e140658aaf0dbe102c58b8d1512da25bc0cf8c0a96db1ee4511499b804a04445b6899a9f6333e40928dbc9f531be4a644fa581264592174c2e705d20bac71391f71a813e6e07c8633257d1da6895819f20550cce8f5833285ab1664a0293bf0bb10a163b482d5080106fe14281be87a70dbc0779472837f06fc1e94f6788e2189216dc2db084d246e11b891a8483153c1204b7f96fe4a2a739c0e71ce53d96345934c90eb00c443a4c1f855654ba56ec777183d20e601788388ef31de4ab449138282244a55ec14915b918963128abc954700c45514f5980ca543a4d9c691136526862b689a08e331c6438a871d004a1a1a7aac29f27c93d1e01c950c8bab17548624f3986de193a6ecc06f1bb13bee35491b4923b18ac48e4ed1a4623bec09592ca9d6340ac2644873a74a1faa3e3c62d0c86166494c929d1212) (ReplayFast.packedGroup 6 0x3fde7fb8f4c81c7038c7305081862e47d283dc4ad0b1d41960a78e84a037056c7424b5980ba406a429cb5910a5418e0aa8e8481e70b9c07950438c02410a824ccc11a8204cc740503da3f61ca482491a72079230e2ff88c2a09718048825047838608d2820c245079540b627e902c97ef13248358bf6a07b1abc2a1502f90d640ba819c34b1e6940c6351805104fe0db4140502789a64c4a178cedf05e23cda419c065106534268138f79096a3422813c4af0962343206dc0db1f01402e35586910d7249dc98640d9a01603626d2cdcd1a560bec6d25025852a0a5c00a938ca017402c15282ab19a540666d282f11b6d403e34882b122f620e2805cedb1a1a0a8c7874ffb9f023b6417d8d7881b73cc41788ed8816302c409280da9f633ec46b54ff7825a36f27fac3b50e913fbe00a800d01513c6e801883120011b6e36d8f1a9fd728bc1b289ba9fbf2a6c1b289ea9a0b0b9c682486b8c9221aa7e7c66f07e647d2700d18504692d665ac8db7066a36ba5acc33916b11b6e09b81311af109ee99286d70db609ea647cc8f1a1604bc65540e39c02365206fc043271d000e06f800301c53f261768f749f7b00ac0404fb5963a2cbc58890d116693e6e0148b7c845703041154f1b993a04d413a4eeb9dd632740938caa9dd704ac0988d2a9d230aa46704c7998f231a42d18bb89c0304ac6604b9d973a0cec19c8dce9b170bdc7c24d459a8a334c1598eda9a8b0abc1568d0c9a433dd455ecabd1d0900f634e803d08ea53140cc4d0183da3a12460d3b711825174100900e998712b42474c29896630a2647c13702563722644c123022d32060ae8e8498ff00fc0ab878e98bf1b5c5444c5980b620cc95a890a95130c1490948b382ae00fc7eb47db8d163d9454488b300061f6c06f4c498616205261ec1ed049130be03288b4985300c43479011181749a499949f393e627d62ae8eea91e723cc4fa4c09ab7654c25d8c6a1063233fa5bcc037026a13a48f780e293e727cc4fa4a8981c63fcc9a640db8d1613b406d4a878d3e2ada507c5371fa926a63479332933300fc9fc497d948229442228a3c9203041452348d7936a286403d8a0a9147228c080810713c9228e4e0810514e921ce8238614904329042248a50902f189c6df444b94f62cf42258b028f8f1b6c80746298db21df22f2c6290c562c7a24dc0790bca44cc3f7849a8bef16443128c490bed1d762c8862b0fe21fd43fd87e510f6236c266862523c21e1232fc9c101a229ca321c2e71f6a1e445f28eb8879701fc74243818796054a1bbc2f51c4d08fe7428c3d1c4d08e6173837682a7054c11c82ff047e2b540a9823905fe08fc59c8b370ec606341c083879636035c50792528703054c11c82ff047e2cdc59c876320ce2cb40ea82e70c660e0453c8243229e2bc41f69299135231ea1c0c23902a60bfc11f8649166e08e459c876320ce2cb40a981d505fe06341c085ad161e1794614881715e2340432f845516010e0617389e90492033c6f883871a8108fe604823f0f7225f459d423f85ce06340ea87b9047e2d6c3828999214a35f406b8b1c847f0e043dc87c7047e075468a87e7216e25cc1738e910c5a16643218eb3253a05ec62c83ed0eba056c0cb8fd31d711d761738d8a847f07543ae823f220606340ea8a8907da18f23e3c7b907020b9c45188d70f721d7459d87c710e50e060ea8821035a06343dc899912020e045998aaf167d2406a77890093330b9c5ad8bb09203063448080cf04121fd43f7897d15ea2de4598497d955e2cba480c9ed155e279a410c8a3120220843dc8c0a9203228c3dc838194f606341c08c8e9043228c0c681d505ce1ee441088d7950e15c45ad87050b821ca47c448218f7208041738e910c5a1664321875d12e6316441087e723723202410ce011c2e240417b82fb05e2382c69a8fd71c0917763b19066870f1f9c8dc42ff82a60bfc173838685ff0b9c3da843c84cf44448494239847232240a98a2115aa099c58d8c5f01ae1d8c372925311ae20841fb8a9904ba0d8417f4387870e10f2143c4532342255a133c239070e08e45108267185e29e2133cc8904722cdc3b18ad504ce2cb490d82870b7217744678b0f20ea1e5438592b50e262c92133c2391442070c324815305ce2b544bf897b191216643198267046e014c1fb897307de2a644d48af110922c041008c7f275e42642ec8d45164a405c0f58cc284cf08e451081a30386054c173843d13d2033c1338d410c923e6c8e9959e84cf18cc11c826714410ca683192528473322411c87b5065121661f78ac88ebb0b9c3dc875c86531ee451187b907de25f211ccc8902a62db43da8d2104720ca211ec70525d108e6173843d047208f43dc89990e0a2d6c58e80d710b235f211cc2e7087a1ee411c875d81f21d743828d7d16b72cec3728b1c84731ee411c945507de2d6a690c7b506520b9c21e8e910c5a070c11c83ef27961c243dc8d21047a0fdc83c870501f6362e1ba92e89a430b9c21e8b5b0aca1c1407c8c8186ee4ba25adc2e7087a27ac0678c0b2ab620345ad4bb18e0a385a5adc5c10e5235fa42cc01f16b62ec41f5475d819e035c4f141938346362a0a9c1530326322442c875d15aa320462fc387166d1d76604875d19021ed4a188b308ebb1ee43da8b3b03aa18b4321875d087e317a644c8a31671)) (q (ReplayFast.packedGroup 6 0x1d9430e863b0b26062c1d28abf0bc64f7ca25888d111e41d446890611b7e1a4c1f48a3d129225344c092150b422bbc0c29099212e13842fe86e109ca1d742df85950f2a1d5c38588bb15c219b43878aec957f1d941fd861d13fa07e41f48925142a083eacb893924de2afc1078dbf0bb61784275896a9cb70b9c21c4939919e24e446c4827a176209c4464e258c3a42ec03f923c9303176c4c04c3b87ce43e422f860122d1303e07c835b085a2c024c0c18f0b4125ae9768a1e913b07cc93e888f0fe6394c44e849c918f10b4520489d830a193684c82d08b4354d4a254593831603e43dd44698bb64d2212cc25904ae2b744ae418b87ea062a221c257243e23221f0c61d20b1062e1f4818a877b1664672418b8f5a03e40c58b348767426c9ea85fd2b350ca61948b2c831720a40c583b315ea293c53e90bb2236223c22187f3160a231c1f043b38f5a062c2f1944b111a047c2c9418b90521eb459d818b16062934216835b07e642ec607888f161a44d484c8b1c831720a41fd843907e60ecc3d6818a8767178c1fd84391316262454e8af5149e41b40dd861f03f242ec0c2818f111e224459887f30fde166484b820f0f8a077406589ed00de01f41de83b3162645ac81f889d004e04245c988550606222a0c5c2e718760e9489a83b3213245ac52680738b421d9430e863b21764854446888f112211a43f988d10fde454c84187850316061c349864d09d603342728a9b15e626048a4875d00e61654803464da14211ac2cc85e312da2a4c575896b0f8a06ec0ee807300fa2c2444e903f004e02bc3264c0fa176223c646842d06b62c3460782d0991b2b949708afe98772934611d0bb111e1fcc46d8b2e96db2cc458682d095cf232401381090492413256fc8db05a126de0f991d491b707e48ea48c783e612748ea946b030a2cc484c8b1e8b272934579913f14f506960d28fff213211c46468afa88d311a42c9875c90db01e461d8e6a9037157c2ae8b088ff72c344db47f7961a223a3f0caed020a276a3aec76503f21f9231fd0511f3918868798c228acb1d844ed4527830a1f0c0c844e19642418457544018f321e6c3b187670ec22b9a118c767080106765da8c43075631420c1c19d030503e672d881b0f7243645b6864b0f5e0e0459e82310a4e2c7407c806f0bbe063c27083e9085a2bcc1ad81bb01ae2b7a270c591163a1d8c31f862b21a62c0c31081f922a627ac3f887fb01a21f9446d88c709c236fa118c2310a4f2cbc1df8d148463434ca7789eb01f201bc11883e9085a2bcc1ad81bb019e2b7a118c18f0b2218bc3b1863f0c561dfc07c806f08722c0c0fc82311c4a454c3ae85750aca172c3f887f701962c4459390750fca1f8443685270f2943663d7864b07ea0e02869c64b0f5e206c1c087af07d21ee453d8af3229e2cf256fc5df031e2b7c104505f837a47b2316c62d21f139ee5aa85189cb71ee43fa4e258bbe063c56f915292431d9c4904bdf97be39ec1d68e24996b18347f04bf380fa2c2a4eaccbd1cd20ac47114925942e111450a491f9382279c4da89d720be27b23f6d3590fd903e607c881b8f72293207cc0f90c961ebc17f40f98f7203e43fac7b516751fb69a38a6c8d0728548a78a088bdb453c4ed4329831e4a6c86c423183f218ac0c7915306520c9c3ae40f98f7229343d78b3d01f229ec8a78c2a81f31ee43d78b3d0ec618fc52680f929de08c44f58a230bda0d6c06783e915e606ec2fb8b2f0b5a247c58887ed21b917de0c792d121b117b6315862f085a2c0c0fc85ed165e063c10691390fea1fec3ae807910f60c9c58885750bed17b684c85ad030a44bc5884329a24643ea07cc0f90f7229343dc87af163a0ca4225c3f514450ca659e876303e6084c874835b085a2c0c22589d50bda2cba07cc7b9149a29ec07c85710f721ebc58e8b3d0ec60fa457987610c4210b42e0835b06521e52310c76307d22bcc3b08571164e2c7411d8b0303f241844708621165e514c34140f98f722934315877f0f721ebc58e89eb167a03443b183e917e62c0c216835b0e0a03e487486e509e6434c40d8471124a396a262c47f0989124e66a8cb5074e124a892c3990855448e3fa87fb10f617da732ccbd1cca12cc7344c93825e04d46494d29826634a2118c3bf046144665868aea9bbb29d43898a7e9a4f04cc6934d31a23234c40998ddca23b12d49b288388fb713ac3ed5119825a04946c2493f836e178c49f4f77823a517406185409107186c4414d099a123dda889c3df0bb1442e47989fa8a9b2c6c2a685590a9e2c2a882c141247d3dde7bf8d0b09663dda87bd10521ee442a62dc04304fd11be0e4915688db11b42378c5aa20b4414695510b9b7a04a47a64f9b8da23e6c44b51059ad604bc6bc5103802a489287bc135024e3722877cbff188e0bd45be4f9b8ee208126c0cf9b188d34d669a8d770b46360236dc6db19f235ac0998f4c8a9b2c3c2a68b24a1c70fec1d050e182864382610c30b26fd2e765ce8c20a1c30194113940e9a8b35147628cf905623d3a7fbc22729e5323e6478ff719f143162248b38a1871ac4a8e50b78cde19c49b88298a15f090c74250a58086017c06f954d014d427e2828f7a9f630b9c1704eeb9dd63ec2478c8f100b24d9260fc68b183e1b1c8d9508b81760c2c91049238bc2248a842c4172a89) (q (ReplayFast.packedGroup 6 0x8f432587bb08b2116c01990bb11221fbc1ad888f161a178c5798683037641b40ee818500de42648508a931fe2351211ecb3b06ea288c1ad80330c92192c3dd83e90d26427467389031e76205460383b505c208f2349c03306b6178ca25888f161a2bcc341906d0b320614a04909916b62a4c38282831e210b8684e8ce71e761b5c8d5881505c2175c0068c131faa19bca40827d25d11a0e6118c8c84e700cc33882730cdb1bcc9d1413f9f324b642ae813e8c9b18ac3ae45f7854a402a2dac0f9278d164e07c93c288db11b494644f388da4a3a17fc03305fd13761598c2889b31a2c99940df857a037a268c141133111161658c7e878b00cc1e2443d806610f221ac033086910de019843688731444543443380664c8a217c61b09b110b690584dc851b00cc14644158c363742209c59f1831102e1558b9e8793186c44943bf81f24f1207bc5d301ed0bf6427941483ff134c2b4927121d607fc0fe89b9004d00ce17e80f900662cd20d2c5db0bc6280a019c033034a1ecc5264387a1922cba1b3d0bb1f820d9a0d2c3f503490d9e0fc861f117208348908ade834b069417ec7b300650a2645c8ade834b00cc21781a505121e9c5834289834a00cc3d381f90c3e289c85d888f0fe6236c106912116650696019843306b610bc5818a230ece209a0c5c7a7162900ce07c818b00662cda0c5c1a50066062c59f42858ece56b2118c88d111e41d43f995a90f2d06961fa81a483f7466483041a58066289452781a51f5e29f20d2c03307d22bd42278761144a164c0d28b05085a08041ad8a4f1312262c85d888d111e41d43f987970f3617d43898e5328d62ca4598878d163d069601983e915ea289483b8a4e806706940c580f900662ce20d2c3f5034a00cc07c8a4a834b00cc2c980f9034a2884142835b181e03e483081fb11c60db4859878283f7303c0fc835b0c5603e4222906111c2238c3f990e511a242cc91982311b7e032c16786df065a09a43c141a58ec600cc07c8a2103f627a406780f907d22bc40dd85f7034907ee01981fb0b250a161f48af083f703e43b181fb034b2cb414281a516350a1631580d724a613cc46c84710ff256920fdc0f914421d8c0c7838701f228840c783e915e21d84315844f1576102c470887b0fe6234409cd593051101c637c83d317da15fc2da403387ea062c09c803300e229fc5288a27085a0d6c30e927d111e2c3444e8b20827304e4019c3f500e218740fd8033145627f414289ba806700cc216835b03f601c430e82fd2176223c3f98b0d06ce227448e89e286cf270453980cf041206140c7864c85fb0fa43414033806601c40fd861d14de285c4ef8285a9d649f20fdc07103f628ac4fe8fad07d228f20fdc07101f207ec1218593050a10b41ad90bb111e2c343f986c10c3a23446df86df05fa0b447128b6f082a104c12b91fb06ce2ecc53943678afe22743c686330b5a29c446e8a7485fb26dc1448a72850b2ecc50441fb8066396c0fd88c706b507ee0388033176629ba038c3f5031601c451381fb13de0a14216835b031601c452880cf21761fec17e888f11fe0b420fdc18b00e2289c0fd8b3305fb0a140c5807114a210b41ad90bb111e2c340d28b2083f7062c0388285144e2944216835b0b26063c30e90bb111e1fcc36088d1161a443c59081fb0f090a1603881398066062c583407187ea0fa403880cd947a48644fe4071819a10b41ad83e900e204e42f190bb111e2c341f480710b622bac0d2c3bf213104e650a842d06b61d8c2d8844f0bc224e492992ec819b01c40198a41019a277c0d28138819b01c4019818b019a04e650b85e307d204e20fdc6df051101c61fa8070827316c45724071850a00cc2c980f9049207ec1f4807113fa29244dd8a3d1f3e22443f787c507e628ba038c42d06b601c44f387fb05a101c6216835b07d21d8c30e85910bb63e7c1f0888d111e22643a587f3103e23443f18dbf0dc601fc1678409081a3e8c90081b507e603fc44d91a7119a1d8c1f0861d0c7626d447b88fb14162854067946106ce1d841e4820905fa07d40fb813911021ab4038869a83f703e4124861d142e257c4ad8aff148210e44ef81fb031e42ec173874b206e2234447889115f621a43f986c111a21fbc37c8e53041218946df81f1019611c428c85670aee2bf457c886d25561342142c3f5050a27f41f485958bc616c451e42858b2600cc142842d06b6165450f82d10fee42ea2cac42d06b60fa47cf888f161a16542dfc5db07d216c457545958c3a3e7c44788d11b7e1b7c36087f30bb60a24202c5b114290a260c78625041211c461a42858c3a285c57f8439031e42ec44787f30d82234410486251b7e13b423890b915f5033611b8c3a80670fd40c580330c3a03348fc8765074a28ac504892b03f2260485d85e3111a223c9ef884720ea23446df81878d260a12066c18b0b7e00ce5138a510bc626344c887650c3a18ec1d28981217648542d093df166622344478033030a061c46890990f0a2c8434986e1019a13943ae85950eae22ec33687bd0d4e01541f48af705122bdc1fd83f30532117c2208c1c850b11248788285080a1d6c3af946c8b7f16fc38785e32896223483a906107d228f44ed81f91302168469d8d19030a4264575470f87f627f44da81f91a760fa44928a1524de176c2f0896a8b7f) (ReplayFast.packedGroup 6 0x2abc3128b1303b311c42654187831a187c5948aaf16460fb454a83bd1eaa2fcc4ce407da176223483a886915b62b443899511082a154c5678acd00fa1ecc56c407d8e2642ec44690750ec61e542e58c85119a2b4a004c00900eb1ecc09c400980e6075c03e90bb111e1fcc44690750c3e061c32e818d12be256c58282150ec622bc3a6875103ee07d41f68a8f244626742e581b900ea1e54004870d0e2222820c3c07303ae01f485d888f11a2223483a88470bc6187c4a28ad915961d8c1f0878503f226040c341d7827201cc30f8a1311f223f4513817521e641bc07f8109021a04440a48143143a1c4c20a86191436154c50c81d7144a443423f847b004e06b41c9916a83af1d8c23b8c85143d05d651380731426285c0ba84490ece07e430f95970a4e08320baca27142e1d9c0398a13078e289423b8174821715cc0eb85d70392042a0ebc11120f2310209cca230bc601cc85d88910fde04e40d3cad723e62bca09fcadb23e62bda09cca232176223443480730c3e563c56b8b3d0cba2c0c879845520de03fc0a781110e521704593925d0c322c749cc85ad00e62b5c32e8b03031a06b470d8e0f177e0cdc9d886fd23f6381a081c20d221e07c48b1879880fb2b6c32e8b0680e701f43d3807d0f6601cc03e83b30272040c8028a390dfa075c4ed8aef15d6063c81b410380e604e403e83b32176223483a883f0c9628e437e8103080a1d842278a8d165e1e6c54d818f0b8246447da4103a00a2bca03ec13f0f5a04e40398033027e3cec16c890307221ddc10083fb04b20ecc324864b00fa0924603909d2196018c45a81b50ba223340d381032142261c87a410388d64614244871e80fb01cc09f885107662bcc0ec83f30066240c1be909d0e162a6c0dd90bb11221fbc446883f0bc641b40c281dd2132425c03e85fd05060f4458e8b110206426c59341d980e60ecc09f885115e6075e9708b2e834f192c29e84df05a104fe039864b034e092483783b3217622443f7813f15ee27bc3e283f3153d04fe039864b034e09241d990bb111a20fc09f83f309c504fe83790bb11221fbc1008af513b6076457781d707e62a2c03b8365027d076685d88910fde223483a85e3031e0764117843f2306172c46641d9836a0fcc0ec80771515069e09c958f06de01cc1f483b3217622443f7888d10d220fc2f18649133611042cc83f3281209c40dd84e3131e2a7c0d38b2103ba220c0378b150b0a48bc2648b2b092a153c8b992f31555138e2f18a8d0b622a72138c99b07d241d44a58af515ee075c3b1942915da04442b9823304e21c2c57088ab0bfa136c253959a84e308040198799087e1de427982db26ea09c424486a4888342ec446883f0bc611042028a8d0b621a4a220d0bb111e1b044468af515ee2bbc3b1818f0c4a11c485c8aeb28524344576939d15d110160dd88cd16650ece1f48a15088228941d989b51052289c3b08405143e16c422785e12306300c97644058882176c51283e908090ece414813900e623e447e84e3034e286c51283e9142a288c51388fd11f216c485f85e1143a2864088857321fa26845fb808d0765069e2cc82010c92315484c81a70d0643d4254886a89c728941f48a15143e176c51187ad0b62289a107c149049101ce09c807307d2138c10784038f662c0a199d0030665083e3d9820f0f861e9c0c285bf20ee2bca107c7b30066083c3d3840325c22bda271c07308831ecc51142cfa1a22bea107cb2f0ece42ec44786c10fe607e430f863b0b22568c31287cb019611c42718e41163901ce107807307d20b3c5828ae50bc616c43d68b06859f0b3c09c440390462bba167c2cf08062bd483b87ad167d100e85d888f11a2223483a85e30066187c3b292150b421e140c290992142100c3d684e088071b7c065864b0c7613ac272864d17ae31b412481670b0a50ba167c033059e07e485d888f11a21fcc44688470c3e18ec3b2921513021e1456f8d1915de137c27684e508820dbc326871b282a319a039cb03041e0fa40398b3a859f2bd40dd88cd166101ce0fc90bb111e2344446884702720b9c019861f0eca48543c280cb0dbe01cc1be8403059e0ed419840739846178c2d0818521320e948b583f300e5083e51283e91446285450b8441041e08f63d68a26841f1d940fc861f041d04e609c87ad04791a6e4cd88ec8d07166431989730ef2321a144d11915e904e611e87b307d20d6c14490bb111e04e43418af7167e2c3463e8b208d0742ec446883f07d21a0c57a8a8d0d270fcc54e4683a17622443f7888f0bc62c342d881d787d22bac84c85ad07e6061457481d700fa2a2a09cc2892176223c1ad8b6d05120fa40c781390b7f41b457b4139831e0d6c85d888f0fe60fa411e820901ae04e42df8b1e82730d6c0c790bb111e1fcc10480cf221e2344360888d20ea187c85a89db02722bd21b3c44f15e90a2614483e9040208f41ad861f11f223f45138a15144a1d8422787631576238447388d124a6286c9048a1f0f1a4bb48db8a1c85c30d84a904289847a1ecc17085e306b60fa41448ae5160e16c45824289a176223c3f9888d20ea187c0fc88b90512083480e84e085c30d6c30f8a17144e0a1442591dd2b1508f61f982e1047a1e9c51190052176223441f8b3d15362a3457942e1944608f41ad8367160508f659d83751446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20942e482e106b507e6582921b1595062e9178099011e009c08984db2339042e0828e5e808f2cbc56b88b71675006610a81b9003208bc0c5804703f234ec08587ad0b5a2bac4248b20821716b45674019803208540dc810b03f508be00c8047001208541fa82588317011c00c81b9045e085412c87ad0c3e062c1c4888d111e41d43f9908f030a07e469d909909c1062e574818b159909664eb89db10921eb44f7422f8372006402382150f5a08ba0fbc365186d042e3d6804680e75364a6e406da256067c04e8ccd038608dc049907900d900660048047003201cc1fa810a80db246c3b4806d12660f6c09c410b838608dc0499079187e1da4a5f89430f5a21244c7407380120064023809d22561614666823707f60fbc1fa8b410996013c8a387ad08bd00660048237008e01cc1fa810b004a070c049864907de00648a387ad034f0fec22f418b90922c5200cc0190cfa12ac7ec4073842a06e40d38009046e011c085802508d20fec0fb807303162bbc42488be8317234c12c90d115d22c4c424818a84b32bac58f88490f4e2c82039c237030a0654039897507d507de00482370216009426f857f06ba0b4421a819503ee1eb45a0823703ea117c300861103fa451c7d9945a83ef009411b81c30c9201cc0f78bb907d619f4ab641a7801208dc02381b90216085430f8ac9159a2b4497b888d20ea418406ac7ad15b5011e02381f90012070c30f81a704b227ac06a818503ee083495487f3111e194c138c557164d035612c81f913d634ec06a8d1922122c7206ac1b901aa2b5a12cc1b9042a07e430f94d70ca6223c3f987a7222a187ca6b8653111e23443f9888d108e07e41fd864b086e083412c8d3b15ae2cec06a90831a3242648508acf0b1e400c1d68ed884b3275c4ed89ed06fe1daa0d3c04703f2187c0dc958f042a09640fd87c30b5a06140d3820c83f707e430f81f71a32176c0ca81fa84b3187ca6b8653111e1fcc117949d0f8508be0fc861f08d207ec06a8d1883f72b6c0fd8ac8842b0fbc00441a78fe21fcc83a888f034e544c27041f78c3e08348348d1883730fd400441a793de41844ed406d804e40ac0364047834e1e9c0048047131e52fc424807587ea250a023c009038608dc83c83fb0c920fdc1fa83ef03722b5c0fa86010c1a18440fe804710820fac03a81f710920dfc54f85d9202a337c76a8eab055633420fbc703001107d611b8ea483af044485641b9928e253a0d3c009046e0fec0e1843707de0fdc09c81a715ea2a741fa828315b20dfc7819091073644ac03941a78eca00241f783f703f20fd456b8af306fe0ffc54d4187a4560a120bac681212904e63249351182a502203acfa7009a4af2039c1c30c9207f48b5822d073a044433c8412801304e42f1800900e601d485d88910fde47cc33d4139905201ca004c07300ea192c004824920de2b043d387ad03e2288c85d865d111e42c4582407382ea04e403a800900e6178c0c690bb11221fbc8f989db034e40dc0c341a795de2abc3d98af480e705d409c8a27142a06e403a8849142e080400489b511fa23e4325824900e622dc50f81d7206e286c319878d143a155c9dd888d20ea069c55d41d780ea002445b8a1f136a06140eb8be72775075e2af855d1432442450d41758c960024124906f00ea05d40c690bb0cba22444ef87ef24520fb454741758c960024124906f02e906e63d98a24834f10fc936929c827304e451185e300e642ec44887ef034d061e5758cfd0b5a11c40c38ae88273192c004824920de01d409c8a2280eb06e43d68074837301cc56b407580e6192c03a8ad70f66043a03ac0730012275c325824920de2b5c50987b3159642ec44787f30bc62b642d08cb300ea2b7a0c3c55f093504fe3638cef05ad040e648920e81ab065430f9069211d002606a80730012040c2f190bb11221fbc3d681a681ab04fc8798111004a41bc0a4810d02a203fc325820100e600240d791cd08b6073ca4b80d50c921eb43d3895107262b9c51181871fb225e480b41878e16061c1e482d1155e2cea0c3cb29155e2c8a09fc00901aa1eb408181398cba2c0a081c82900110356039866b001101d60c29099159d002603a8009027201cc30f818703ae08bc2f190bb111a223c448886920ea1fcc3f7813f23e62bd490d8215115e1d8c57785f301aa2bb4081942915d5040e2d68ae90e2614a206ac18d0fe647cc57a8209019622bc0fa81f70ea21d3490d8aef11a21d8c3c2894b129a25244a78201022215cc3c68aeb05120354370835b06de05b403781dd036a06e4a5c8102845f075c0398009030e080409c861f11f223f45138a15144a1d8c3b08477143e08bc50e878d1436113c2d88abb1272565c2dd88e311ce41543c290b3112a0f3c9dd84eb041108be0eb8a25144e1d8c23b8a1f001228541178a190b5a42fc50d422f944e002450a87610c3e46da0ebc0730012192c0874187830e075c2f190bb0cba22445588ae483af289c50a8849142d061e5098adb159241dc565407d893e210c8ce4009839e04e4039864903ae0024879906f01fe05440888149029e01f43d990bb111e1fcc4468869030e2cfc5958aaf115e2ccc2f983ed26062a7c1de8f551629061e85d888f0d821fcc44688690c3e061c20a87130c32154c11782d11fb2125429885f3115e2c7c6428b12845f) (ReplayFast.packedGroup 6 0x8c00881f502761e4c004806d11d61f3c619809d129625c485f8c8512d9008e00881f503ae076401185ad1639008ea89855d01a205044474011804624ec01187b300ea00447cf888d20ea176c00481b915ae065445e83ef0bea42d45794075804601d413240238f2601b4011897480eb07d409d82010012137c1688f9f111a41d401187710c6e482c03a92b50e16044ca5f8761201101d626f82d100461ecc30f801102162c9a011c5db0f26002403689890ec6235403a401183ea1e4c00480930022008c475912b07ea06c20fac13b0402192430f81f503fe07dc10a881b0ca6223c43182590ee218d45ab84cd050a034427784710b5e061481b428583ee096409d81ff042a09963d98b1c84b31e4c09d81f503fe07dc10a806d0463320c4b642158b3200243c984d3276201b44b389890bc208520fbc1f70f6608c2105c19521a107de0fa800904162c4430f8469228222643f183f5165e2c7486881f7032a0fdc542420b827607d40ff82310ee2048c100863709a643ac2e7820b115a2f8c37a85670862532c8838542841707d40ff813b001208c431b920b0ee2080487585cf0b3e096430f84690386082c2a490f323561c2c21f92410ec22bca105c0ff0dfa082a12cc4d30c6e192c2a5855f2a02150c4b388ad0dea4ac4025913c846311a43c9800900da262410ac5b1297d082e30f835b12b227c20ffc1f504161ecc0fa812300e6192c2c681ff130604ec100820b0ee219245ab861f0ca6223c01287930012070c39485c11d324bfc3e18471030a013c0cf81e72362347c10a810b162d085626b84fd004e34c40338fd883ff00241f7846903ea048c039813b0012070c30f821501fe1f848d58761087e07fa10ac5c10c3e194c4469527164d082e30f879300da042c4b841f582761e4c00481d703ea30cc47581fb8f6601b20fac1f50f66075a0fac13b0f260024036897112ce23ac4c48553092e5654ac88763087e03fc8c541d7827600240eb8c3313d5075e4c181d703b218d409d80090b324bfc3e181f5009e067c21689ea83eb075c00481a303b2009409d82010f86067c0fc89ea83b31e4c4c1806c83af1e4c4c1809282831f0c97f818508e246ea09dc01912ba1e4c201806c812701b40eb813b0125044e24f86370ac63ee487581150226167c0138099098904ee0048c330275024e036813b03ea009403681d7001206e41f79595028210fc049818503f607643d98af3217e2c720ecc5db00120fbc04e806d0c3e15e438989530ec21e6c47086c103b2169a0fdc7b3164d07d60eb81b90c3e07d45618ae303f627844f2811b236e43cc2b241fb80da075c00483ef2b22565407f843f012607ec234861f13a22bb43b087b303ff4e642e0924083f71ecc58841f5804a002430f814113ca27841f78565236d05060e1823707ee5644aca8e7907d607bc2038417001e052c0a086bc83af00240dc806d0032070c4b089df15fe2b2c11b83ef032a07d457286010c1a184c0fe83eb03623ecc0fd81d703fe0b3c57c41fb8c222bf40fd8af92b0e42fc57d41fba1a22bec86f8b0283f3070c11b87cc82771ecc4f540938012279c3e7825880db06e4ac7801900da024c5838993167e2b6c10088b71666320c590878d1656187c2ab81050ca6223444c88690fc607e458a85ad02762c820fcc61f0aae194c4468869111e04142cc8019160e08043248e9726062c842f984cd0c66099209dc0d1027601bc217409380da06e4ac780090c3e024c10081f903f6082c1f7821506ce2bd44c587610f1a08c458f421580120fbc10081c3042a1e3495482850bc216c46418aea850b187c5748b090ec2113c118d51301a208c2117c5e10b610856235894f0b6217849ce8968841700241688b312a26223483a83ef23fa2bba0fdc61f0bb63e7c446888f20ea1fcc36081fb15b206543f485a706b611c410a836715ea1d843cb85f521da082c5e68b1e83f7176c00488b70b6221620fcc06d0372563c004861f03f20fbc0fd810b165107ee30f81fb02161d8c01280090c3e2bb422785b1157624e42f088e70f0a2c2c44a86df2a26064c58b41fb82162c8a0fcc61f02162b4445b8b28812701b40dc80090032070c30f8b05159622dc0858aff15fa085457285b10bc24aa457c406d8372563c00480190386187c34d8093160e2cfc4f78adb046e0fdc1f795912b2a30cc0368a9f02722bdc07f843f16562ccc141819508ee1d4c2f890290b524c0c43f8b15107a02741d88f5504ba521a049c69b0372563c00480190386024c0fc822f040230cc4f689e70f1a278c1f789db0ec2113c8c188e7112a07ec95489e083f7156494f41f9803200242ed81f91866275c90d89ec81271a6c0dc958f0012006430f81fb045e0a1411b89ed13ca279c3b187130482278c1f789db0ec2024a142c1fb0012187c827906f087e096403689ed13ca276c3b1934b0ec2278c049d1b70b5a2782036c3f704021f240e19079275e413c03680931f4a242c01381eb029645ac20384170d79096657782d1217e2c8a117c69b13be2bfc1f78c6483f700240fd823713ae22dc4f641fb8032176c0fc80090386413c9d7906f087e03fc11789ed16522bd41fb8713217e1d8454e879b163e07ec472422f8012070c9d780ff209e10fc83785db0ec6486c4eb8ad115920fdc3899305217e2a144728acf03f7)) (q (ReplayFast.packedGroup 6 0x3ee17380fa85c70b9c171432d865a0d6a34dc6fb06b509b6136835a8d271bcc1ad468785ce1c0221ec2e708790dae1b5835a81cb03941ad40eb81d60d6a16cc2d906b51a0e51b835a8cfb1ed459a41db966a1fd4597867d0efe2cf4526815303b6190c51141db949a063c2ef83e915e606ec34187eb03b51a0e1f48bcb15e519f65978571167a1d8c33e8ad7042e419c511467d967a29546154583839e457a2b8c9eb0cda288c59a8b3d149a0e043fa8a4d07d22bcc8a78a7b0ae253bc58e4571949a453c53d8571164e08ec3b1819f1cfa47f454d8b1111c2514c2c1809f0d822cbc7b384ca8cdb0fd410b40ef81de0d6a201d1fd15e5085e10b864b0f6a1ebc0a98a4c842f190c59a82170f4e29340f983ef15e6435c1f78af3149a2cd459d8ad703e6207459785990c3a06bc2f08b11080627ac43c8d3b164e2c742d981e12211100e2f08b110b722b5c0de81f3103a2cbc0528053163a19b459393db080519b68c888011535085e32187bb166a2b5c10b87c3149a477c5974217966a06145269483042d190e526864314f619360048b348c874364526463f9eba38341d68ec8856f154415b85c713ed18eeab880268c33190c05d8078894b12942a345f396ce243469a82eb1c0a168c79745e99f023b6417b8f4c81db1dd49714013802603b2156c0130559179e0098e788bab004c51445c180264ac20c5c0130315050600981408127004c04944438026110a2dfc013205d16ee009886a8b5f004c7004499802612620c9c013032516a60098c868b4f004c37745a180262d522cdc01320f9164600993748acb004c9404563802646122adc0130ba9153600990c68a93004ca60453d80261e320e8c01303a114ce00991c08a4f004c97a44ef8026407a272c013228d138e009871e89c3004c3b644cd802643d2262c013214d126e009877a892b004c464448980263f4223cc0130d0d009e009802688ef004c2bf86330b32523212cc01304b111ae76d8d8b1e9d11a60098e7a889f4cf43a0443588ba10d2220c0f90f161eea21ac9371a9110be3d28533276910b667b8330841703e42168a99152e082c548442d81f22a6416891df14c1104e04a8872880b0c5c7f842a3805e0a8c478432b8656442c2a8855716950cae5a788f30aba2d22052c0a5080a23e42f1832b1312250c487800908f224a2202c32b13120294a5f8983121e1eb4004898f229e24a2201c10712790ffe37b835a86570ffc4a580a5065625d420187a7131d100e48785db001248b4494432b921e0294004892907fe252c3d3832b0c7e263a1ffc943014a0fbc47c85e3121e149c004861f211a24a2195d4b50f850296052897a836f0fb41bc40a58f5e029207ac73d06610296487897b0f6a054a042c25704a6500c924835a80f30cac75c835a804b17fc939401b8026095c90f4013930e1ee400989651336006c01285e712fe24b44888453036e2ecc03c4025802625944c9897f11fa006c012801312ca266c3228def125a24444a78453176606f403cc98b1246258c4b7401b802626b44b44013810a23b42018987082625a42af840500f2192c1ff8013003602940128247198a159c07a4413804a11ac9ce440591fa0ffe1ff80250c8a37bc4c594a31222253c4bf8009125a07cc85589ab13250ffe3da846b25fe00943228def12fe1014496894f12ee0ffc3d48986880b1ed44bf8403801224421ffd21113250cbe5af832f06b50fae7618ecf075637fa1f0c1c30bb10f262f083c886270c4c89342e980fe3a1472782e91cc10cc619892d506b50f4626a90130a290f3e9a78a6e879318749ec4219a9c63eac10c43c3897a176207bc0f7017e019c08b43bd92f6002448743b380d6444a1d8d06f07410e766ec8d1b0dd23352039c0730a990e26004838086ff29442298a2a86df1d8c1204367818247ec7e9861481db166431980ed289d0d760be83c285b7178c2f089fe85130b6c4f989fa820304040828a2c836706cc14442e18bd2261216dc9f5168e156c5a542d78f8e0b92167c09127dd0ab63bd901f004e10941cc82da8367113c0d9428993ba11344e24285866a363a132c11f08a63eeca4542598eee407c213423189a6506210ac67104da19b20ffca3514ba296c51f819f140907ee30886010a2e0c9428a413b93aa04ec65b82b31c5d07e60bf839e83ef187c4ce41f58a0629a20ecc11d1dc1075e024827e83730a5c14a8679002e0e7a0d9c453137d067e546844f108a2aea0cacc172a79050604b808d03a2009c1c983e28277275415782ad198d044e399931d26264cf2049d49127cd01d628a92350a2d01b689f8af2808f0be47a64023a3ce42ea00cc0170b3500460198b7a8013004400487ad131e07ea004c0190046048c00481c30c92192c023806d180e42747ec90170b5a320c58e4047801201b43d383f5008d01b60088b3c8033004400c8b070f5a0064581402380220064004802300ea080403692ff0f8606cc3d3804f033e263c0fc89ee80db002400c801100ea01b43d6956b13d501d63928b068047004401187a70f662cf2011c0090032008c036956b13ce27b445b807480db00444c7806c80eb0fd44eb402383862c1457f89df086e08dc1f783f507ee04e45728acb151e1d4c1418f148023008c3d980750046004400481f50f2601b4118910903d6321203ac0230f66) (q (ReplayFast.packedGroup 6 0x9f4879959107a208ec066427d8afe003c0fe827d04a61eb411a843d0e1a208433483d288070ce479a43d389e63cb47a48fe31f910f46237816f02e24ebc02e85a084fb003c21e81fd10a61be4397946904df1da41f986f6819b292c0668a5083fb15fc007823503fa09f413742db949629445278a4714860b6c3b185530ca909f6007857f0e82144c27f851100ea10f45ce426f859205b211ac049008605b20fec5170e8101c604f9000801f042400785ff0c0218bc31b80710dc6144c0ef81fd044e053c21e84270be610f427d41fd80e2003c289857f03fa0dc4164817283fb003c03885130dc61a842bf881521a901c6007863300e218dc21e81fd0286053ca34832f20021c1ca6441fd80e2003c319857f03fa143c37b900106e2517a0fec57f001e18dc038843d0a3205143a087070795043e0048b3680e3003c31986370c5e18042ff8109021a094ca43876d01de01443519001004e01c413494c90e4a08dc11381ad22d607f41f68389021e294452789fd0bba29220fec2530e321c542b8839929ce0cba038c109021a094c3b68051004e11dc7d3400f8c9208d4201800f0b3e072428b81fd290e1dcc3b680ef0c1e13547d38033065e539c0088917044e01c41e183d283fb08d4201800f0a2e07f42cf81110afe094c32486f704fa14641e8866f028605143a0826f09c9145e350827d0dc5100e084810d0afe094c01385a100a2146439d857f046a094c08685a10212009c02880430eda14640ef87010066100c308817304761eb428b4571886e0c24892426f8f461cb211ac23506e20444084857f0e821eb413785710e5a19bc357862d0c1219f43b4875f0a3119f6129826b0b7518b62bf87730ed214522b8c109021a1b54369857084df0444084810d04a61924019826904de1c1c013832f0b3e07f47e587f50e59145e0a182270a2e183c21384fb8c5a00245808b39089213ea316c82109f517ce39787a489f73d246ba82eb1e5908d60868253046a042437186eb1f6215fc1b886f50c5a15c427f84fb212617ca316c25302121b8c3758fb106e21bd428986330a1a17ce21e862d004e013413785f30f5a0e24524462d8dc61a840078477050115c63248d430807094c01385a10c5908d62bf83710dc61a84129867d050208d404f924f0a2205b408484aa846b1b8c350857f0cfa0a041f8860f06e2094c32482350bae158c073810902da3f1c4cf84030e5e1ad2201c6e30d42184c30785ff0dd6094c2a68d04846b1b8c350860f0dea08d4201872f15c108d62bf867d0c26183c30585ff0c9219e42b880e70212032411a84190f4218a233ec60f0bfe0124316c0510a2d15c612982810957009c23bc3c1076a45aa201c4ab27b90e1e34784b30815076e83f86ac837705bc9b3816c802718cc97d857309a649c497e8645093611dc009947c81a303441c08a4c8343034452681bb0342054a0ddc67d0343034456b8a4d0342288c0c6861f0012178c8468a7a8343085c068ca4d167a034453d81a10cfa07cc1f48af31f5a11448b683871445068652680d114f607cc59e81a111ce2014ac7958d0ae1068659e8b3b0ec6034453d8b3d20e230aa068ca4d167a002459a857103b6345431687b5030a288c59d83e915e606ec0688b111cd62f2c3f540d1949a260c3da8b3b1d6611c468a81a1009e06142d68b1d01a2100c4708863237656842a58b27093e17042368fda88070fa420142e785ce2dc2216c2e7085920fe17390208c9f0b9c969436785ce0d9a1adc64f06b5099e1738266907b53a41ad42ad855a0d6a10ac21506b507ee0fd835a906b49441ad45d58baa0d6a3b9c77306b507d60fa835a8127024c1ad433386660d6a414c2e723ad09ce139835a80e301c41ad482785ce5202412c2e72079208e17390c2903f0b9c85b481b85ce3e6a40ac2e726d92036173937c8ff70b9c81247f985ce230227cc2e709f11fde17391b88feb0b9c7e747f197da0d6a1e9c3d306b51fa67d4835a8b4f169c1ad41df85ce077a3f1c2e71f851f861738aa4803f0b9c00f47cd95060d6a3e5c2e7174917262e4835a8f930b9c41a47c785ce4882102c2e704091f1617389128f7b0b9c56247a985ce24c23cbc2e710191e3617389548f0b0b9c48347839e720d6a2c8c59106b51dee5a9835a8ef30b9ca7e476da1720d6a3b5c2e719fd034e17380d2832f0b9c0cb476985ce44423afc2e723e91d76173924c8eb70b9c5f2475785ce54523a8c2e723f51d3649a835a8e970b9c91b473da9be0d6a392d45706b51c7ea0f835a8e370b9c9f5471185ce225a387c2e727d11c3617392cc8e0f0b9c8d3470585ce474a381c2e725891c0617392b88dfb0b9c9db46fb85ce226a37cc2e710291bde1738ff08de70b9c7f446ef85ce222216fc2e705bd1bb61738fd286470c8c1ad4325864a0d6a18cc31906b509ae135835a85030b9c140431d863a0d6a18ac31506b50c9e193835a86430c841ad443188620d6a185c30b06b50c3e187835a862f0c5c1ad431b86360d6a18fc31f06b503c6078835a86230c441ad430d861a0d6a184c30906b50c06180835a860f0c1c1ad4305860a0d6a181c30306b503a6074835a84d309a41ad427d85ce09f213cc2e704f10dce173837286eb0b9c1ba42dd85ce0b72374c6ed06b50db61b6835a8dc71be41ad46e185ce1c12356c2e70e0d) (ReplayFast.packedGroup 6 0x40c19d872f1f210fae0818311063a3d0c795833b0e5e3db21e7c4af0d1e2de21d3ca5113fa293c2ca8a4a86df29445278a4514960dbc523439982060ffc21b42db825e04a464c41a5825a069212dcd2d026e34a2119c0f9048a228c98d8d9a83c72ae43408720839706d418e832304b603e411983f70396078c12283d283c700cc08187ad07123faa0e5c033014a040c11987ad036a0c8c1fb83ef063a096c2f3839908c60ec40e58a5f07a607b40f1888b16ba1952119c033014a040c1ff843707620e9c10087ad0c9206d419186930dd20c4436f80f907a6092439c8389046610ac2ff860b0c1e152416d8583094224cc1fc42db81f20b6a119c033071203e4124810307fe10dc36f84550eb20fe41198469013e0b6a1d8c6930b22126c3a443a7864606d407c824307a50e663d681b508c2072c9a183ce84b70fac12d8e090752384212dc3a71755072e2998512820700cc07c81cb0c920e6412d878b088210dc8a1956b07de42742038c07294e040c29f95628733072c188878b086e2b74220425b83961924311831106460c9c18e8033014a06d407c878b088210dc0d7909d08b20804207825b0cf216749fa93b5072a0e6427b92f90b460fe431f82cd0aca092472a83371d15096e32481b5006603e41d88621049208940a881110c7e461c35785d904b60012207c78b086e072c2208459213a0c8c18e803301f2103c1d882490c42052408891870d620b344458a9a881f152c0e5878b086e08042208459006606bc324831106460c9c18e80a501f219e42ce93f5276a0e541cc827725f23f142d183f9059a1594a7f43d18fb23e4a1d8c03308ce49b41d8839e83730f5c0dc41cb8066085c0e5420b81f253fa0e9c1b5041628ba0e5c1cb006611040d786470f1610dc3118323036a03e412183d3080e103ca5383d10bae05fc1cf81d327ea4ed403184f720a50f4e5ef866887a300cc0e583f901f2090c22081af0c8e1e2c21b862306460c9c18e81b5080e529c3d285d90d961abc39385b30a6a14fc29c84a70376507416691cf2142064448f95011bed072e0198441035e191c3c584370c460c4419181b501f20fbc1f684570486072c1e9840f07a21e2c21b844128761b2c4848033035e191c31180a501f2176460885a70e4e11e429c869f11de18521e9c1b507c60f4caaf41cb81f2090c0da803307b2072c2158601253a0644334cde71bf9188e1888323064e0c7401980f90c4619a40d687750cd6090c3c58441086e191c0d7943b08ae1b2c33e83d902f23174215467d87da1664aaf8fd918221c9c95485350a7e4b8c0b88ed11116271a335c623006619a40d6859901f219240e7878b088210dc84e906f21e61b2c60892bb049119a61f786228cab147c4624623830a0c8c18e862303d607a43c58441086e450c1fb813b0c5b13545178a610ffa2a2a311c78b006606b42cc83f90eea0c44191831d014a06d407c84370c4611043238add0486491c6919291059a010427789af0f461a02311c1ad28024a6431993f48b47409c14e40e1806e327c2d1885b0fba03842f9c2d1165914d6322853489ef141c27b41818066103c0c0839a8bbb03e42b845a1875a37da2bdc3db07f115c60f482428a6714cc77383ab1da514ce1d683a71ed1144e70a8e030752387227fc4ff075235cc7b585f71e0913fe6c38f8f0bee3c7227dce2d1cea0ea474d44f38c16529c215427189e609c4a7f44f3966a15744f54271966a09c495a8b1c84e309c44f544e59652291c5958a75229e2bb226ac0f9153112ae0da91df05a111de07c8b3527b62c72234c31d064e05b2200ce331c56363465b88751c590f4e5e18bad074e2f4a1e8cbc306b72eb41d68bee86531ecc15ac7a7034109f607c8242846b404c34f86ac83ff07fc3d3843c83ff10f40fec7b3034106d601980f9036a2b520eec62320a907362c2945e83931ecc0fe41b5839a00cc0ee803315b6072400481b503fb2ecc56c41dd8f662b5a0e6c0330cd507260198a3a836b00cc53541a5954234b40928d6e830f1a8441f40cd89523f62045c00f034101c633b84d50a65003e12986490afe003c06694870dc61db4077823502da061c038808b013e158c78d900106b60e2c7ec4187801e15fc066948701de05b43f882370eda08d41298649030e3fbc80080a90ac6063e0308fd8830f033437180ef290e1db47d38033065e1ecc007857f02da01bc3f88237047611ec25e8783030e0b6473985fb0c2e1eb4385864904f60fa48af81b5031e00240878b01065228820c7c97d03fe06948a0888d112241d43f7840103ba281a0c3c00f0afe0334a4380ef02da023411a82530955039e51e8a5113fa28ec7d08a40819b1ecc2bf80cd06e21bdc07381872296265c8214187819a0dc437b873b28d1039e06683710dee15fc12981cd03921cec23440cd83fa09f4385857f001e1eb41298649087a03340048b39166e1d8c3158187040243ccac88af114421d843ca88e10fe61b044688dbf0dbe067c54c807101ce2cb40c78625056a0822073c599002618cc7e58fb10e5a1ac442940718afe094c00a801d01ce39cc234816d0c6601c213ec23b0af5061e06680090afe003c21e81fd0f5a1c3413e870d0012214c35887c102e205b411d80cb16722c040c3923284fb2cdc429823b0d621f040b840cd949e15fc129800f0f5a)))) (q (q (ReplayFast.packedGroup 6 0xb6c654425b84d612e20d2c1a504b50c8e6878cf905ee334a18ece6106ee3502188c6a10e810a4e060874b0df90a460048a2e84a302dc0328026846713bc214420d841a2a8413a420d9542324a0f2c2c90fc1078e5788009147907864f481d9801226ea0e9c77902d906ce10b8a228337047c446880310de4fb42db9172827307cc30f90570369040e8a781b51f3a1ffc3f990e5219a04e43b081f3223e06140cd818d144a0fdc4008102833710c43e18afe827307cc07c820d093a18ac5808431166d040e5178a9d14c22a2c8a78a9e80e737ac6fc8dfb1a661a2c05988df027e37d426f8f94807706d4511818d1499001e01d80730272001c08183ff06220c8c193831d006603e421b94430e5e0fdc12183ed03360b0c0e981b31dc1074e18e8323000e01cc019810302720ffc21b944301f20fdc01d8243064e0c441f6819b05861cbc39c829f0dc607340f141b3941a047426d86652205066e166871f03660a7433c86b3073e05fc6c4819a83670194035806903373b440d98bdc807704e400381030dc60ffc18883270dbe10dca21803a80e704e400381030dc60ffc18883270dbe0e64a21803b00e503de01983f8807700cc1c480f914a2293c5258a450c3a1d8c6df88cf11b241d4a14889523fa291c51e92f9072600eca8989ba80e70c741918033000e06e408183ff073204e4a21813b111601bc07b88f500e61b8c0da80f9033629fc5908b3914a207cc2ac92c1162a0274513419b82060ffc1cc813928861b8c36f80f903360dfc5278a4b148a24e440b419b863a0c8c01980070372040c1ff83990272510c09d888b17ea03dc47a80730dc6054c01980a5036a066c5398a7d0ab2153c45b8a7114ea29dc04e809727aa127c1fc81d11fb1066e2f281b508a6232c5d98b1f144a15640f681eb22762c4a09dca2f09aa2a745308bb3153d03de39c810280e7040c39c8033000e06e41cc80f9048a040c18e80a500e60fe41ca83d90b2203dc2cc8e710e5e076207bc10301f2091400384110dc60ffc18e86390e5e1ad407b8ee080e7001c019807307de529a039c033020604e41cc9443000e06e407c82450dc61ba41918327063a01cc0e981e50b6604ec0cd811d098612843968ee0827707ac09d85f9212d074e835888b03c104ee0f581e507864282039c03302061a4c00381b901f21b8c191831d0276074c14885fd04a208cc03988f48523424c85e909684a31cbc2a241d38066001c0dc839902061a4c3718323063a029408e93c9091e4284849818503d617f444592fd0c5a0e542c8413b8e5e03e412281d307de04ec0ca8e19141a3b82127c7470ef9072e15487de82ef12b40544139800e101c1cc4037895e00dc347824e800f05dc09c83110646001c0e586490c8e1814303932f08564cac6024007800e05dc09c810306220c8c01980a50b3a00142c886b10cc1093e27484228397040c3d6800702ee04e40e581030d261b8c1888323064e00cc39c872f08ce557c14f83f707da0a4414e92910d4e1acc92384c9071242f41498251049e3af419d8eec84a335746ad8d591aaa354434687450d921194128885c849f0f3c75d833b1dd1001e0bb813902060c441918327063a2fe45fd8d531d6e3b0c12787390e5e3b247658ecd0d521b24767868d0e8a119caaf8ccf053e12d4099885d0d72001c45487d51f790a4e75f833b1ddd098e26287a482ef040c397813906220c8c18e817704c63ad419a8ec084c70d0419d8ea682ef3adc754834d1d9904e619183eb063a05dc09c82cd01f2098c289888b15321a4408186e3064e06d439c872f09fe0a4c1d886b90d7e33ac35584b519d10ec61888327114a202c41c8ca10676325a149c9b3081e569a0f0c9c7023a3b4209cc3b108d204e41f78294827311a40e583b103d207840bb826307d6040c193831d00660294032806b1da204e414993dd0e92164209cc103063a0a5c09c87ad0d4e118c0d989c7201e0abc67d446987ee0ec60bb83eb0396040c1938033036a0ec4148829f0d220fb414e86a7201e1ae4452880b261a11a2148c0a500d601a48ac82910b221d243028fd88763072c0198775006615ec0bb83eb06220c7499e82990d4e403c671417784c6072c02081eb02ee072c0f5804104c60fac1888327036a144c29983a9076215242b283351ac5159635582af0d2226cc19f8813109a1aec25683412392370a2a4cf0906763bc2299c3eb0a26072c131810306220c9c39785331dea0cec7904533855e07ac02086910a664c3419a8d688a671aac409884d067e1aec25691c906823792289c311063a06d41d8851307523ca47b1834d1e01144e77b8f45069a3c8a131c3eb03960c8c18e81b50a26098c15882a50a661d3c2a484671e020ea477b454998a60ea46224533853e222c5b28b632abd0ec6397810284c7144c0e58323063a06d4131853302060ffc1888033086e2b741c48a2e84c7144c1f586910396040c34986e307fe0c44193831d0066029421b83b10d4e403c35c88a504c6202c9868c988a671774691451382060fac15783ff086e048c3488033014a0ec435386b9109a20bc1b442638586027c85e826288d3328c1d48c9a88cf0b0caaf44419c9a0ea472e440f826a15644e442638d2222944058263261a103c6b083351acd103e131930d1ad90fae0da83eb07520c747b083111e82) (ReplayFast.packedGroup 6 0x293c3b1907111c642cc3b090ff07ee28ba06bca4f14a21d8c07c8a4b087a10dc01980d72b2a30cc1fb85c9087e291c9a58a4481af0fbc07c81e303c210dc1008a511496293c01980a5036a47f447088e711a2225406b8a4914a2293c30e810b2a26291c29e8a448b4f4314580459b81361f822b0cbf107522f52126c2cb06e5016602c87d104990b86a7885eb05c115264fe80091441000e34a84ed0dce3fcc001420d82da083407045318066085a273c7e71f61096e075825a8907035456b4451880e2842062c0c51fcd10c673f8e8719823a0c73084dd1b290f060e883e28773334c68183a91a25020e0178083262909c6129825700f103864f587ad07720dec4e0886513d226ec30f89ef13b60384a788c3113da1c2c3d9827087730fbc4dd837b138221944f489ef1f5e26d210cc45304310dee43281e086b751143a043258086318217fc7710eb50bf639f873b1ff50bc6845904085230aac70f425185e23e22118c249047d07f61488a9880ff01fc4f741e594fe035c53b41dd82461d720ecc0bb01f502c667c8d6b1ea23d3c6de80b11e9506c609c8468833b21bc29841398dae1b2c03c40d78ea6077203fc07f01ae06740d880f9049241bc4e089b5027226ea0d8c1b103b201fa0d8c9c1033a01fc4da8fad13b5067603f81b5137600240ce83ef1382276c4f691df08a2279c8908918833b0fbc03f89bb01c300242f689c081af10dc3c981fc80ff03e43c982ff137900b615c8378805300b45c08b8509ce2e0a002c005058a01fa002c0290362038400286f705920dec06b400581c200cc01480510b325054304859f0bf6067441e8c470616001419c8b9904a2120a0cec02901c200cc1348599282a067407781e4833b03840d880d681c306c4014819d0b32505430485fb0ed23e9c16480e106f620f41188b2f15ae1d4c5c38b75026227aa118c59d0b3e2ed46288c47036a0eacae48c42836300a402885990b3e0f040d8407f80521bdc2cc94150c12173c2fd82fd080a01fa0cec029046200cc7d382bb046200cc0148fa707ee0674118802900661da418480050642001c3048599282a17ec43880f904920cd45e3419d8b3e16641188033005201443b483250362167421883a1062a06740da432580521664a0a823100661da419086090bf60c92118c0290b3250542e782310ed21bdc1f882c901c213245ec8575049108c601486a30b325054129860d0c1618242e785d10bf61a0c1ad84c105923e9c1da83b90ac21ee441e87730fd23f348458c3d0b3608c41168429167e11842a483e90fda2e6a2b0c0290b325054305868316750ee62cc94150c12173c2fd82fd062e146a1adc0290b32505430485fb06f60c9641e8b3a83cb3f7c62340e18b9e15e4a11407f90e220f41bc402981c20f040f2802900fe173c18b84c702ae56fa0f2c0e103ca00cc62341e58052079400280e10066094c2e7833917323f3426341e580fe4b22014c5cf098e03840148bb101af00cc6c0402981c201fc01980d704d216640f28b1906b62e14014802d064a313a1adc65b16f907960f280e0864b05947ee41e5806631e206bc60b0bf61e4406b8c790b322c6452c86e518e5035e2cc8c791632035c5be40e186b60794129832506b6010c2e784c307720c242d38005000e03e4145856103da03e400380e08b4f1834304859f011a053406480268ac3092407043b986b60ee404e808f0ac22f621dcc5cf06b6130c5ec816323a10d6e2e784c681c32ddc5f58be109da0382192c5cf064a0c5c38184c6864b173c26385cf0986056403f95bf064250f400282531f9a311c1908339173101fe2e7835b0af215d419283b90b4e193c26380a1049201fa2d3c3b9064a18242e785fb0a3a1c6c02184c68b0700145be82eb188d0c961dc828b0c1217ec192851d0b060c34002835b0aea137c070c59916ee2f845f78bad016603821dcc35b0aea15e42e783f50772131a2c1c35b0af215d42bb8475848a10ee59a800914990c9626f84ad04a6167c2ea8583011e0c2c0028321064a31cc63486950b4e22c421d847500622da22d3c6c70dcd16569de83c12a81160e190835b0aea15e41248bd88773092412980430772160c84583171f9a00145e783391715160e30485fb0a3a001c5ec43b98c1217ec03f851d07722f621adc5cf098501fe1ad807f247600cc5ec435b97862f640da919306b501fe845807f17d515966a78d37075234fa1e2c3c51c2603522a4ca8113f2270a010cfa30042158a2a2cb59014514ce80c8dcc8a271d4420c80fc81eb03d4abf42dd8da21a8435640fd8ea21d5c07e82dc89ff048c07941c98a1656fa06ac0d503921ee456a44d58e162dfa0e4ca3b0012072453544b981763ec224ec9950d9e01e224cc1232b7d034632580d0841f43cc107906e81a31ee406840718ce201c210ac36d042901f6322807c88d34b9c03c438780620e1a0e6c3710399119e04e9474864f1d1c193425184aa0942232c049064a144407d442384aa1262208c0c10ff1103e14790a48433041c389821887ff19bc338872d06210fae2ff8bae87b31bdc28b85188787012402186da8763492439d833082a70e940a943998eda40043a643959f4e193c380851886ef18f446b4327883e18a217bcbff18e60bdc62342db913e399c6cd812b198900667db801916fd08360d28275041a)) (q (ReplayFast.packedGroup 6 0xc242068d22816703e412181b5066a0cf47288309081a352203fc01301ee00cc020802906521eb403f811704fa0504059846107aa0f74204813b029e04fc73483351cad053e0da80331c722f1c7218e491c760abc2ec82b30756387c65c8de906423e9c0218b590a8a471c25f87e7273a4ea20a0c0330276050471c8e43055e0cdc70f83091c6d050609f833d1cd104fe15482a5179e306c711804316b215148e38fa704fe4e742c283fe81673a3471f80b31cc5045e07c824317a22fa45e480b3855204ea03fc033002603dc01481b50af60f7c0dc807f2abe174c302860704fa2f745f88bd526560ea42158309178901fe07c8243036a00cc5f78bd307560ea45d6828b178501060ff807f0bf217ec02080b306da557a059c04101660afc1bc40b380fe07fc02085fb0bf20dacaaf40418082004c014827d03fe0c0c0038e591c8a0d34751814f06923a3a020c11703fe0c54181831b0052004c19480f9086e090c1fd814100820b2c7108e2f0d1604fc39f8e2d016634da0a0c02901f2004c1218329086e01fc2fc81ff062a0c0c18d81b50066521c1b5814b0f762e4c0a080ed07a603dc2038d1702fd050601980a501ee115c0a04041865210dc1fd802901f2004c121811700fe17ec2fc81ff062a0c0c18d81b5059604fc39f87ad0a8a04ec02081e5156904fe00981b701ed045e03f85fd03fe0c54181831b0052004c1948033027e09f421b87e7035a1dd41fd86330b56045c0c087350e7e521c14d84cb08020ddc34b8cc5192a02cc65d418180fe04fc009802904fa00cc3f38775035a18cc2d5811703fe0c5400386a5065210dc07c81850c2e1804181831b014a06d43dd8b3501ee242422b943b09c626bc1bc812106fa048c0b584770b12194c256888f10760ebc53182a31b1e0a8c71b834f1c7d045e07c802903fe0c6c1b6836b022e082c3288d9b1a8e331409280e0827f0ca421b801303fe0c54014818101f2091c0da83d3060600cc20381a307f20db409f420b81f2152c105906b0655068e00980f90052060412381b503fe0c541e9840707f601fc2ff830306360ca40db87350e7e0db4a3381a30276079466c8e21069a387a0c0c1ff060600a4009832901f2521c1b587bb086e090c07b8457027f00ec09f40d78bf617e42ec863305aa14d425d838a80ff00a400980f9048603e419481ff00fe521c3dd801306d603dc18a830301ae0602107c64707c62e5caaf91590c164cf43d24181836a00cc1e9909703720f540bfc1b5032204fe5328df281af10dc323803308ae2eec0d6407f83fe0c54181831b0052004c19481b5006603e4123817f0e7e0db43d6813f07a613ec03f81ad0eea40d406b413f8066001c0da81b9086e04ec94c83fb156a06b40c081e51c4234dc09f8e2e83cb097c0f080b31a660eb46a741e19cba0eb46f541819d3a352c71885f71c8905fe009803302fe06040f0817f002600a40ff80f9048e0c5418d81b500660de416580e1035a035cabd84fa83c307840bf832901f21eec0098029048e07fc18a831b000e06d426981e50a3a013c10780330eee16f4a9990ea83c305fc07c80130052091c0ff8315036a07940f0858f051213ea0f0c01303fe03e40bf83150052091c0f08033035a20440bc92a8841f0de41f6843483cb00cc0c041e1836a00cc07c832b0b1613ec0c0c17d102105fe1bc801301f200a41238329036a07fc18a83d30f76191c18d800700660b2c1f694a7030210dc0d7840708a218540bf839f276a10bc89e906b0512068e74d85a11c5905fe323801d02fe068c87594da827f1a2c059c0b309d604fa0d1c7770c8e167c0bf86152b1214e42ec414f865203e43d187350f75035e2b28133197e32dc1d48cca8053035c3d68013065200cc07c8389074e0ca407c8033071210f400384370402035c3248013014a073c1f6820f20de11548798249034605440a78109021a1d0499e83e3081a0e4c196802701163e9c192835b005228045188cdb14a502a62d684850151068e0a180e501d616ba0c9c329086d035e52680f90c99004e0198217002600cc06b87ad0711040e30684f280270fbc19480d7087a001c21b8033014a03e400980e103c21eec1c081e509ca19140818193190616640d18a7282071914019838101c210f40038437014a06d40f991df045e34ec68c8599096e040c59081a38c66068c29e94cb0c2613bc2ad940a83cb00cc1c0843d036a07942558af514da12de5d98af68957187c2ab8653111e23444469075023e12ac53e892b124e29fc6418761237e453425b8dbe895707cc82f41e580660e040c9852d0955064e0198381036a29f42d281e480270ca406b819300260784117caf5087a040c59f40138066085c06b8329036a004c3d6815280270ca406b843d0c56064c0f98437006602940da91df0f5a14c411784e517662ccc57b8b15002606f42268923164114c6a438033013a30fc2eb85cf0ba6128c1fb941b1eaa297c82e8a9e845f2ecc57b89a71629064e19480d7087a001c01980a5036a03e453e8a7914da18ac45b8a770a621eb453f822f09ca1d848db90bf14e2064c539422f8b2e08bc53841e5836a29c40f2855f1f7e4a7a2d2ca7703ca1d4c46c889510fa481c2d2855708e24e7453a45b789b6009a06bc0d703c300cc3d6821681af294419480f90f76035c51583ef147a) (q (ReplayFast.packedGroup 6 0x9f48318d0e84fb001c13e82851ef509f600383710002400c2c2827c850b001c7c283711ea20a140a38dcd0e660532142c00706e209f67a887410df23cd419c80591b99097e19a8f10839b1afc00384ad0966123c7bd41b58e12097a0a6c4dd1f11016600383711ea20a7c000812300b20da44158fed029a3b745db92ad1a1e20e47c2414d800e01641b88f5102460a7c1b4882b114e06d400092c9029a05240a88d0f1f020eec7c2414d800e0dc47a88123053e0da441588a704b600040e683331ef609f4399814d1f0a3e2468784b3135109f60038d7d1f0213a458484af1f0906d60038371050a0cba02cc00706e2000402c832f00f201243f14059800e0dc47a887071f12099c02c87070df61bf40da906f0f72097a0dac37102a21d0202cc0070e0e3e2406083711ea20d0478886fb0dfa01943e781210ae61d02000c0070afe00043a6805904fa06d2142c1431d0909f6003901b00b3001c13e80591a1e000476e857f1f021ee40918bb70e6a3e247c286a9096a0ac4348825f0d76075461c427d800e000476e80591a1e1ee413e8bb706e23e1415881fc84fb001c000874d0afe09f40da4281868e3e2213ec00700b2343c0008edd0afe3e043dc873506e205147c4920d1b9a3e1429182b1154e00245194059800e016413cc1611d090166003800120c62eda000c0070f72003c13c948700b23d44000825e84f3001c007857f1f021ee409182791a1e09f41ca86f71ef651a401884b1101a097c7c2866f0d12102c78883e7052d09f6003800f0f720dc47a8825f07e2000213cc00f0f7209e404d825e84f3001c021857f20c60f6202cc269000e003c02c94871ea203bc197876d0afe1ee43a082791b9a0cfc99f8f1084f3016c060812104be165c78d4059800e521c7a880ef1afa15fc7c081231a1e489c01581b71f0a1d0425a93191e22016419e83c70d323dd20dbc00705663e12000c00703aa15fc7c08123036e1f3414f809b1a1e3e1425a80010faa20b41b4426786823c420dbc00703aa15fc26f81230ed2166c1ca8f7b28d2343c14f8cd7036d097e00390ae848f0fec386423f867a3c42118c3451ee908be1098642841f001c96b420ba5be3ec2101c007048a0c720ffc0070c6a2d5c2198267271107de09987da83c31cdc1bc41b7800e012413c81b7057207840fb87051b9507de0f08fd7000e03fc6ed41e1800e056c74141b7800e1da47bc923b1f0a012413c829f1e9e07847bf81f7036e050c0aa8dcb1a1234340188aa3260e40420fbc00724763e147a782ed21163cca0f0c00724763e147a782ed1e66078484541e5800e3a0a0f0c00702ba3a0a0dbc00700920a0433884b905d1068e00383ca830b001c11f4013800e004c0c281a3036b01e40c9c6f90e8106160c987b904920dcc1f681850346001c06a8c7b000e40347448e2715120eb433f94011be1068e3dc8007176e064c003823083270fdc1b94013800e152c00982fd176d004e39f8012830b0fcc1b94013800e01e405d82f7270a1fdcadf87bd09f20f1428486190f5a0c9c30a841d030a0fa40094191800e40320c2c3a30cfe0b8a0c0c00710ad05fe0f4824882eb09dca5241698ac64eba0a7c15706e505061648c5a827700d41e841178486022c1244103805e447207ec50500961c3a07cc01d0ea203f437682030c2903de3688686816702cc77140ed871e009a06bc2c9102901fe6bd8b891e9d01ce0038e60809b06b42d680ec808335044438e6080773a1473082f91a8100ce003831c80531ddc3ad40138de6104c173400781f2004c0148243065200cc21e800680670ca421e811706120c8403f826b04da03dc16482bb009a01040148013065200cc07c81410f760fb409d83fb02ea1e8c081803b01ae04fa01dc03b00e5035e32390a1212e276430080d7015a2e544d74141808201fc08b82bb0612050407bc11700fe0b2415d804d008200a4009814f03fe09b41358321061205cc09d83fb041a047483589d901ee01ca0a7c3ed00fd013608b801306ba01320a0c73302e9013608b807f0576013209fc1691da20382026c117009a004c019807f008200a419480a5027e0fb40a0843d04da1dd42de924702ea053c34c842a829f126c35793dc828310f4184413f822e01fc02080290652396c18483ed027724dc22e8e631ca20cd471f4117802600cc09d81ad00fe0fb409d81ff000e01040148013036a00cc2cc8117065a40e481d877502f204fc94881b5008204ec0ff8007065a004c019903b1a4601fc01482cd1346050422083390509050670f833f1b19045e2cc81b500660c3c0a0840d0812045c3ba8565027e35249239291029e0cf470f414f829e0ea475085f71c91053e73b85f71c75050601981b5212210d209fc561178904ee19481b5086e04ec20683d2827704ec0da83d3027e01040da8ded075a39ba09fc13f065210dc2038141066e37ca0a0c1b5075a0cdc749413f83c206d209dc0411c4604ec0c98407081a38a419b8e2082770f4c0da40f7832206d2059cf1705423d5a03fc329087a00cc00980f7008200a419481b501f201fc3dd8647016610dc121845702760f7c0dc955f041e0f4c3068309135d04ee07c82431c72390c59a8a23153600ec52682b303ed02ce07c832900fe1eec00980f7008200a407c84370486115c0598e63022e0d247254117836a) (ReplayFast.packedGroup 6 0x1cfc003801900020de41608f11069a0d5c6908f348073001c00c8edd00023e0402a8d0f00b6034c08195610596093470b8f8500721a44354916f1026213435d84ad095e029c0228f7a8207001c00c80551a1e2edc081827d000e02aa081c0071a021342069c007053e3b746398c751f0a0a94788894126a21acc88940ab86823d42045c34d1e2101560038edd00aa001c7c08f850d22106a040cf1100d70d3479a4055800e01547a88001002608e202cc04b0e090156003803586be2edc00c8267000e0d147ba90e11d0900660038dcd003200be1a38f508033001c01a8dcd005e006201ac007006a343c00c8dcd029e0b0402a4035800e00646e68edd000200d41b995bf053e137c02c80d31f0a3dec34886a9096655944e94059800e373438580011f025354096852313c900d6003802f860a096a015c0010eb900660038dcd1dba2edc1988019000e2edc000802b053e3f72015c00700563dec7c286a91dba1a446be802f1a1e12cc604402f800e2edc000802f05823f72018c0011fb900be00380548057001c7c28bb7000200ac68784c1059602ac742402b800e3b745db800100561f4c405835910723c4415f83728057001c0008d7d024a3b741588057006a2edc0408a67095a07541ac8f11057e0dda00cc00704ae37346be870b1f0204a4291802b1a1e3e1401b8f7b000e01140008c7318ea0b2c3c7801913960a9452b8f108057001c6e68f811afa3e1434886a9056212d46044001800e00ac6e6802f00b235f40188edd1f0a1a4403581451a1e07340b38f81096a54c43eb884d00024ccc7c44001800e00040a28d0f039a00bc0358f8500623b740158dcd00ae048c0b38f8102060dd404582bf1e21022e003806b1f0a00c476e802b1b9a05146878057024600bc0e681671f02040c02c83310002022c412406b800e3e140188edd005e0ac4035408b8f460d547ba4031806200bc000808b05722a6a0a6c2891ef5022e0038f11005e05341b5808a829b00bc00082c506e905160038279005d022e003802f005637340008375060240ca018c007005e00c4035c2791a1d00c60038f85000e0a7c0158dcd005e0aac7888ff900623cd202cc007203600ba02ac3591e2100c6003835306960d3c7c48f1107063dd2017c007005637347a88281000e00c40178f111ea200ac6e6800100aa0cbc9fd87a306863dd202ac0070056373462484028063001c7a88edd00f22edc37c8f85055e3a14003802b1b9a048c0aa815d1a1e3e0402b8102805f001c0158dcd067e3d42015c00700aa001c0e681431afa00ac0a48519000e3e047bd84e91a1e12c400084cb168500ae00381cd0292050c015832f1ea200bc0188f8906823c441a28f75044e456c1e64031805e07340a4906b000e00ac0a1832f1ea20004018402f800e00ac0e68143065e2edc7a880011e3600bc7c48031939a459c11f8f74805f001c01581cd02860cbc5db900311863c6c7a8870b06823c441e682270f4a022a015c00720c900060038001036a343c0158f7b00d63e04258814d1ea2132c01781451afa13a4584402f800e00c402c802f029a3d4499e8f89053219dc015806b1f0a3dec7c081231b9a148c01b8d7d06a62a2479a414d80d600bc018805906be113a035c00700563dec0da8d0f1f0a1cfc3998f511f1213746e6805582a23a12017c00700563dec0da8d0f006201946e6802f1f0a1cfc399814d1ea100be00381b5005e3d440158059000e343c7bd8f8109623e1426582b3152100be00381b51a1e00ac7bd8f81096200c40328dcd00d61cd42658f891156148c585402b800e06d4687803100b20004091802b1f0a0154a438405028a057c76e8dcd1f0200bc158869100ae12d404087d7109a1aec35387cb05310156018805900aa0a142274055800e06d47a8802b00620004091805500ca01ac0348dcd04be001c6878f851ea20acc63a8f8105123b7403c819302050a267ec9414850b001c640802a84b70d4c79a402b800e096c0158f8484b7001c000858520061cfc5db402b800e00c402c802b1b9a4c643a094870dee1e34198402b800e06d46878f81096a35f4015803100b2048c07f805702da521c37b8edd06620ac434888230102302c7c441b5800e00c402c80010246017c12d816102ae521c0a5934102ca0a6460b90451afa37347c48f851f0219bc291876b06621bbc16f906f006e3dec2478f95013a06d212dc00704b6058c742425b8e8200c402f8059267900c60038f110062343c142825b1ea10a160038f110062343c0a58dcd0e6a0d647c44031800e01640008031050a12b41448f7b20063e1425a8f810e7e32045db4289800e048c1c38f848063001c018802f00563dec76e8d7d2592101479a83351ea10a1600381231f0a102c3468f8a80b3001c02c8f84839b001c7424059800e0dc40e68bb720c6016213ec2c31e21016600380591b9a0dc40e68bb700f202ec7a880011a1e09f40c986f90b0a3e2426e8f7b156e19c47d8427d800e01646e68057039a3b741b88f51053e048c0818f8104bf0d1c3998f88839b001c1b88f5104be0cbc0e682bb1e220cfc1a08dcd0e0e3e220e6c00706e23d440e68d0f057a3c4412dc33f1b9a052474241cd800e09b41b8825b1ea20a7c000812306d220ac45381cd1f09097e00383711ea209f41858f35000e0aec12f427d800e))))) (q (q (q (ReplayFast.packedGroup 6 0xfaa119c00704650ec600383b089c7001c2f444dd800e1cf225fc0070e9910b6003842c88d7001c2354259800e096225cc0071ff502160038084855b001c1564215800e085225bc007106907d600381f48127001c04944ab800e43da247c00721dd12260038d4488ef001c7754473800e4122071c00701c511a60038b5088bb001c239445b800e1ea222bc0070d790cbe003832e88a3001c407444f800e3cea220c0071c2510f60038bb6886f001ca484435800e14ca217c00726dd10ae00393688853001c9c94427800e4e12212c007271510860038f06883b001c234441b800e55fa209c00718f5103e0038c56881b001c839440b800e439a204c0070911101e0038d5e880b001c7564403800e3002200c00716f90ffe0038d7a87f3001c63843e7800e31ba1f1c0071e1d0f760038f7287ab001c63543d3800e35da1e8c0071b8d0f2e0038f6e878f001c79743c3800e3d2a1ddc0071cfd0ebe0038f0a8757001c63443a9800e1e421d1c0071b910e560038f7c8727001c7c1438f800e3d4a1c5c0071a210e0e0038f8686fb001c6bf437b800e373a1bbc0071d0d0da60038f1286bf001c76f435d800e355a1adc0071dad0cc600383308697001c7134349800e334a03cc00700f10cce0038df0865b001c705432b800e311a190c0071e910c760038f708637001c5eb4315800e2f62187c00716d10c260038bda8607001c5b542ed800e109a174c00708490b9e0038f4e85c7001c74442df800e3be216ac0071d890afe0038f4c854f001c78642a3800e35e214dc00719390a2e0038d408513001c6854285800e36ba140c0071c7909f60038ce084f3001c6604267800e35aa12fc00719f1096e0038dc4849b001c695423f800e10a2118c007084108a60038f368423001c79841e1800e36da0e6c0071c9d06de0038ef2836b001c792414d800e33b20a2c007195504f60038d94825f001c6de4047800e011c6bc40df800e35d206ec0071af60be47a740d9800e2e72069cb0f0012290a055c0091649022e00380d88107001c7404081800e55fc285807880d71cd44e640399476002456a4037800e214a01ac035000e00dc1598e90806f001c01b82a71e1d00de0038d0c806b001c77c80dd19f100be00392dd1e9e0a8476d402b800e34446858c9d0d8a173200cc4590b5d0006015801900022192015c0071d0a0064000837b048900660038e8500323e24015802f0e66000423a4031800e0124078870700f100be069802b800e00bc0158f511f0204d46be812f1b9a04dc6878e85255a1ee40d089a3000e00647c48c7304421e7c09e9104805f001c0158f511f0204dc6878e85000230f2016c7372b0900ae003802b0062343a015c00700323e240178dcd005a35f4015800118e631d40998f811d0a14dc1699579006a030464588b5001616fa01ac0071eea3c441a48f3480630b2c00380191f12000468e402f800e00b46be8129024a3e04687800700323e2439b800105960de2016c007039a00647c48c5f1e6a00ac78883491eea0b4c1a58dcc8057001c00c8f8900024d04687802b005e1cdc01680311b9a04946be8e85000e00647c493411a1e1cdc000802d0062373402b8edd1f0a1a440f0829f006a09240ea8083095a12cc84f8f18806b152c2c94031800e1ac42e18a0f066100be003802b00323e249a08d0f0d6200046398c751f0204cc0968d7d1b9a3a144198eff1282084410981cf06da00bc2b59444805f000432182488057001c00c8f8900021cd411c4019800200640178031006a00dc0154035806200bc00c8001006a00de15c8372806b001c0454031800e3c4401880aa8057001c7a8802f00563e0400c8001026a04bc1e18d7d0e0a3732018c02f00020dcc1628018805f001c0158f81003200c46be802f006a04d47a88e8506020b4c01c4035800e00d478880ab000e0064180806a806b001c01780311afa00ac01a80190e1600040408f5106020ae44a08f3526a21acc1a88f771eea073c01b845b0e26273a01bc00700563e047c2803500321c2c0008c75139600dc8bb814c8103001c017803100020d7c19794f3068a3dd41138e84805f001c00c8dcd06a63cd4180802e8063001c00c83171ea20c2c040402b800e00ac7a88267000e00c4687802b1ea2037c0958dcd039a0004118800721c23fdc19740df800e00ac045cf510032022c15d8266811700d400089c68063001c0158f510062020619d8f348063001c04080311e2102060038019008600ac7a8800118e631d415e805f01be0d1c6e6801b0382295a018c02b000e3d4419e83591eea2af46e6402b803200c401583008063001c00c8f3500620ae40454035800e020400c8145006a0c0479a4035800e00d20a2c29f00020dca01ac03506a63732040c007006a00bc6e64035800e00d46878081036e3d42040c007006a343c00c8f8505563c447fc8f5900733cd41a88f74806b006401a870b000202dc14f805b0086029c88292b524bd00d6003829f003200046398c750072001c00c8035000e000414f804327f2016c6398c751ea20cbc00d81c114ae3c441548f84807325042079350806b0a7c00083730602020200cc007003200d47a84019807205140158018828b001c3548f848033001c7c280070032343c8078edc82070304114841905ad034e2a585b480ab012c41440198072) (ReplayFast.packedGroup 6 0x56fa142c2a707260d341088359116a0e8a0f0c0e1025a04cc142824d069a012c9fb81e08b4309f41c5835902890f8e015834882af1ce43dd40358b4a055c0fe83e302aa16840ae800708523e9c03684330e8200d435883e922fd16961f1815703fa055424445a1932e12221f1c1fd02ae01cc1f189970b350f8e0ab807303fa0f8c13c815900da1d040f282a9267e0a021f1c15700e607f4159c2b303c9055e0ad815702be09e40fe83e300da521c0d180070176012c04380fa87c7265c1a582b103c907660ec8078829f053c18b420b89660f0a017c02f04160f8a2cdc34b055e07922c9c083077612bc0f24589857e0b9c25783c2872b0e2c1ca84b307050ebe13e83af09660f8a298c58501a51496237863a89d3106c217848f1035112e26480d2886b10f437f841a81230244069440b863214621d8c49f01a50c6e04386e285c71ee403642b58f5a01b210bcfd909210756446888f10d2153c083925b22e62acc292406d83421e9c03641b383421eac036c06d14f615840d0406d836601b422541b3836601b659d81a1149a07cc03684830f5e008c59a406d886a2cbc15a8a4d00da0ec40f981d50c82084c58e8b3b0c4e06843d7840b166a090c000927d06360b8c3c08216876329340d0843f24ae047c44687af0762178c59a440ba4aa41fc34f840b076e428221aca4d03e606843d7880916690ad65268b3b00da2c740d08b030f5e1d940f981d50c82084c3138b3504864f3c2f194d10636085e446888f0fca1fcca24406d83421ebc26f8a4d042e17cc526843b14f607cc59a8f9f0bb6223408f82b51676451424183e900d9107e1f681fc842f16b410b43b1966a0ec40d0440387e6120a10bcb3501a6178421d8a4d14f653ec446811f00da2cd406985e1087629ec5268b3529f6223c3f981f303421e9c59d83e90906085c4578a228763512c29843ad949a521c4dd436780861f0452b866f086609fa12ec5550aa2148c354825d062e0c641b38caf0d163d9445888a70d6d0d9e29182918266093212ec5550a461aa412e8691028a20e4158927884bb155406985510a46152c5c7825d194e2e4477d82ab053e16846d1425d9b56329c18f8d26840b0fec20e42038e821c1c19741e784aa094c0c9c88b03230b340fe41858ef2106a079cd0705620a42043c0870c0218343038613015203cc28886eb04de081420d40f381521eb43dc80f3087a1da421e83f5022e00ea07cc6f900f103ce05480f300f214140c940f38dee1da428280a90f5a1ee43a08c4903460fc408b40a9810e03e402580b901e602a437b40f3810e03e405c804b01e6021c07c80b90096055c1b881fd0c0e18342d2808a81f31cec043904b0afe1d72054c37101e5021e0438435010e061437a81910e760ec41f980d50f5a0fdc247842f0a1a03e40548327252e11020c2c1850ed20fcc0434185810e06442c4843c810f064437b80870afe140c1b9843c810f064437b808701520dcc39d83b10ea2146c0fe863303ce061440f817f0115079e0fe91bd0dde022a0c2c1fd0e761bdc22e82fd07621cd41b9812309be1244256818501aa0974000835f0d161aa435b88a910ee38d4274814b0f1a022a0c2c1fd07621cec1b983e902fe1fec045417f82c20612054c42f087a123c13b40878322230c39d81911186181430585ff0dee1ee420d80a906ce1c4420f83c5040605fcaba808681531bdc0c8841b1186181430585ff03be0d9c388801502da05bc20f83c503ce02a496f41918a1e14441d684031ce6166c37b859302b61bb40c845a584aa50240e88ce48b4313242eb8ce48b37100c1b8850f0a2239cc1d684350b271bb403c440384de100a21ac3f30ed1100e2888012875b14441d6842900260eb420184298b32001480044038a220bdc0ad8314875b144427e850f0c2a10cc3b48427086a10cc3b484270096100c7eb842886670b8c1a583ad066516261b880128a7714ec982458394a2002459c457b813a034a003c0070ad7132c06940a18142034a10cc79b0f3216e4921419d843217d4083821912ae0a1c2f888030b8e06722b2c4d3234a034a2b0c7af0a69156e3d885348a8b32946cc84b31b3914e639c80068a6b1eb421d453380f607f2298c7a71675034e06987b91621034e5888b0f1486034c53887b30f5a2c4c5d98b1489cf0dc40feca9b09ce07f45308a2f15321eb43d98a9f17662a72273c7b91535101615f825f09620f0a149c4b307fd08d601f80430879043e0878a4e841700bc16f82af0809021e2ff841b087a1b443d987ad064e0f1404390930415021e3d9841b0f5a0c9c21e83c50c2617fc368848f085e08d402784e707e61c4407c86ed0a260a4c04381ab002a02a491344ed8e8e0f12023c04705f20b9c21e858520060f0c58484b304be058c01d4047887a137c27584ed2526011a296ca4500122c6a023c047000110d60ad830884a310d406d852304a11476122804089db13b417c83c2800f001c68440f5800e03d2020c007008100ee003803a85e3001c17844fb800e160a218c007086102c600380b080ff001c03f4271800e09c21dcc007077106c600381b085ef001c17b42fd800e0bf2279c00716c10f1600383c48273001c09c4399800e0e62274c0071b4909460038250893b001c24e44e5800e323a191c0070645036e00380da8527001c14943eb800e)) (q (ReplayFast.packedGroup 6 0x2a411c4057ab7e00c6007806d06e200d4007806d06e21bdc05480130662015c018808b01cd015e036800f06e207f42cc800f00da0dc437b801308560cc4045954f0ff500c6377881f1f29004e009806c803f04b409282a280271cec007c00f002600c4025851108721a7c7fe85992b7e007c3e580fb062602e405e80ad00ae01642e984a101ba065c2d58035039a0aec1e283d7053902b637087c909c207fa02cc00f002600c428895bf087224cc01a40578e72004a023c4c701a500c602380070026072400740138062003c02b804900261c12018c059015a003c02b81a901a600c400980e101c602dc2bb857505e208bc12440b7802656fc00740ad8062004c00785052b7d0166009836301c1015e00980e106c601e400780590df20e3c018801301fa0f0c16a80bb0646109c17b80012b7e13e43fb850908220cb40978057035211ac2448f4709b1016600781090063004c070800f09ca0164adf870500624ad43cb4059801e004c07084e5016e034c02c87c709c50166009805901c2003c27280b7026e1f1c191405981c2139400780590809004e009806c80ab152450440138026021c023401380aa1d0400780f90026015400386f70ed20a7c0058741059e0fa4844405580da15fc2c28013801e004c025900303b1011e0368013801e001c0a3815d0e6610c2007c00f0026000402a80ad029a034c067806d28d2011c14983d2829b02b40db84ca815b003c0568187019f004c007816d040601b2056c013087a400c04381b3002610f480190010c661da487c803b00ff045c29a82428027004c20d80ad03a64e5c0e980d3002601fc0d480cf096605320e9c0ad036f003c0c3c58500d9053614d82eb0299033e1e982eb078d02b6007816d0026106c35084fb09e6021400380510ed2033c80194150e8602b406e81870f86149c26680c303fd061e009841b019e001c37b829f0dc20aec00540dd8bfe1b3427081da819f001c031c08700d9004e00781d30026003c06785070a0615e406980631362037440d83f907aa12cc18140dd861e0eac25983e680c7003c0098063019e123c06e87bb0da2141c217828481bb141c27440cf80261b84972878909d1018e2be87b50dc1004e007873900c5003e070801301ba003c067820b08ee06143bc84f30082061c3c3821109ed061e07080cf001e004c39c818508ee1de420d86a1008202140c387bb104e131436187a4830b152c32c83bf005304c4145400f81c2037423b8013065e030401d8659001e06143dd86c30051003e19780dd01c211dc0098567185e003a014c0e108ee0cbc38380c100521e920c2c63705fe0ea206ec0e1019e082c23b8013030a0cbc19480dd00761c1c06086590b16163c3dd80290f4a08ac2d940dd830a10f4197800101c2033c23b8013001e0374617856d03c1003e0078001019e039c15580dc830b038423b818501c2033c10581b703d21b82105c32b026210020dbc0e100261a84067854b08ee06dc27981e92aa21e24809820b04ce0bbc1df821184421472105c0e102620a2c11086590a3907a639c801283c3034c80181a9096604c41e941b781c2004c39c92e4819f004c14d8055019e000439c8a4c836b15dc06941098326057c3ae400b8016039c084873f0b0a15fc01a82cd200605740da410980161cfc0848192836b034c090c27903ca12cc1dd410981ce002c39f81090a0a15dc06981210353097c10582e682430424073800b0a0a15dc06983af0e660d041ca410981ce002c399873f287a042416f8369067606da084c121066a0d0411440e780161ce4399873f0a9610f407380e108ee003c08481a9071e01cc1df83570d860c820d4c13106820df2084c25f06820e2a073c1230afe161480180d3075e0e54073834104bd039e1a082e7070e0f0a02ac25f05f20a6a007c27d05be04c4203400b800e002c02a81cd001e018c137841a80c705b43bc8202801f001c00587b900aa0734007816d02e602140fe82cd0d460144801922f0e860b3c0318741065e030499288670559018e003800b0f7201540e6800f03fa0b3480182cf0e8648bc13480510d4605b40b980850e5e54142c8806301ce04241fb8242824306d41a6838e81cf1d0c7588121044e0ab4895822722d61d1c1cb87a50712039a031c1e90a4e06a40be87e70ae21d6420490a307120f04073400f83fa021c3c186e3065e05b406084bf001e05cc03183990486119c2cb947a80c7021c25f800f00a21a8c37192a10c6620c480b87730242180c0318216839b001c0e6808701dd073601a82cd259200dc01a82cd02864b240398281066a073202ac00b000e03842728013009602dc02a825303c2400c91795431d610786003801309ca02dc232800109be021c18581e104220b9c16f82bf183e06d2108c137054e0cd410841e184be09f419a814c80ab002c0c940138026015415f813304cd015609b81310545004e12f8289026a0a6a005c4e703fa001c1b680a90016034c8018013001a012c39d8001097210b422e84b507c5004e80191eb0025002e003836d015203840f0805508e60b4c005922f09020474aa182cf044a110c39d82c5858a0cc2005c3930016003408d87b9287e09221c9d415294a004a0f0d22f059e0e4c003836d01521cd40f042858a26116a0f0c0e1000e168414281e11a610e4e003836d0152) (q (ReplayFast.packedGroup 6 0x6c4192800502da088c8af8b730e5a0cbc03880cb246601f20b6c5770dc60ef4004822d0a4a1844821877b08e22cb42ca862514410536085843f020e014c070810505c61484122814d264e366c2ab8a7903022ce2085c107017a014c070810505c6148404e816d02ea09146cb810b0e6a364c1b28337067a07f46c88d8f051e2dca0bac16d020e014c070810505c6027400490f30b4e096a0b6c17502d9061e1f7809c82db0b8c08380530a4204742c18713001202740e780bd01c20414616906f209a184458085a702361d9cad982b711c2239429690e50d8221bc9e8852f0dc6034c2bb877b02da410a0bac05305c631dc04e416d965a11c4312818914410536083805301c2041417185211b421c4c6ee91711671042e0828da11b2e1c4c1a28b391b26155c0b641078f5a02f602982e308ea06843d380bd05c615843dd40bd80a603840828521023a04f2029c06d0f5a014c0a68009020e1ecc05e8a7e820f053430f805301a60b8c97b888d20ea21a42a98497006a148438995110a52430408385f1023e14ec2bf810a829b02743d9817e80a7014c0c3410b86860d3c1aa8f5b1e4e4c7477e405385c618ac085814d02ea160c59c898f14fe07cc083893f144e014c590854f03aa194a0bac77f05c60274085814d02ea05fe0a980d082eb1d8c38982e3176609042d6811e829b2cb45998009176629da085c2e3013a042c0a685df0bb606fa0a6c763013a2354068411f8a5a29ca085c2e3013a160c59c8a7f03e62074068c3e901a902e6497829881571604069409d81721ee4068809d023e002430f80b901560384085814c82db1cfc6cd40d18172027408f80091252187c06880ab02da1ecc3d6807d265a29fc55d8761217e46dc4738a7301a622540298f9f14ed047e04e80b902da29e40e487ad0171027605c80ab03e6041c08f80e102ea06f4226821d100e23a404e817f0e263a5204ec44d03e602ac08381bd043a02e40b689a722da066c0c080d305a202743d68c85164105d605c80ab030205d208fc0ab017206040ba80ab030202e4226917102fd02ae05580b98cda05b2055c0b901a61ee43d6811f164a02ac595819714e9047e0b6811f0426118c0c58af115ee065e5d981868317084ca1f81fd050611340c5411f82da50fc0fe80d10506047c231932d031750fc24f856d187e13241228c171c7d047e0b6849f0ada0ef49ce84c90316011400e859f0b7503460f18a6c817302e406887af017302e40cb811f0bc2206208fc0b9032e047c40c409b8136038208fc0b9032e19ec30f80b9032e06ec8a0888d023e44fc3d68a7a832f06ec59c8af714fe178486d40b9832e02e20e4c7b307ea054c01c40b98f2606843d9879301720684004815301aa0fd40b640b98f26068405c8a790bc21ecc5368a790b6201f205cc793034202e457881f30f6642ac03e40b9895a0ca405c419d8ec606720d9c55127e105b617181b302da06ee21d87ad0b0506ce0b6819703c6152400481b3033e07f43c981a10efe054c0dbc3f301a906ce3c98187034106763db807c832f1e4c06841878f6601f20b6c2e302d90606389819c82db0ca403e816d1446285402a914f047905b603e816d166a2bc453c914f02ff1eb459c416d80fa42ec446811f00da05b45d9913f02eb1eb457b416d8bc629b42d8814d8f5a29fa0a3c57501a504be0978e6c826705b4070412f999204c46a6412d8666120a092ccbd110a04cc69e410f8c1210a428a410980a213bc0ba40fd99e612bc25a8cf081f73cfc79e84b119e903e6265840501a5039e1e9835b05ea0f0a06ec21f01b9038e2828f9481bb08841118494819f29142ae8a4a817b01f405c80bd0f5a034c6b2888d023e44fc57b81f3111e1fcc1f78a27115e0fa456d40bd81721eb452840b981a601f45d9861d0ec6114c29d8a470bc2433c8a085cb111a293408f85c5210e086c070870b01fe0d1c01a8573241a29142ac82be80fb293c3338b3f10be2cdc0878a7d03e602f40708faf08a628940678af5038e01f406985e129f606844468035023e0994843948b0e164d5407f83530c8a15cc455920d0b9e2c7c2ac92f31e4e33940dd92350e8101f6527885f166e043c53e8667167e3ebc51280cf15ea071c22981f3017253ec446811f210e522c0d0935501fe01f205cca4f10be2cdc0878a7d0cce2cfc7d78a25019e2bd40e381f30b72176c14380b91661033e527885f166e043c53e8667167e3ebc51280bd01c248b461885e126aa165c06940bd949e217c0878a7d03e62cdc30f8667167e14ac0858bfd08a61714ac680d316522c7c4468807256a23a4385821881734aa459440b785862d12059c0b303963b1a056c437055900d6a43873b0e7e00d405b80ad000e05840c040ad8e6a521c0568ff9001e05840a5837705020d6409e40ada90e00d439d80ac816f521c39d803506e21bdc056c17f001d00d61b880348153021c5de405786720cec6ea403180e60acc13c400f801e01b2015c1230471004e194883e801f004c003873f001d004e02b800f00620dcc00982c500ae003c0188373053e0384009800101521d4405b873f0e6a0bf405c82fb015a00aa05cc35d02660d2205bc29f0572002a056c0e10e7e1cd400583ff054612d402c80d30cca30ba054c00f006208e202cc12d0521007e144801f0745015e018800f00ae) (ReplayFast.packedGroup 6 0x7c61228412809319bc3dc8ac704761ac40eb80a50d5e1d7c087804901de03a410480c303e10826164844a83af075c01781fc8323064428c41f18b76071e98f808283330014324933702022e82061c555018506467d3843c830f0734041418583d607520adc1cd0025053e39f806c828b105c206412f836a01b2038c071025d04c6394823a825f023c0134129838a0822092c66f106d03de2a5806d01ee07c408cc005148d03de2a5803f01ee029c0308546820701b41b685550aa2040c09287b90231049618b8305174e2ea46f08dad1b761a2c36386e711623fb44538839033232c46da825500be305c0e38c268233155c00287130f5a2972081c3051bc6377c6dc825d06a20d346e980b71b6503de2af87b91649025614d8129028900e600782cb02e500ae0ad80390f5a00aa01cc15b093200e40b98329012a07343dd873f0e761cd4007814f0f8a028406d94d504a2030e2af8b24812b02540ad40b580a6112a04ac7b9005500e6459800e80530fec25b40218f8605d2009c095024a09040fe8279007200a4009812f00da008471c8bcf17a200ec135826d027e0cbc0608e6906ae398c05a811f017f3f8408d40b5979e2f449438cc30a0213d42b38103266d025603687390249011e35080f70619008609883411a71004e01c824103fa09e4092813f010a00843508731002609a4135830d030a02fc05a87310d9614dc04a9335030e1c8c3578046817f1cc4350850306524c0204ac231061214dc0c88095003a046204ac0950e6214dc1d080270e8e02fc06184f70c2a4c0431881d88323025400b806728560e6a0c2c13f0e6214dc0c2817e830f1e7c0c38cb505d90086092813f0a6e00e412081fd065e00ec992826b266e02d40104029824a04d401441378a06330a014c13f00ca09040fe803904f20494197803b018209b4135806d0236159c08f8cc30052399201cc125027e00cc21e841b018204dc8548065096e046c644906f053a19bc33c843d213a106c12081fd0322055c1f98787081a00e48118412832310f439c94550f6a10d209bc241032104d639c806c823349b408c4125810604d4092813701c10a3e7198e9f054a391a069c5d701a50a1e199817d08250a1604e80e0850700145254171822205c20e3c1c7118909f603c8511083509be02a8b59089509960028a44836f06dc3dd425b848207f209acc95197a038409a8cc4824b0494070425981764cc20e3c03f038e074405180e484970f5c1ed823084930b6c0b8424582fa07ac1db8aa8848301cc2cd80318062090414f8c1707be0c540c5424180e60a0415481e4847b00141bf4003800a000a11dc74100d908c62288231042108e61848315222508de0778035037e090c070422f836a1d0418d856a8153230c05486e28457025c046849484531ec403640ab815601b2112cb590bb2029c05e42238e7e074a101c20300d9087e0e5856a843b072c036419b833601b210dc1bb00d908660df806c842f044429242138dc601b2108c0051481082e01a806c841301542ec4203823e0ec406941ff86da01b20f9c05301a507c61d8854683d30ec422541e18762150a091c1232b79029e09180a683b7048c83d417f824605fa051c12301450766091858a8233048c08c411b8246046a0eac1230495074e0918378839b048c124417382460dca070c17301c105ae0b580e082df05bc070417182e20382083c10701c1041608280e0812f025c07041cb8a62038204ec09d01c1023604680e0839315ec07040ef81de03820dfc57f01c106f62b480e0837715cc070415182a203820aec15d01c1059e0b380e082b7056c0704143828603820afc15f01c105860b080e08337161c070416382c603820b2c16501c105660ac80e0832f08ec070419586d60382086c10d01c1044608880e081cb039407040eb81d603820aac15501c1022604480e0831b08dc0704149829203820a5c14b01c100d601a80e083170af41b34189995a15aa079c647050901be03780f28033080400c402184ae00820c3c43704b1043e2fd810e81c7012c071418185ba0c3207bc32901ed053e163814e814f12b4053417f895a16320bac4ad091505b6256849082a712b424640d38986034a0a6c48101a5047e2b680d2823b1304069411388f6034a085c47f01a5041e2bc80d2820b15bc0694097812e034a05ec4bd01a5027e25d80d2813b027c069409988fa034a046c08d01a5023e04780d280e3026406940558946034a029c4a101a5008e14f81948013044c9fd4005813a001400482e300e229d453c892900a629ac05e832900fa041453781870486015485d85e30046063444781f10bea1fcca678209020e1eec29e811f0cbe13ac2b98082820f510453d410580e200240298a6b05c629e432e8187141102f6038800914ee01c4004805314d60b8c53c88b700fa1ecc53d4071813a0fbc171809d056a01c4194815307d22b52038c2b500a601c485d8faf111e2b6c3f98cdc80e30ad45138bb300d70ca403e405387d20272004c2e3065210ec004809d0ab605fa002c09d0a42014c0838005023a00241f48380800b041c02980e1020a0b8c0a685830e260dec05e814d05c6042c21f81070b06014c0708009013a11545808767056e14b408287132b662394437852f01a615dc47090e527a21b8c36087f3077a073c324852100d6)))) (q (q (ReplayFast.packedGroup 6 0x6e134825a803300440e68269002210cc00c81fd04f201dc066401184a601440088061011e072413484330852006c2ea81c10449006e0088061023a006c028826904a601b428b851b2096135c03883b503050046171801100d9018635180511d5e05b2008c6a300a209a4044806104d2014428b86a3002210cc2148253036a032439a80a908960cbc2eb805501de40b407e80dd263d03260da806104d2014428b86a3045e0c04064406184d2014428b86a300c205b40da88c3062e08bc19480ec80c309a403040ed8c2609a4028851700361a8c00884330852094c369879f049e060c87c816d036a04a42ea88c281530c2c992820c80371a8c02885ff0a021434319816d00da02a4180801b0e6a1a8c064c6dd04a602d47fa8478803701b4054830100221404287850d0c66006c351805102da18042fe84330852094c05e873501da03242ec81c100e103b62a085d903864cda054c0110a02143c286863300da006c197823b264a12aa00dc6a300a205b40e48035065e0834992822e802303b41808011076a0faa008c0ed0602006c48b8011015209a42198429222e042408687b9263e08041da823e821b09a407681d3002103b6036801b122e09a4028851701da042407482d9065d0426351805104a6009c0e280fd011201c207ed41303dd03b63dc826900a2145c00d8917002202a4219842904a64c7c100902d065e0b6401380ed0a025162076c43316b203b4113820c81db08041da82e880370044134801b018f07f403687b901270734120401b803600440548269062e0c6418081d30f720144351809302da18cca65873f0186061a049c7350dba094c0da904b047e0e4405a84788037004413484330033014421481d501460474137401184d2006403680350022052412d4011803603bc1348051003201b428b8035065e0b640df87b90152094c0708093004e1d6400840938036006403687b9021a08da00dc26901de0064036803500a2145c19784330852245c7f0801a811301840b6401984320062030d41321310066077826900a2094c049816f0266018428b87b920960cbc04482d90486006408b409381de02a4134843300a21a8c129803506320c04030904b05da08fc076816b071a024c317863302da0154063824308b2045a063c4291229024e825823f071a0e44129805101da10cc35184290b5212a448a904b02d6024c08b81970519024e227826080c309a40fe806102960524120408981de02a421980510d4610a412981c9122e02240b68093004e03b431980c7083101862198429015203f413480ef021204c413b80510d46094c03080ed26120b6411d80270f460042076c23329c203b2030c43300a21a8c046805d00c23f640b6413181de01443518253040213bc825808d00ba0184044831902da05bc7ed82428213058c0b2825a81fb09a40fe80fd02c6059412040fd821210cc028825301fa13bc02e818e81fb10cc129842900a202a40848633028e09dc07e8130828f06f487584d320b613ba084c0ef015210cc02886a30852094c0b68107011a13bc08480fd026230948a887ba81fb03bc129816102960c0414694e102d102a607e80a900d903f63518253093603f4029826908660144214814704de112c1fa80a2828f03f43b88777036a051c3dd40fd8c2617fc13480510d46094c0b681fd01fa01b43dc853d015201ec06182750a0a43e439f815a81fb1a8c028816d00da09a407e80a981de06fc05440fd9d5e075207dc56b01fa03ea068c7b9019d000e3d0845f0c0a17fc309860b05ae02ec36c94e70f42000c099820d034a0ca419383b901a1000e1f687a100061ecca0640038c0a17fc309860b05ae1b64a7387a108c2073c116801d001a1ecc314800309da0fa4556400387d209fa000c001049a0f443628002800b00141d641b9800a3132067c005019d06b600281f68277001409d40b1800a02c20ccc0051201064600283ce830b00141b7417d800a0e9a080c005020105e600288208227001448740db800a28f206ac0051491033600289fc80d30014528404d800a28aa024c11f03d100e61b6826d0879005e036804d03e600e42fd85f900921ee4066866f00d242041e28677151200d456380c301b603c41b681b9002e07f201cc0490f7203343378069210201341e28035158e145401c86090c0603c41b681fd037207cc0618017802e029c1ce40178cf2005c254942b073d03360268049006a001c0f982cb0309013603480490cde012c066804d035a05b402981eb089501360348087009203341b681fd006a1ee456380d50226030c03d85ef03d60132066c08706da07f40258035158e1ee406a81790226030c03d81990926111406680a682f340c4337816d078a014c39a81b90d6901a60248035158e1ee406a866f0a32021c818836d032201a422081fd213206e435a805302da030c8de839c80d30644024851920620cc4043836d209600d433b81d105ca013c06a80a500d2009c2cf817d02f2103c11285d9077214cc02940698cde19e425486b500be06e40348425084605b422541d18a32007426b8f970d09064639a80498cf219bc052823b0e321abc0248519087a06440438051021e08240b686330a36137430184d70bb216ec0e8846303f211a2024c7b90cde08ec35880d503ae012403c82cd07ee1be407781cd0666) (q (ReplayFast.packedGroup 6 0x73407881ff025e048c02f805b017e3b82010c033004101b6068806c80070fec001806c82b706740364049809201b20accac700d9055e10f806c82a70fec9fe414f8a7201b20a6c4ed00d9052e1fd81b0828f0f140364145862201b2056c0ad042104fe03683fb042904de03683fb04e504c61fd8c20825b0fec13d412987f605e2093c71900d904961fd94e6823f0fec992411d8b2201b2086d1ab042104262a68210820f4834036410587f61c4207ed137042103d6879821081e70fec42a40ef87f61caa076c6e900d9039e39d806c81af1cd403640bf8e6601b205dc72f00d902ae38e806c814b1c54036408784020842040c3fb05c90176349806c80a30bb410840479f460842020c3fb08c100e622a821080634dec1204013806a01b40da803300261a6c01c81fd00f6159c018836522ea0cbc064825e806300cc009869b0062053c21e4031806200d403687b9039a1cfc0f684768063004c019826d03fa00c401dc73f03a600d2009c011007600cc01a806d0dc61cfc1978013019204f40398127051500ee17182b500a20b8c01a80330dc61cfc19780210f3a159c98f86490076030405f403b85c600d40e683f700660b8c01a81cd0dc61cfc21e83f504fe08d423b4033806a0774007803b008600d41718117006500ee19480810f0a10f424785070da203cc1718156806700ec0408785006500ee02380410e7200ea023c03509fe02ec28581a2808300ec0238040806b086410582b5034202ac01a805d010e1464378800f01ae029206fc58901be0f7418e819107950176371805c806b02ac01a820b01c7084c02e40a38032090c14281fc80eb0014205403580ea00d4071837480eb02ac03687b9010e1464073841b0146087c06981df0e221d443bc8075011a072400e8633035603b4121816e81db110c20b83c481cf01b405580870146087c04e83d8819f47f403440ab80da03bc043800f02aa033c01a81fd01560d8407c40ab806a02aa071c09d001d033e2c9809c80bb017428c40ab82aa096a052c20f01ce12bc21040a3812e042c2b5405d800a10f2027c05d0386028a025d31f0491008600580210155002e005804f009607f40ff80ce813f41bc108407f80f2105c20e404b8042047400580ed009e07f403f814d014a166402580fd0c8a027c00280f501c60fc40ad830725f216ea071c5990c8a120c19985ab01c503d62cc83e1039901fe02781fd001601fc28193d701e903f601080ed0c8a140c027800b000a07f498f80fd27ae022207ed31f013e02242cc931f0b560fcc071c483050e1d54408404b81da140c34f800b0042027c08e80050096038c18f859901f902961f980a481fb19140c989a52662444c00a84db283903b6281800b0e72076206ec065032502e66d08cc9025639b2027c00b00420474002829f009e0014010811d013e01b414f873f16ca00b428f8c4b17f20ac45b1404f8446222a005c0b9004204740058005009e01bc0fe40b9804202e42cc804f0396027c0168647034102e6027800b0042041c04f8239052a049414b404f87e6008408e8005032a0b3400581cb020a041c241804f0666120c20983f72075013e20d843d027e265434f8fe50f7e0f34032843520de1dc4100829d16ae19e49228145088100b68899408801700840e58005020e0ca40054021800a02e4016815d02ce10f406e804f03ea008400280b9005a05740b3810c80ff0fdc0e6402d800a00b40fa82e30172073439f83f703a500b601682e303b605d434980fc805b0b8c002802d009612140ed873f021900b6171802d0212076a016c0dd019e02e417180050a0a140427a833104ae16640e6931f038600b408f80ed00fe1cfc0e983f1065206bc3dd40eda63e005439580ec823f192420c91aa805b095c0e68599263e1924060822105ae18548d7877718c600b401380ed8e7e03b208bc1ed0399043639c843c817302e407ac005011201b40fe873f048102261f9812c804310f434f8021011103b60ed817f022a4f82037c06f04f102e607680b9009e01b406e80050212039401a843c81db013c28085ab02a502e602780dd05c603d405c80cf0e7e076a05cc04f01ea330c33980dd017200140368035037610f40ac819301da10941eb940081db001401a8193009e330c33a8079093a19bc0a98599235e03b41d9940907ee0fcc1f6838481eb013c06e80b905c6001428284f503ea086439f817f0c8a0cc40e980f5235e0fcca9940f583a6104c20140b9800a013c06e82e3017203d4282833104ae0b9439586710db205b42cc810d02fe43ac0bd8207004e17049f0410d809e02e4084c0dd01fb1cfc06740f583b6330c998934501e9033e00281f5019d02e602780dd000a02e4282815f19864d1403c40ed899a104c24140b9809e0374002843d066206540b282e503fa19c433b816d0652166460680b90115037634f8136819f10f403c804b04b1032606080a980b6046a044ccc3009610d2005c15d02ce10f434f8434800b00140448fa7053e0aec005806c81130014351814080ff4c7c32480dd0c2901de141826500d242fc06d4061823e01b2008c56700d900161fa801104d207f417180cd000a0064194807d03fa0fa40f1819f00370ad40344005800a03340e680cf00ee020c33182788033090c120401185c6004403f80190416006a028c3290f75) (ReplayFast.packedGroup 6 0x37c020818d0282010c09f814508ae05dc00a80ee802f010c0a482530416004c13486790cfe1f040f68177002a020401b4001800a058c10e815d02a204d405f8395041600041a381a88017005c0cd800b02ba0874105814f0879005e10581e7000e001401180ed023a005c09292350265008e0a5823a804300a40994017800e00140c9841b0d662412009c0130416058c0aa8149065e106c08e82b500120994002806903e602ec49084a50231004e10581370026005c36b812708f21ac4077800d002a058c0108269000a07b40bb81f2804305540b1820b026e0024094802f03fa02741f28cc3034e037a00bc009002605240aa8163041604dc11d8329023a054c0c0800d015e005c1d2820b0042008c34881b904ce0d1c126402385aa0d1c1a083451b4e02dc6d14021841604dc1d28023004a3b346d6833f06860082012c2af0d2206e46b84023801207f404e8cc306be1a4409d8d83095e3612010c2af1d6a02dc7724017874a005c04e805303fa008c0108f5f067e0d0c78f80b71f19008e2198da9174637041508db12226008a010c34705cd005e0048cc3002e0b9c1a38382802f36a46eb8d2f0d3a06e2009c0170416004c0fe8269004208ec0ae843c8043082c1fe9235026a04ca009c013053e0fa4079401f8e260612009c20b032604c4002830d02ae08ec0a88012802f082c077811f01ca02fc099401381620e541d7833f00010046034804d05060b8406d40098012007c00880e301ae004c00f82130022002407181ff05c600d40fe81c7030e005c03d8025237a029c5e08020804b004414440218386007c10980090022038c03a8331209600d406481ed0459005e008803505c6004c0e3801f0426061c0e186490012038c0ff81fd00ea0cc482585650042112c06480170459008600f80110012038c0ff8075042614642e780bd19ca0e7200bc01103da112a009c01f0022002407181ff00ea084c28c82e3006a004c0fe931f002e4cdc06181011b3e2e346c68d9d1b422e2c69281ad054a32946c780bd0059005e00f8213001200440718075066200d4083917701820082009c01f0426002400880e303fe412c28c82e3006a005ca6a80c30216004c02781170459004e01a80110012004a00bc01f0022002407181ff03fa084c03a8519006a005c0ac8565106204544a08025090e029c0454025803e004400480e303fe07f410980750a3205b4022808a802f007c10980090022038c03a833101820b8c01a80c30192046c033844a80130b8c00f8025006a00ac061800901d202a400b821304e203c40188093039a07f404885d508de040409e403181520284047807103fa070401881ed0a4900ae00b8329005602ac0048035006607f416481b707ee07340f88088806719141b2809300620cac0e183ef03da176429f91808013005c00f802b0066001427e827d032600ec0558039001100ee00b801f00660014109802b04fa064c0a586b1265204e427e850f004a09c400880e901e200d439680c30f460264056810900ca021c02540398d6200441f685a28067009400880350ad6157c14140258022005c00f8213005600d40e38187004a00cc01c800504ea03e40958189044e020a01cc14b032600e41fb93528067004400b801f042600ac0128035030e00cc09c807f03d6051a019c01f000a00940088035038e084c00b818701d203c4138856300561e8c019803900764604882805b0592029c101403b802200d400f81c70426005c07480f104e2158c012830b021e062c113803680670fbc0d34025802200d400f81c70426061c019801f01d203c400b82710ac600ac01d810d008e021c012830b07ee4c640134025803e00440288079000a009201dc01102520c72019c01f01d203c400b821304e2158c01580ab0f3e00cc00b801f01d200d4086808700a202a408d830b01b900ce01580a50156007c10980170022081400281fb000e4414823402b8022005c11d801f0425009e0f681928043129c644401785c6007c18b8011006a07fc0fe8017039a0084268806f106605644a04021803e00d400b81cd00420c1412580268043007c01a8017039a035c008808303fe07f418b802129aa030c0138861016a0a5a013c01f006a005c0e680d70022020c0ff81fd063e0c5c037828f01ee148c081402189a24d440374017803e07fc0fe831f062e004406b83ef07ea005c14b802118b2022a010c01f03fe0fbc008831f07ea005c14b82b501ae07f418b803529aa00840e1918103da022a010c23d2702118c0808d96803f00d400f81730022018c0108007058e0b041718011006a137c0e6828107760d2c2c9803d03c9008600f803500c605cc008800701420084073851880430044031801f0056164a00fc01100c6007c2b5802103da007c00880630ad60084050825a804300841718035039a01ca010c3630069007e01a83630022018c2c44013803e016404a4011806a00440fe812f00f600841b2825f0022008400981ed04b50086008803a8027004401a82230022031c01a401185c60fdc00980330022120c09780f1006a073401081230eea0b241994021806a0734097802102410046009850b006607fc138812f002203c40748021006a09a41f8805f017e02e4013811b039a11bc080854481730b340e68e6500ca15141a380b880bf004c019803507e2))) (q (ReplayFast.packedGroup 5 0x1617182830016036c0668005009a3eb400d400585c60a0c00580db000a086c08c801b0012004a002c00905c60a0c00680cb0226099400580010416001400a81190222003c2b0803f08da460200ac2f3111e218c44688690ab2186c267910109e21c2c36f823a800b0b8c1418001000a003408980010222003c0f0846f007e02342db401181fa08f2006c2e30012002c06d82650002082c141801101c205bc194807d056a01a43b080150232044411e800d0ab20f2200ac00900ed004e85f826480230024141800b01b6099410e82f3111a41d403582b5019d00360e480a2800b0014041400b85c6002c00683ef009a0ca403e8283088e0332006c00904ca044c00082e30506002c10581cf056a01a400682f3111a41d4008811904360444007812902de11bcad9803f09a90046004892104c9003e000820b043605c2006c009056a01a400082e30652003c024800c801f00240348113011a025c10b800d803e0462005c00105c6027c10583ef0032107a000c0010006192c0058143001a03d43b7400d856a0024005826502aa000c325800d002200142ac8048801b000c325818d000d002e10582b50006192c194800d001601a406d807d0ec6003c0268011232a152c07f8132801f0ad4001864b065200340c6817c801b002400082650006192c15a806907de090c07a811101fe105408c400b83da0524001864b0002090c07a8561000f0ca40be40058012001a001c2e3050500061058001001e05540b1814900060cbc05d80d880070414123823a8003082c000800502aa10f405d8002800f09942a78118800700241058001000a055421e841b02a6003402e800b0cf2000c661809d03fa309c0174003841600140b1800b0002055420d843d02a600740068329000e009c00987e703560edc1d28eb3214606dc094874903fa000c059401380120004002820b02aa10f402e81630836002c003859d0cf2054c194814d028e004c21980c50cae23ba009c43d0836054c00e8085210a00bc13181fd0252037c04e400b841600040028155087a106c0a9801d010a004c8718aad028d001e33c82c3184d00160028001001619fc2ce86790ce6082c1028021028603ac05d80090416081491a8193000e241466185d70ba6015438b8ce4800f082c0ab80f900ae03ea002c0010416057409a843c800300040028007000a005401282b5013a010c105816304a605540a481c9011a034c00b823b27fe0b8c0e480a304560fa40d34017841602ec00b8023065d009600a809d0086094c3378679002609fa011c6d70e5a0ec40964017841608a43d184950145005600b82b502aa058c002820b0252) (q (ReplayFast.packedGroup 3 0x41d400390f10b962d32003c009056a01a40038001001a0b8c0e6828304ca027c5fe804c800f0b8c00682b5000d00360058005001a0182005c00900da0002002c009056a01a4002800b02321c4c00783290309003e0048265056a01a400081b310de23940ad9305087e1124008400b800a002c006c00905c60a0c132800d05e5002e00482e3050609940028001038e070c00592b3001b223483a82b500d20ca41f7807d23fa036a005c3b105c60a0c32285db1fb20352002c00105c6061a000c0090016099406d82e30506000408c82b5217e01a2000c00904360014171828304ca00041058241010607f42ac809b03d1) (ReplayFast.packedGroup 1 0x1209940028119056a01a40008199082a000a002c009056a01a4005800500c2000400680cd05c6099414182f3111a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35345 : (runProg 6 (evenMask 217) (s35345,get4 s35345 0) p35345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h56 h64 h78 h87 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s35345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z660 109),(R Z4913 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1490 u30 30),(R Z6316 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),(R Z7193 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z164,Z3716,Z164,Z164⟩,⟨Z934,Z5296,Z934,Z934⟩,⟨Z1772,Z6614,Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4100,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1122,(R (R Z5712 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1980,Z6826,Z1980,Z1980⟩,⟨Z2782,(R Z7510 u122 122),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4573 u32 32) u56 56) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1267,Z6074,Z1267,Z1267⟩,⟨Z2092,(R (R Z7007 u30 30) u122 122),Z2092,Z2092⟩,⟨Z3163,(R Z7783 u30 30),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,(R (R Z5016 u32 32) u96 96),Z752,Z752⟩,⟨Z1513,Z6374,Z1513,Z1513⟩,⟨(R u45 Z2334 45),(R Z7294 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z187,Z3774,Z187,Z187⟩,⟨Z990,Z5383,Z990,Z990⟩,⟨(R u107 Z1818 107),Z6728,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R (R (R Z7390 u16 16) u116 116) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4192,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1138,(R (R Z5767 u32 32) u96 96),Z1138,Z1138⟩,⟨Z1996,(R Z6872 u122 122),Z1996,Z1996⟩,⟨Z2830,(R Z7564 u122 122),Z2830,Z2830⟩⟩,⟨⟨Z495,Z4624,Z495,Z495⟩,⟨Z1305,Z6148,Z1305,Z1305⟩,⟨Z2155,(R Z7065 u16 16),Z2155,Z2155⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z825 u78 78),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u23 Z1583 23),(R Z6442 u122 122),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7314 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1021,(R (R Z5472 u32 32) u96 96),Z1021,Z1021⟩,⟨Z1876,(R (R Z6770 u16 16) u30 30),Z1876,Z1876⟩,⟨(R (R Z2654 u56 56) u60 60),Z7420,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z380,Z4338,Z380,Z380⟩,⟨(R u23 Z1155 23),Z5790,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2043,(R (R Z6923 u16 16) u30 30),Z2043,Z2043⟩,⟨(R Z2889 u116 116),(R (R Z7625 u116 116) u122 122),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4774 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1347 92),(R Z6226 u122 122),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2218 43),(R Z7113 u116 116),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z904,(R (R Z5198 u32 32) u96 96),Z904,Z904⟩,⟨(R (R Z1622 u87 87) u96 96),Z6522,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2492 49),(R (R Z7334 u16 16) u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z272,Z3882,Z272,Z272⟩,⟨(R Z1091 u87 87),Z5626,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1949,(R Z6797 u30 30),Z1949,Z1949⟩,⟨Z2742,(R (R Z7459 u30 30) u122 122),Z2742,Z2742⟩⟩,⟨⟨Z396,(R (R Z4516 u32 32) u96 96),Z396,Z396⟩,⟨(R u23 Z1202 23),Z5978,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z2072 u56 56),Z6952,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3018 43),(R (R Z7680 u116 116) u122 122),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4859 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1397,(R Z6266 u16 16),Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R Z7164 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4927 u32 32) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1494,Z6326,Z1494,Z1494⟩,⟨(R u109 Z2322 109),Z7227,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3741,Z172,Z172⟩,⟨Z956,Z5346,Z956,Z956⟩,⟨Z1777,Z6638,Z1777,Z1777⟩,⟨Z2522,(R (R (R Z7368 u16 16) u30 30) u122 122),Z2522,Z2522⟩⟩,⟨⟨Z328,(R Z4124 u78 78),Z328,Z328⟩,⟨Z1126,(R (R Z5753 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1984,(R Z6849 u30 30),Z1984,Z1984⟩,⟨Z2786,Z7519,Z2786,Z2786⟩⟩,⟨⟨Z463,(R (R Z4582 u32 32) u96 96),Z463,Z463⟩,⟨Z1278,Z6102,Z1278,Z1278⟩,⟨Z2096,(R Z7037 u16 16),Z2096,Z2096⟩,⟨(R u128 Z3198 128),(R Z7791 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z764,Z5023,Z764,Z764⟩,⟨Z1517,Z6386,Z1517,Z1517⟩,⟨(R u45 Z2338 45),(R Z7299 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z191,Z3799,Z191,Z191⟩,⟨Z996,(R Z5404 u56 56),Z996,Z996⟩,⟨(R u107 Z1830 107),Z6736,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),Z7399,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,(R (R Z4214 u32 32) u96 96),Z357,Z357⟩,⟨Z1142,(R (R Z5772 u32 32) u96 96),Z1142,Z1142⟩,⟨Z2017,Z6889,Z2017,Z2017⟩,⟨(R Z2837 u87 87),(R Z7576 u122 122),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4680 u56 56),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,Z6160,Z1316,Z1316⟩,⟨Z2178,(R Z7077 u116 116),Z2178,Z2178⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R Z5151 u32 32) u78 78) u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u23 Z1587 23),(R Z6460 u30 30),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7318 u16 16) u122 122),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R u92 Z1029 92),(R (R Z5588 u32 32) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R Z1888 u108 108) u116 116),(R Z6776 u16 16),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u49 Z2694 49),Z7428,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,(R (R Z4473 u32 32) u96 96),Z384,Z384⟩,⟨(R u23 Z1159 23),(R Z5819 u56 56),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2048,(R (R Z6927 u16 16) u116 116),Z2048,Z2048⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z7652 u30 30),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R u107 Z551 107),Z4791,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1371,(R Z6240 u16 16),Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R Z7139 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z920,(R (R Z5212 u32 32) u96 96),Z920,Z920⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6574 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z7338 u16 16) u116 116),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨Z1096,(R (R Z5663 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1956,Z6803,Z1956,Z1956⟩,⟨Z2759,Z7471,Z2759,Z2759⟩⟩,⟨⟨Z400,(R (R Z4556 u32 32) u96 96),Z400,Z400⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5994 u30 30),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2079,(R Z6969 u122 122),Z2079,Z2079⟩,⟨(R u45 Z3125 45),(R Z7710 u122 122),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4863 u32 32) u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z6276 u16 16) u116 116),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2300 45),(R Z7174 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4956 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1499,Z6338,Z1499,Z1499⟩,⟨(R u109 Z2326 109),(R Z7236 u122 122),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,⟨Z972,(R (R Z5373 u32 32) u96 96),Z972,Z972⟩,⟨Z1781,Z6690,Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z7374 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z335,(R (R (R Z4152 u32 32) u78 78) u96 96),Z335,Z335⟩,⟨Z1130,(R (R (R Z5757 u32 32) u56 56) u96 96),Z1130,Z1130⟩,⟨Z1988,(R Z6853 u30 30),Z1988,Z1988⟩,⟨(R u23 Z2805 23),(R Z7535 u30 30),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z475,(R (R Z4587 u32 32) u96 96),Z475,Z475⟩,⟨Z1287,Z6112,Z1287,Z1287⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3209 u122 122),(R (R Z7846 u116 116) u122 122),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z774,(R Z5080 u78 78),Z774,Z774⟩,⟨Z1554,Z6406,Z1554,Z1554⟩,⟨(R u109 Z2358 109),(R Z7303 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1005,(R (R Z5454 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1850,Z6745,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z7405,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z4224,Z365,Z365⟩,⟨Z1146,(R (R Z5777 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2022,Z6898,Z2022,Z2022⟩,⟨Z2869,(R Z7599 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R Z510 u78 78),(R Z4720 u56 56),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),Z6178,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z7090 u116 116),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R Z6486 u122 122),Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7324 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨(R u23 Z1044 23),(R (R Z5610 u32 32) u96 96),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u45 Z1904 45),Z6782,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),(R Z7435 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z388,Z4480,Z388,Z388⟩,⟨(R u23 Z1163 23),Z5862,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2053,Z6933,Z2053,Z2053⟩,⟨Z2964,(R Z7656 u30 30),Z2964,Z2964⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4803 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1384 u28 28),(R Z6248 u16 16),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2234 107),(R (R Z7143 u30 30) u122 122),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3351⟩⟩,⟨⟨⟨Z147,Z3686,Z147,Z147⟩,⟨Z926,(R (R Z5268 u32 32) u96 96),Z926,Z926⟩,⟨Z1731,(R (R Z6584 u30 30) u116 116),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z4056,Z292,Z292⟩,⟨Z1102,(R (R Z5667 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1967,Z6811,Z1967,Z1967⟩,⟨Z2772,Z7490,Z2772,Z2772⟩⟩,⟨⟨Z404,(R (R Z4562 u32 32) u96 96),Z404,Z404⟩,⟨Z1246,(R Z6012 u116 116),Z1246,Z1246⟩,⟨Z2084,Z6979,Z2084,Z2084⟩,⟨(R u109 Z3141 109),(R Z7770 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z618,Z4870,Z618,Z618⟩,⟨(R u92 Z1453 92),(R (R Z6288 u16 16) u122 122),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2309 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z5012 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1506,Z6358,Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R (R Z7263 u30 30) u122 122),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨(R Z985 u87 87),(R (R Z5377 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1792 43),Z6719,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),(R Z7385 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,(R Z4172 u78 78),Z348,Z348⟩,⟨Z1134,(R (R Z5762 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1992,Z6863,Z1992,Z1992⟩,⟨Z2818,(R Z7552 u116 116),Z2818,Z2818⟩⟩,⟨⟨Z484,Z4600,Z484,Z484⟩,⟨Z1299,(R Z6134 u30 30),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,(R (R (R Z5092 u32 32) u78 78) u96 96),Z810,Z810⟩,⟨(R (R Z1569 u78 78) u96 96),Z6426,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R Z2381 u78 78),(R Z7308 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1016,(R (R Z5467 u32 32) u96 96),Z1016,Z1016⟩,⟨Z1859,(R Z6765 u16 16),Z1859,Z1859⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7414 u30 30),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4252,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1151 23),(R (R Z5782 u32 32) u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2034,(R Z6918 u16 16),Z2034,Z2034⟩,⟨(R u128 Z2880 128),(R (R Z7603 u30 30) u122 122),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4747 u56 56),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1338,(R Z6198 u30 30),Z1338,Z1338⟩,⟨(R u43 Z2213 43),Z7103,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z6506,Z1614,Z1614⟩,⟨(R u128 Z2481 128),(R Z7328 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z1076,(R (R Z5615 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z6790,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7455 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z4512,Z392,Z392⟩,⟨(R u23 Z1167 23),(R Z5966 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2060,Z6939,Z2060,Z2060⟩,⟨Z2971,(R Z7673 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R Z587 u16 16),(R Z4834 u56 56),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1389 92),(R (R Z6258 u16 16) u30 30),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z7155,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,Z3375⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨Z930,(R (R Z5272 u32 32) u96 96),Z930,Z930⟩,⟨Z1756,(R (R Z6594 u30 30) u122 122),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z7350 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4082 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1111,(R (R Z5708 u32 32) u96 96),Z1111,Z1111⟩,⟨Z1973,(R Z6820 u30 30),Z1973,Z1973⟩,⟨Z2776,(R Z7503 u30 30),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4569 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z6040 u16 16),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2088,(R Z7003 u30 30),Z2088,Z2088⟩,⟨(R u109 Z3150 109),(R (R Z7777 u30 30) u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4887,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 Z1460 92) u96 96),Z6302,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u109 Z2313 109),(R (R Z7183 u16 16) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z663 109),(R Z4915 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1491 u30 30),Z6318,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2319 109),Z7194,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z165,Z3721,Z165,Z165⟩,⟨(R u23 Z941 23),(R (R Z5317 u32 32) u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1774,Z6618,Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,(R Z4108 u56 56),Z309,Z309⟩,⟨Z1123,(R (R (R Z5713 u32 32) u56 56) u96 96),Z1123,Z1123⟩,⟨Z1981,(R Z6830 u30 30),Z1981,Z1981⟩,⟨Z2783,(R Z7513 u30 30),Z2783,Z2783⟩⟩,⟨⟨Z455,(R (R (R Z4574 u32 32) u56 56) u96 96),Z455,Z455⟩,⟨Z1270,Z6078,Z1270,Z1270⟩,⟨Z2093,Z7019,Z2093,Z2093⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7784 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z753,(R (R (R Z5017 u32 32) u56 56) u96 96),Z753,Z753⟩,⟨Z1514,Z6378,Z1514,Z1514⟩,⟨(R u45 Z2335 45),(R Z7295 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z188,Z3793,Z188,Z188⟩,⟨Z992,Z5384,Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z6729 u122 122),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R Z7392 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z4206,Z353,Z353⟩,⟨Z1139,(R (R Z5768 u32 32) u96 96),Z1139,Z1139⟩,⟨Z2006,(R Z6875 u116 116),Z2006,Z2006⟩,⟨Z2834,Z7567,Z2834,Z2834⟩⟩,⟨⟨Z500,(R Z4636 u56 56),Z500,Z500⟩,⟨Z1306,(R Z6150 u116 116),Z1306,Z1306⟩,⟨Z2175,Z7068,Z2175,Z2175⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R Z5148 u32 32) u78 78) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1584,Z6450,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7315 u16 16) u116 116),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1023 92),Z5473,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6771 u16 16),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨Z2681,Z7423,Z2681,Z2681⟩⟩,⟨⟨Z381,(R (R Z4430 u32 32) u96 96),Z381,Z381⟩,⟨(R u23 Z1156 23),(R Z5792 u56 56),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2044,(R Z6924 u16 16),Z2044,Z2044⟩,⟨Z2893,(R Z7638 u116 116),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z545 107),Z4782,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1350,(R Z6234 u16 16),Z1350,Z1350⟩,⟨(R u43 Z2219 43),Z7125,(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z5199,Z906,Z906⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6526 u122 122),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2495 49),(R Z7335 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z273,Z3883,Z273,Z273⟩,⟨Z1093,Z5641,Z1093,Z1093⟩,⟨Z1950,Z6798,Z1950,Z1950⟩,⟨Z2743,(R Z7463 u116 116),Z2743,Z2743⟩⟩,⟨⟨Z397,(R Z4540 u56 56),Z397,Z397⟩,⟨(R u23 Z1204 23),Z5982,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2076,Z6960,Z2076,Z2076⟩,⟨(R u45 Z3108 45),(R Z7685 u122 122),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4860 u32 32) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1412 u123 123),(R Z6270 u16 16),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u43 Z2249 43),Z7167,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R (R Z4942 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1496,(R Z6330 u116 116),Z1496,Z1496⟩,⟨(R u109 Z2323 109),(R Z7229 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,⟨Z960,(R (R Z5353 u32 32) u96 96),Z960,Z960⟩,⟨Z1778,Z6642,Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R Z7371 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z330,(R Z4142 u78 78),Z330,Z330⟩,⟨Z1127,(R (R Z5754 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1985,(R Z6850 u30 30),Z1985,Z1985⟩,⟨Z2787,(R Z7532 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z470,(R (R Z4584 u32 32) u96 96),Z470,Z470⟩,⟨Z1279,(R Z6106 u16 16),Z1279,Z1279⟩,⟨Z2099,(R Z7044 u30 30),Z2099,Z2099⟩,⟨(R u128 Z3199 128),(R (R Z7792 u30 30) u122 122),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z767,(R (R (R Z5063 u32 32) u78 78) u96 96),Z767,Z767⟩,⟨Z1518,Z6390,Z1518,Z1518⟩,⟨(R u45 Z2339 45),(R Z7300 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z192,Z3800,Z192,Z192⟩,⟨Z999,(R (R Z5433 u32 32) u96 96),Z999,Z999⟩,⟨Z1833,(R Z6739 u30 30),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7400,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,(R (R Z4215 u32 32) u96 96),Z359,Z359⟩,⟨Z1143,(R (R Z5773 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2018,(R Z6892 u30 30),Z2018,Z2018⟩,⟨(R Z2838 u87 87),(R Z7583 u116 116),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),Z4692,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1317,(R Z6162 u122 122),Z1317,Z1317⟩,⟨Z2199,Z7078,Z2199,Z2199⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5152 u32 32) u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,(R Z6474 u116 116),Z1588,Z1588⟩,⟨Z2435,(R Z7320 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u92 Z1032 92),(R (R Z5598 u32 32) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R (R Z1889 u108 108) u116 116),(R (R Z6777 u16 16) u122 122),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R u113 Z2708 113),(R Z7429 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,(R (R Z4474 u32 32) u96 96),Z385,Z385⟩,⟨(R u23 Z1160 23),(R Z5828 u56 56),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2049,(R Z6928 u16 16),Z2049,Z2049⟩,⟨Z2952,(R Z7653 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z554 107),Z4792,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1381 u28 28),(R Z6242 u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2224 43),(R (R Z7140 u30 30) u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,(R (R Z5237 u32 32) u96 96),Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6576 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2502 49),(R Z7339 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,(R (R Z4010 u32 32) u96 96),Z285,Z285⟩,⟨Z1098,(R (R Z5664 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1959,Z6806,Z1959,Z1959⟩,⟨Z2763,(R Z7474 u116 116),Z2763,Z2763⟩⟩,⟨⟨Z401,(R (R Z4557 u32 32) u96 96),Z401,Z401⟩,⟨Z1239,(R Z5996 u30 30),Z1239,Z1239⟩,⟨Z2080,(R Z6973 u30 30),Z2080,Z2080⟩,⟨(R u109 Z3134 109),(R Z7718 u116 116),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4864 u32 32) u56 56) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1447 92),(R Z6278 u16 16),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2301 45),(R Z7175 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,(R (R Z4981 u32 32) u96 96),Z724,Z724⟩,⟨Z1500,(R Z6342 u122 122),Z1500,Z1500⟩,⟨(R u109 Z2327 109),(R Z7239 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨Z982,(R (R Z5374 u32 32) u96 96),Z982,Z982⟩,⟨Z1782,Z6713,Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R (R Z7375 u16 16) u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z341,(R Z4156 u78 78),Z341,Z341⟩,⟨Z1131,(R (R Z5759 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1989,(R (R Z6854 u30 30) u122 122),Z1989,Z1989⟩,⟨(R u23 Z2807 23),(R Z7536 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z476,(R (R Z4588 u32 32) u96 96),Z476,Z476⟩,⟨Z1292,Z6114,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z775,(R Z5081 u78 78),Z775,Z775⟩,⟨Z1563,(R Z6414 u30 30),Z1563,Z1563⟩,⟨(R u109 Z2360 109),(R Z7304 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1008,(R (R Z5464 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1853,(R Z6748 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7406 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4232,Z366,Z366⟩,⟨Z1147,(R (R Z5778 u32 32) u96 96),Z1147,Z1147⟩,⟨Z2025,(R Z6901 u16 16),Z2025,Z2025⟩,⟨(R u128 Z2874 128),(R (R Z7600 u30 30) u116 116),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4732,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1334 92),Z6182,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R (R Z2205 u108 108) u122 122),Z7091,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1592 23),(R Z6488 u122 122),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7325 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u23 Z1045 23),(R (R Z5611 u32 32) u96 96),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u109 Z1918 109),(R Z6784 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7436,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,Z4490,Z389,Z389⟩,⟨(R u23 Z1164 23),(R Z5890 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2054,Z6934,Z2054,Z2054⟩,⟨Z2965,(R Z7657 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z559,Z4805,Z559,Z559⟩,⟨(R Z1385 u28 28),(R Z6250 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2235 107),Z7148,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3352⟩⟩,⟨⟨⟨Z149,Z3690,Z149,Z149⟩,⟨Z927,(R (R Z5269 u32 32) u96 96),Z927,Z927⟩,⟨Z1742,(R Z6586 u30 30),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z7345 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4072,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R (R (R Z5668 u32 32) u56 56) u96 96),Z1105,Z1105⟩,⟨Z1968,Z6812,Z1968,Z1968⟩,⟨Z2773,(R Z7492 u30 30),Z2773,Z2773⟩⟩,⟨⟨Z405,(R (R Z4564 u32 32) u96 96),Z405,Z405⟩,⟨(R (R Z1248 u87 87) u96 96),Z6014,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2085,Z6986,Z2085,Z2085⟩,⟨(R u109 Z3143 109),(R (R Z7771 u30 30) u116 116),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4872 u56 56),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z6294,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2310 45),(R Z7180 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R (R Z5013 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1507,(R Z6366 u30 30),Z1507,Z1507⟩,⟨(R u45 Z2331 45),Z7269,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z184,Z3765,Z184,Z184⟩,⟨Z986,(R (R (R Z5378 u32 32) u56 56) u96 96),Z986,Z986⟩,⟨(R u43 Z1793 43),Z6720,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2531 49),(R (R Z7386 u16 16) u122 122),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4176 u56 56) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1135,(R (R Z5763 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1993,(R Z6869 u116 116),Z1993,Z1993⟩,⟨Z2819,Z7554,Z2819,Z2819⟩⟩,⟨⟨Z485,(R Z4608 u56 56),Z485,Z485⟩,⟨Z1301,Z6138,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z812,(R (R (R Z5117 u32 32) u78 78) u96 96),Z812,Z812⟩,⟨(R Z1570 u78 78),(R Z6430 u116 116),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7309 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1017 92),(R (R Z5468 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1864,(R Z6766 u16 16),Z1864,Z1864⟩,⟨(R Z2651 u56 56),Z7416,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4318,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1152 23),(R (R (R Z5784 u32 32) u56 56) u96 96),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2035,(R Z6919 u16 16),Z2035,Z2035⟩,⟨(R u128 Z2881 128),Z7612,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1339,Z6202,Z1339,Z1339⟩,⟨(R u43 Z2214 43),Z7104,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,(R Z5185 u78 78),Z883,Z883⟩,⟨Z1617,Z6510,Z1617,Z1617⟩,⟨(R Z2483 u108 108),(R Z7329 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z1077,(R (R Z5616 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z6793,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z7456 u30 30) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z393,(R (R Z4513 u32 32) u96 96),Z393,Z393⟩,⟨(R u23 Z1168 23),Z5970,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2062,Z6943,Z2062,Z2062⟩,⟨(R u43 Z3011 43),Z7675,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4839 u32 32) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),(R (R Z6260 u16 16) u30 30),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2243 43),(R Z7158 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3378⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨Z931,(R (R (R Z5273 u32 32) u56 56) u96 96),Z931,Z931⟩,⟨Z1768,(R (R Z6596 u30 30) u122 122),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z7351 u16 16) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4083 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,(R (R Z5709 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1975,Z6821,Z1975,Z1975⟩,⟨Z2779,Z7504,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4570 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1253 u96 96),Z6050,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2089,(R (R Z7004 u30 30) u116 116),Z2089,Z2089⟩,⟨(R u109 Z3151 109),(R Z7778 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4894 u56 56),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z6304,Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R Z7184 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R Z4916 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1492,Z6320,Z1492,Z1492⟩,⟨(R u109 Z2320 109),(R Z7218 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z166,Z3733,Z166,Z166⟩,⟨(R u23 Z953 23),(R (R Z5342 u32 32) u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1775,(R Z6622 u122 122),Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4116,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1124,(R (R Z5715 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1982,Z6833,Z1982,Z1982⟩,⟨Z2784,Z7516,Z2784,Z2784⟩⟩,⟨⟨Z459,(R (R (R Z4575 u32 32) u56 56) u96 96),Z459,Z459⟩,⟨Z1275,Z6086,Z1275,Z1275⟩,⟨Z2094,Z7024,Z2094,Z2094⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7787 u30 30) u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z755,(R (R Z5019 u32 32) u96 96),Z755,Z755⟩,⟨Z1515,(R Z6382 u116 116),Z1515,Z1515⟩,⟨(R u45 Z2336 45),(R Z7296 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z189,Z3794,Z189,Z189⟩,⟨Z993,Z5391,Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z6732 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R Z7393 u16 16) u122 122),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z354,Z4208,Z354,Z354⟩,⟨Z1140,(R (R Z5769 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2008,(R Z6885 u16 16),Z2008,Z2008⟩,⟨(R Z2835 u87 87),(R Z7569 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z501,Z4648,Z501,Z501⟩,⟨Z1307,Z6154,Z1307,Z1307⟩,⟨Z2176,(R Z7073 u30 30),Z2176,Z2176⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5149 u32 32) u78 78) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1585,Z6452,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7316 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1026 92),Z5475,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1885 u108 108),(R Z6773 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7425 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z382,(R (R Z4431 u32 32) u96 96),Z382,Z382⟩,⟨(R u23 Z1157 23),Z5794,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2046,(R Z6925 u16 16),Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z7640,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4783,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1358 u122 122),(R Z6236 u16 16),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u43 Z2221 43),(R Z7137 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z907,(R Z5204 u56 56),Z907,Z907⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6570 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R Z7336 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨(R Z1094 u87 87),(R (R Z5653 u32 32) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1953,Z6800,Z1953,Z1953⟩,⟨Z2754,Z7465,Z2754,Z2754⟩⟩,⟨⟨Z398,Z4552,Z398,Z398⟩,⟨(R u23 Z1207 23),Z5984,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2077,(R Z6962 u30 30),Z2077,Z2077⟩,⟨(R u45 Z3115 45),(R Z7697 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4861 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1441 92),(R Z6272 u16 16),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2251 43),(R Z7170 u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4946,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1497,(R Z6332 u116 116),Z1497,Z1497⟩,⟨(R u109 Z2324 109),Z7232,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨Z970,Z5362,Z970,Z970⟩,⟨Z1779,Z6658,Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R (R Z7372 u16 16) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z331,(R Z4144 u78 78),Z331,Z331⟩,⟨Z1128,(R (R Z5755 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1986,(R (R Z6851 u30 30) u116 116),Z1986,Z1986⟩,⟨(R u23 Z2802 23),(R Z7533 u30 30),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z471,(R (R Z4585 u32 32) u96 96),Z471,Z471⟩,⟨Z1281,(R Z6108 u16 16),Z1281,Z1281⟩,⟨Z2100,(R Z7053 u16 16),Z2100,Z2100⟩,⟨(R u128 Z3200 128),(R Z7809 u116 116),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z772,(R Z5066 u78 78),Z772,Z772⟩,⟨Z1550,(R Z6394 u122 122),Z1550,Z1550⟩,⟨(R u109 Z2356 109),(R Z7301 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z193,Z3810,Z193,Z193⟩,⟨Z1001,Z5435,Z1001,Z1001⟩,⟨Z1837,Z6742,Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R Z7402 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,(R (R Z4216 u32 32) u96 96),Z360,Z360⟩,⟨Z1144,(R (R Z5774 u32 32) u96 96),Z1144,Z1144⟩,⟨Z2020,Z6895,Z2020,Z2020⟩,⟨(R Z2839 u87 87),(R Z7597 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z508 u78 78),Z4704,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1327,(R Z6170 u16 16),Z1327,Z1327⟩,⟨(R (R Z2202 u108 108) u122 122),Z7079,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5153 u32 32) u56 56) u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1589 23),(R Z6476 u116 116),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2456 u64 64),(R Z7321 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨(R Z1038 u116 116),(R (R Z5608 u32 32) u96 96),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1890,Z6779,Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z7431,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z386,(R (R Z4475 u32 32) u96 96),Z386,Z386⟩,⟨(R u23 Z1161 23),Z5830,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2050,(R Z6929 u16 16),Z2050,Z2050⟩,⟨Z2953,(R Z7654 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u107 Z556 107),Z4793,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1382 u28 28),(R Z6244 u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2225 43),(R Z7141 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3328⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,⟨Z922,(R (R Z5248 u32 32) u96 96),Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6577 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7340 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,(R (R Z4012 u32 32) u96 96),Z286,Z286⟩,⟨Z1099,(R (R Z5665 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1962,(R Z6809 u30 30),Z1962,Z1962⟩,⟨Z2764,Z7476,Z2764,Z2764⟩⟩,⟨⟨Z402,(R (R Z4558 u32 32) u96 96),Z402,Z402⟩,⟨Z1240,Z6002,Z1240,Z1240⟩,⟨Z2081,Z6975,Z2081,Z2081⟩,⟨(R u109 Z3137 109),(R Z7724 u116 116),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4866 u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z6282 u16 16),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u45 Z2305 45),(R Z7176 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z4992 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1501,Z6350,Z1501,Z1501⟩,⟨(R u109 Z2328 109),Z7240,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R Z983 u87 87),(R (R Z5375 u32 32) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1784,(R Z6715 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z7379 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z344,(R Z4166 u78 78),Z344,Z344⟩,⟨Z1132,(R (R Z5760 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1990,Z6857,Z1990,Z1990⟩,⟨Z2815,(R (R Z7537 u30 30) u122 122),Z2815,Z2815⟩⟩,⟨⟨Z478,Z4592,Z478,Z478⟩,⟨Z1293,Z6118,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7059 u16 16) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z776,(R Z5083 u78 78),Z776,Z776⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6416 u30 30),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2361 109),(R (R Z7305 u16 16) u122 122),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1010 u28 28),(R (R Z5465 u32 32) u96 96),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1856,Z6758,Z1856,Z1856⟩,⟨(R (R Z2626 u116 116) u123 123),Z7408,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z369,(R Z4240 u56 56),Z369,Z369⟩,⟨(R u23 Z1149 23),(R (R (R Z5779 u32 32) u56 56) u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2028,(R Z6908 u30 30),Z2028,Z2028⟩,⟨(R u128 Z2875 128),(R Z7601 u30 30),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z512,(R (R Z4741 u32 32) u96 96),Z512,Z512⟩,⟨(R u92 Z1335 92),Z6186,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2210 43),Z7092,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5159 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,(R Z6498 u30 30),Z1610,Z1610⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7326 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3876,Z265,Z265⟩,⟨(R u23 Z1057 23),(R (R Z5612 u32 32) u96 96),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1924 109),Z6787,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7439 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z390,Z4492,Z390,Z390⟩,⟨(R u23 Z1165 23),Z5958,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2056,Z6935,Z2056,Z2056⟩,⟨(R Z2968 u60 60),(R (R Z7658 u30 30) u122 122),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z565,(R Z4809 u56 56),Z565,Z565⟩,⟨(R u92 Z1387 92),(R Z6252 u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2237 107),Z7152,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3357⟩⟩,⟨⟨⟨Z155,Z3691,Z155,Z155⟩,⟨Z928,(R (R Z5270 u32 32) u96 96),Z928,Z928⟩,⟨Z1754,(R Z6588 u30 30),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z7347 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4076,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,(R (R Z5670 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1970,(R Z6813 u116 116),Z1970,Z1970⟩,⟨Z2774,(R Z7499 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4566 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z6022 u122 122),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z2086,(R Z7001 u30 30),Z2086,Z2086⟩,⟨(R u109 Z3145 109),(R Z7772 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4879 u56 56),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6296,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2311 45),(R Z7181 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R (R Z5014 u32 32) u96 96),Z750,Z750⟩,⟨Z1509,Z6369,Z1509,Z1509⟩,⟨(R u45 Z2332 45),(R Z7270 u122 122),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z185,Z3767,Z185,Z185⟩,⟨(R Z988 u87 87),(R (R Z5380 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1807,(R Z6722 u30 30),Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R (R Z7388 u16 16) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4184 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1136,(R (R (R Z5764 u32 32) u56 56) u96 96),Z1136,Z1136⟩,⟨Z1994,Z6870,Z1994,Z1994⟩,⟨Z2821,(R Z7555 u122 122),Z2821,Z2821⟩⟩,⟨⟨Z488,Z4616,Z488,Z488⟩,⟨Z1302,Z6142,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7063 u16 16) u116 116),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,(R (R (R Z5128 u32 32) u78 78) u96 96),Z821,Z821⟩,⟨(R (R Z1571 u78 78) u96 96),Z6434,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7311 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1018,(R (R (R Z5469 u32 32) u56 56) u96 96),Z1018,Z1018⟩,⟨Z1867,(R Z6767 u16 16),Z1867,Z1867⟩,⟨(R Z2652 u60 60),Z7417,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4330 u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1153 23),(R (R (R Z5785 u32 32) u56 56) u96 96),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2038,(R Z6920 u16 16),Z2038,Z2038⟩,⟨Z2882,(R Z7613 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z531 43),(R Z4763 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1344 92),(R Z6214 u116 116),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2216 43),(R Z7109 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,(R Z5186 u78 78),Z894,Z894⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6514 u116 116),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2490 49),(R (R Z7330 u16 16) u122 122),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R Z1089 u87 87),Z5617,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1939,Z6794,Z1939,Z1939⟩,⟨Z2731,(R Z7457 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z394,(R (R Z4514 u32 32) u96 96),Z394,Z394⟩,⟨(R u23 Z1173 23),Z5972,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2064,(R Z6944 u122 122),Z2064,Z2064⟩,⟨(R u43 Z3015 43),(R Z7676 u122 122),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4848,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1392 92),(R Z6262 u16 16),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2244 43),Z7160,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3380⟩⟩,⟨⟨⟨Z161,Z3713,Z161,Z161⟩,⟨Z932,(R (R Z5275 u32 32) u96 96),Z932,Z932⟩,⟨Z1769,Z6606,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4084 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1116 u30 30),(R (R Z5710 u32 32) u96 96),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1976,Z6823,Z1976,Z1976⟩,⟨Z2780,Z7506,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4571 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R Z6066 u30 30),Z1254,Z1254⟩,⟨Z2090,(R Z7005 u30 30),Z2090,Z2090⟩,⟨Z3153,(R Z7779 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1477,Z6306,Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R (R Z7186 u16 16) u122 122),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z665 u78 78),(R Z4920 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1493,Z6322,Z1493,Z1493⟩,⟨(R u109 Z2321 109),Z7224,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z167,Z3735,Z167,Z167⟩,⟨(R u23 Z954 23),Z5344,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1776,Z6630,Z1776,Z1776⟩,⟨(R u113 Z2521 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4120,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1125,(R (R Z5716 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1983,(R Z6834 u116 116),Z1983,Z1983⟩,⟨Z2785,(R Z7517 u116 116),Z2785,Z2785⟩⟩,⟨⟨Z460,(R (R (R Z4576 u32 32) u56 56) u96 96),Z460,Z460⟩,⟨Z1276,(R Z6094 u122 122),Z1276,Z1276⟩,⟨Z2095,(R Z7025 u122 122),Z2095,Z2095⟩,⟨(R u128 Z3186 128),(R (R Z7788 u30 30) u116 116),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,(R (R Z5020 u32 32) u96 96),Z758,Z758⟩,⟨Z1516,(R Z6384 u116 116),Z1516,Z1516⟩,⟨(R u45 Z2337 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z190,Z3795,Z190,Z190⟩,⟨Z995,Z5398,Z995,Z995⟩,⟨(R u107 Z1828 107),Z6733,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z7398,Z2575,Z2575⟩⟩,⟨⟨Z356,(R (R Z4213 u32 32) u96 96),Z356,Z356⟩,⟨Z1141,(R (R (R Z5770 u32 32) u56 56) u96 96),Z1141,Z1141⟩,⟨Z2012,Z6886,Z2012,Z2012⟩,⟨(R Z2836 u87 87),Z7572,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z505,Z4676,Z505,Z505⟩,⟨Z1315,Z6158,Z1315,Z1315⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z828 u96 96),(R (R (R Z5150 u32 32) u78 78) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u23 Z1586 23),(R Z6458 u30 30),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7317 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1027,Z5482,Z1027,Z1027⟩,⟨(R (R Z1887 u108 108) u116 116),(R (R Z6774 u16 16) u116 116),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u49 Z2688 49),Z7426,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z383,(R (R Z4432 u32 32) u96 96),Z383,Z383⟩,⟨(R u23 Z1158 23),(R Z5807 u56 56),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2047,(R Z6926 u16 16),Z2047,Z2047⟩,⟨(R u113 Z2937 113),(R Z7641 u122 122),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4789 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,(R Z6238 u16 16),Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R Z7138 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z5207,Z908,Z908⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6573 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),(R Z7337 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1095,Z5661,Z1095,Z1095⟩,⟨Z1955,(R Z6801 u116 116),Z1955,Z1955⟩,⟨(R Z2757 u56 56),(R Z7466 u122 122),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z399,(R (R Z4554 u32 32) u96 96),Z399,Z399⟩,⟨Z1213,Z5986,Z1213,Z1213⟩,⟨Z2078,Z6964,Z2078,Z2078⟩,⟨(R u45 Z3121 45),(R (R Z7703 u30 30) u122 122),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z602,(R (R Z4862 u32 32) u96 96),Z602,Z602⟩,⟨(R u92 Z1442 92),(R (R Z6274 u16 16) u116 116),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2299 45),(R Z7173 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4948 u56 56),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1498,Z6334,Z1498,Z1498⟩,⟨(R u109 Z2325 109),Z7235,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨Z971,(R (R Z5363 u32 32) u96 96),Z971,Z971⟩,⟨Z1780,(R (R Z6682 u116 116) u122 122),Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R Z7373 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z333,(R (R (R Z4150 u32 32) u78 78) u96 96),Z333,Z333⟩,⟨Z1129,(R (R Z5756 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1987,(R Z6852 u30 30),Z1987,Z1987⟩,⟨Z2804,(R (R Z7534 u30 30) u116 116),Z2804,Z2804⟩⟩,⟨⟨Z472,(R (R Z4586 u32 32) u96 96),Z472,Z472⟩,⟨Z1286,Z6110,Z1286,Z1286⟩,⟨Z2101,(R Z7054 u16 16),Z2101,Z2101⟩,⟨Z3204,(R (R Z7835 u116 116) u122 122),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z773,(R (R (R Z5078 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1552,Z6402,Z1552,Z1552⟩,⟨(R u109 Z2357 109),(R (R Z7302 u16 16) u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z194,Z3811,Z194,Z194⟩,⟨Z1002,(R (R Z5444 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1849,Z6744,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z7403,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z4220,Z363,Z363⟩,⟨Z1145,(R (R (R Z5775 u32 32) u56 56) u96 96),Z1145,Z1145⟩,⟨Z2021,(R Z6896 u116 116),Z2021,Z2021⟩,⟨(R u128 Z2868 128),(R Z7598 u30 30),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z509,(R Z4716 u56 56),Z509,Z509⟩,⟨(R (R Z1328 u28 28) u30 30),Z6174,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R Z2203 u108 108),(R Z7086 u30 30),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1590 23),Z6478,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2457 u16 16),(R (R Z7323 u16 16) u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨Z1042,(R (R Z5609 u32 32) u96 96),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6781,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z7432 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z387,(R (R Z4476 u32 32) u96 96),Z387,Z387⟩,⟨(R u23 Z1162 23),(R Z5843 u56 56),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2051,(R (R Z6930 u16 16) u122 122),Z2051,Z2051⟩,⟨Z2963,(R (R Z7655 u30 30) u116 116),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z557 107),Z4798,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u28 28),(R Z6246 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2232 107),(R Z7142 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨Z923,(R (R Z5258 u32 32) u96 96),Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6582 u30 30) u116 116),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7341 u16 16) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,(R Z4052 u78 78),Z289,Z289⟩,⟨Z1101,(R (R Z5666 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1965,Z6810,Z1965,Z1965⟩,⟨Z2770,(R Z7480 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z403,(R (R Z4560 u32 32) u96 96),Z403,Z403⟩,⟨Z1243,(R Z6010 u116 116),Z1243,Z1243⟩,⟨Z2082,Z6976,Z2082,Z2082⟩,⟨(R u109 Z3139 109),(R Z7769 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4867 u32 32) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z6286 u16 16) u122 122),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2308 45),(R Z7177 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z5002 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1503,Z6356,Z1503,Z1503⟩,⟨Z2329,(R Z7261 u30 30),Z2329,Z2329⟩⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R Z984 u87 87),(R (R Z5376 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),Z6718,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R (R Z7383 u16 16) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4168 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1133,(R (R Z5761 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1991,Z6860,Z1991,Z1991⟩,⟨Z2816,(R Z7541 u116 116),Z2816,Z2816⟩⟩,⟨⟨Z483,Z4596,Z483,Z483⟩,⟨Z1296,Z6126,Z1296,Z1296⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7060 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z808,(R (R Z5084 u56 56) u78 78),Z808,Z808⟩,⟨(R (R Z1568 u78 78) u96 96),Z6422,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2363 109),(R Z7307 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1011 u28 28),(R (R Z5466 u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1858,(R Z6764 u16 16),Z1858,Z1858⟩,⟨(R (R Z2649 u56 56) u60 60),Z7411,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z372,Z4248,Z372,Z372⟩,⟨(R u23 Z1150 23),(R (R Z5781 u32 32) u96 96),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2032,(R Z6917 u16 16),Z2032,Z2032⟩,⟨Z2876,(R Z7602 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z519 43),Z4745,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1336 92),Z6190,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2212 43),(R Z7098 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,(R Z6500 u30 30),Z1611,Z1611⟩,⟨(R u128 Z2477 128),(R (R Z7327 u16 16) u116 116),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1067,(R (R (R Z5613 u32 32) u56 56) u96 96),Z1067,Z1067⟩,⟨(R u109 Z1925 109),(R Z6788 u116 116),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7454 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4508,Z391,Z391⟩,⟨(R u23 Z1166 23),Z5962,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2058,(R Z6937 u30 30),Z2058,Z2058⟩,⟨(R Z2970 u60 60),(R Z7662 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4828 u32 32) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R (R Z6257 u16 16) u30 30),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2239 107),(R Z7153 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3359⟩⟩,⟨⟨⟨Z158,Z3694,Z158,Z158⟩,⟨Z929,(R (R Z5271 u32 32) u96 96),Z929,Z929⟩,⟨Z1755,(R Z6590 u30 30),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R (R Z7348 u16 16) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,(R (R Z4081 u32 32) u96 96),Z296,Z296⟩,⟨Z1108,(R (R Z5671 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1972,Z6815,Z1972,Z1972⟩,⟨Z2775,Z7501,Z2775,Z2775⟩⟩,⟨⟨Z429,(R (R Z4568 u32 32) u96 96),Z429,Z429⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z6038 u16 16),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2087,(R Z7002 u30 30),Z2087,Z2087⟩,⟨(R u109 Z3147 109),(R Z7776 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4885 u56 56),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z6298,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2312 45),(R Z7182 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z751,(R (R Z5015 u32 32) u96 96),Z751,Z751⟩,⟨Z1510,Z6370,Z1510,Z1510⟩,⟨(R u45 Z2333 45),(R Z7293 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z186,Z3773,Z186,Z186⟩,⟨Z989,(R (R Z5381 u32 32) u96 96),Z989,Z989⟩,⟨(R u107 Z1815 107),Z6725,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z7389 u16 16) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4188 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1137,(R (R Z5766 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1995,Z6871,Z1995,Z1995⟩,⟨Z2827,(R Z7558 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z489,Z4620,Z489,Z489⟩,⟨Z1304,Z6146,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7064 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5133 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1572,Z6438,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7312 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3845,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1020 92),(R (R Z5471 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1870,(R Z6768 u16 16),Z1870,Z1870⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7418 u116 116),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4332 u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1154 23),(R (R Z5788 u32 32) u96 96),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2041,(R Z6921 u16 16),Z2041,Z2041⟩,⟨(R u128 Z2886 128),(R Z7618 u116 116),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u43 Z532 43),Z4772,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1345 92),Z6222,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2217 43),Z7112,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,Z5196,Z898,Z898⟩,⟨(R (R Z1620 u87 87) u96 96),Z6518,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2491 49),(R Z7332 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z271,Z3881,Z271,Z271⟩,⟨(R Z1090 u87 87),Z5619,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1943,Z6795,Z1943,Z1943⟩,⟨Z2734,(R Z7458 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z395,(R (R Z4515 u32 32) u96 96),Z395,Z395⟩,⟨Z1201,Z5974,Z1201,Z1201⟩,⟨Z2067,(R Z6950 u30 30),Z2067,Z2067⟩,⟨(R u43 Z3016 43),(R Z7679 u116 116),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4849 u32 32) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1394 92),(R Z6264 u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2246 43),(R Z7163 u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3392⟩⟩,⟨⟨⟨Z162,Z3715,Z162,Z162⟩,⟨Z933,(R (R Z5276 u32 32) u96 96),Z933,Z933⟩,⟨Z1770,(R Z6610 u116 116),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R Z1121 u30 30),(R (R Z5711 u32 32) u96 96),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1979,(R Z6824 u116 116),Z1979,Z1979⟩,⟨Z2781,(R Z7507 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4572 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R Z6068 u30 30),Z1255,Z1255⟩,⟨Z2091,(R Z7006 u30 30),Z2091,Z2091⟩,⟨Z3158,(R (R Z7782 u30 30) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z659 109),(R Z4912 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1489 u30 30),(R Z6314 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),Z7190,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35345 ok35345)
