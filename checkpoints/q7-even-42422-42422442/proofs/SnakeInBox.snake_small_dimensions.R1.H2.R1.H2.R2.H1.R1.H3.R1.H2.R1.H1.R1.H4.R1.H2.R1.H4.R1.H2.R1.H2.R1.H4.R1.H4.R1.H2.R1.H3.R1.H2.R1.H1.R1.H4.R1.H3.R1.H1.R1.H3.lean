import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 57349) (lf 57349)) (node (lf 8191210140627843072142) (lf 109960827043856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356228145) (lf 1071979316256817164) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 882783596854083598) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 17046683676) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 130856850292846) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 93462515351594) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955787) (lf 3424633) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 9371954888128416448552) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 122607358115888) (lf 53331750395921) (lf 53331750395921)) (lf 2007157)) (node (node (lf 1677910035) (lf 12214362166) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 9150539935839179931724) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 7674476113383164837896) (lf 6510288969) (lf 6510288969)) (lf 16846332141))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 1008911880453030032) (lf 92369177608216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 122605076447246) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 792723705108496420) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 8264979101420431556638) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928820162629) (lf 1044951123033391140) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425576) (lf 104457765879864) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44533509398537) (lf 918841536031588368) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751733905) (lf 9150512902146787754038) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322190992) (lf 950363986925699122) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16443547861)) (node (node (lf 1253401) (lf 1116998271643877440) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 139654620758136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 7674638242969750470664) (lf 761931) (lf 761931)) (lf 1148555360443547838))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 1351813) (lf 116558433779736) (lf 1351813) (lf 1351813)) (node (lf 8412670172896167502018) (lf 950357387842568212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 127554087092284) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 15906250917) (lf 139648580960286) (lf 15906250917) (lf 15906250917)) (node (lf 130306960629957) (lf 950367284655325222) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 1071964470836232252) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773257) (lf 10939990040) (lf 97317584773257) (lf 97317584773257)) (node (lf 16443138213) (lf 9150512904345811009594) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 130856044576824) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 972861642219094152) (lf 15033720928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211743) (lf 116007603994632) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 837769590141796380) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 122606553661476) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1044925280483246116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758505101) (lf 3178861) (lf 13758505101) (lf 13758505101)) (node (lf 12819194023) (lf 7822284270745919422504) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 122606955495466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1648386740300103782)) (node (node (lf 15944596496403) (lf 878301993499017246) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 8265069192104676802624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 950367286265937982) (lf 1777815) (lf 1777815)) (lf 1121531563521933528)) (node (node (lf 33537050976269) (lf 6715371526736136437776) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200686117023) (lf 122606285062156) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 936825693676175372) (lf 1843421) (lf 1843421)) (lf 3162383)))) (node (node (node (node (lf 155659) (lf 3391773) (lf 155659) (lf 155659)) (node (lf 106113677910161) (lf 123154966773776) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362575929) (lf 122606285078542) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714698912) (lf 1071934784022216718) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92918464454791) (lf 3293511) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 8264898036627138740254) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 950352990869733412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 1044928579018129450) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837519) (lf 3195259) (lf 13892837519) (lf 13892837519)) (node (lf 167130062790672) (lf 7084387493895012302902) (lf 167130062790672) (lf 167130062790672)) (node (lf 123709085573325) (lf 950367285326413872) (lf 123709085573325) (lf 123709085573325)) (lf 1675403390463279188)) (node (node (lf 3691175955) (lf 1144021519950659638) (lf 3691175955) (lf 3691175955)) (node (lf 11511308769138242289688) (lf 139651667968076) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5973286937) (lf 87970057519112) (lf 5973286937) (lf 5973286937)) (lf 16779215068))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 8264979098121896673304) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1062972117136277518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 91270203015206) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 1342130965958639626) (lf 105563719991326) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947140) (lf 1071979317867429924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020815994978472) (lf 129749620326456) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10035389090457605750792) (lf 9663963152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11289668611578869858322) (lf 123157516910646) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 679955) (lf 1044957721042681906) (lf 679955) (lf 679955)) (lf 8523817079)) (node (node (lf 10330573011789929414664) (lf 954875282128011340) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078618) (lf 1004380791356112904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 936823494652919816) (lf 1007691) (lf 1007691)) (lf 8523817057))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 10846928731713944436742) (lf 139648178307096) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172895966150788) (lf 116008409333780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 747687701855387684) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 3440993) (lf 42333143932939) (lf 42333143932939)) (node (lf 129754184630436) (lf 8264961092519480180776) (lf 129754184630436) (lf 129754184630436)) (node (lf 8117504253868195217548) (lf 1044957720237375526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 200118431989860) (lf 1098992666072973372) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 6493974569610265067656) (lf 100066497314844) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16376021156) (lf 9150539925943575281722) (lf 16376021156) (lf 16376021156)) (node (lf 9002984002601856041108) (lf 116011227922492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147449)) (node (node (lf 2080612379) (lf 16644333688) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705591) (lf 950363984107126792) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 666609714691473420) (lf 1663131) (lf 1663131)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 12482723868) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 122606956314666) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 792724797640802342) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204103) (lf 3309933) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583339) (lf 9371810772940340330536) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 1004410480452206634) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495)) (node (node (lf 46731190509573) (lf 954870333990141982) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220161190) (lf 116561118134336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827015) (lf 1062972120357503038) (lf 1827015) (lf 1827015)) (lf 8523833451)) (node (node (lf 10478164998020038606860) (lf 92368640737296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819325087) (lf 1004396184787566604) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1044912086343712780) (lf 1826911) (lf 1826911)) (lf 3457297)))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 954846689523630104) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115624206496) (lf 1004393985898496014) (lf 106115624206496) (lf 106115624206496)) (node (lf 942181) (lf 738671706776043540) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 6863008537417445982238) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 116009483042852) (lf 5302214667) (lf 5302214667)) (node (lf 13282196222757233557544) (lf 1062946276330897456) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 26939175854093) (lf 3383707) (lf 26939175854093) (lf 26939175854093)) (node (lf 1581233) (lf 9371783759039157452854) (lf 1581233) (lf 1581233)) (node (lf 123709085573265) (lf 1062972119417978928) (lf 123709085573265) (lf 123709085573265)) (lf 16443662549)) (node (node (lf 10268893331) (lf 12482797626) (lf 10268893331) (lf 10268893331)) (node (lf 67624193466427) (lf 139651802185806) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885013) (lf 747672308692598792) (lf 16711885013) (lf 16711885013)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 122606285127700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 855780696961564720) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3539285) (lf 2885804043) (lf 2885804043)) (node (lf 1925291) (lf 8265060166213724373022) (lf 1925291) (lf 1925291)) (node (lf 100344827939109294114897932) (lf 950357389050527782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255299691) (lf 882809985133166652) (lf 8255299691) (lf 8255299691))) (node (node (lf 114908697059469) (lf 1116982327450206224) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550856883) (lf 9372062982216054931510) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 116011227922488) (lf 1728659) (lf 1728659)) (lf 113039213253971786519593014)) (node (node (lf 10330573028832560971784) (lf 1117004870861127756) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738222026781) (lf 1004392885984198664) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827037) (lf 936823494652952584) (lf 1827037) (lf 1827037)) (lf 211114689232960))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 819747494782369820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 950367283447365652) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 792723698129174564) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243179) (lf 7084387486198430908456) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 1098994318696153126) (lf 1695823) (lf 1695823)) (lf 200118431940684)) (node (node (lf 7674638256168252833928) (lf 116559171977244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16375906452) (lf 9371954898024021098554) (lf 16375906452) (lf 16375906452)) (node (lf 729111) (lf 122609505796156) (lf 729111) (lf 729111)) (lf 66528306077753)) (node (node (lf 3959676955) (lf 17046986878) (lf 3959676955) (lf 3959676955)) (node (lf 12953575611) (lf 936823495659749384) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 747674507984289804) (lf 6510321749) (lf 6510321749)) (lf 3227913))) (node (node (node (lf 13745036271623) (lf 3375425) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 954875276826345500) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 122607493185586) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 1044926379994841126) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 16040386703) (lf 8265060171711282511912) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 1062965521945559082) (lf 44535523156041) (lf 44535523156041)) (lf 1144045712696983758)) (node (node (lf 10182981046451145187332) (lf 1116982328389730334) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558569) (lf 112163608428616) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1099000917376532542) (lf 1630359) (lf 1630359)) (lf 2056435)) (node (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 122604942196748) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 87970460172302) (lf 778271) (lf 778271)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 6862945483724127797272) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115624206496) (lf 950357387439915022) (lf 106115624206496) (lf 106115624206496)) (node (lf 942187) (lf 882786895388966932) (lf 942187) (lf 942187))) (node (node (lf 110512261177481) (lf 3440973) (lf 110512261177481) (lf 110512261177481)) (node (lf 792726454291169416) (lf 9150404802561591132190) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893197963) (lf 950363985986175012) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 1044931877553012784) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398543) (lf 878285499884830736) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 8265060179407863906358) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 116010422566962) (lf 123709085524113) (lf 123709085524113)) (lf 2040053)) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 33539064422427) (lf 139652204838996) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272217) (lf 765686707470549000) (lf 15101272217) (lf 15101272217)) (lf 69827243729007))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 9150503878454858579992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713432342661) (lf 950352989795991572) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 127554087092280) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 11476967565) (lf 116558836432926) (lf 11476967565) (lf 11476967565)) (node (lf 112713566560397) (lf 116009617293350) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1098982770468175932) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817679) (lf 878301993096364056) (lf 114909770817679) (lf 114909770817679)) (node (lf 16308920467) (lf 109963645616186) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 122609505796152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 119307817394325) (lf 1008922877850550356) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 1004396184519131144) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1098953083654209544) (lf 1810587) (lf 1810587)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 1008898681950502940) (lf 12282290311) (lf 12282290311)) (node (lf 13893165191) (lf 1062965520469164052) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1044925280483213348) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940491) (lf 3211625) (lf 9731940491) (lf 9731940491)) (node (lf 16040468647) (lf 9371783751342576058408) (lf 16040468647) (lf 16040468647)) (node (lf 61028197523471) (lf 950357389318963242) (lf 61028197523471) (lf 61028197523471)) (lf 15906676941)) (node (node (lf 10403094675) (lf 1597468) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508531) (lf 8265042170506912530496) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777875) (lf 129757338239036) (lf 1777875) (lf 1777875)) (lf 136905641238745)) (node (node (lf 12550660251) (lf 9150269686876188377104) (lf 12550660251) (lf 12550660251)) (node (lf 106115691372703) (lf 1071972718918615048) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 792710504258076684) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 14227767324) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 122608298491966) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1044926379994873894) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 3277173) (lf 10671497359) (lf 10671497359)) (node (lf 1071953479747289230) (lf 9150512894450206359592) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523123217) (lf 1098994318964588586) (lf 44535523123217) (lf 44535523123217)) (lf 16846332147)) (node (node (lf 14295441557) (lf 13087604776) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136297) (lf 136352864600136) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 1071984269629177960) (lf 6510288981) (lf 6510288981)) (lf 17114816747)) (node (node (lf 105014166282391) (lf 9150422809263519252496) (lf 105014166282391) (lf 105014166282391)) (node (lf 1581121) (lf 1004407179904008204) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 765690006005432334) (lf 1826975) (lf 1826975)) (lf 3326229))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 90117) (lf 90117)) (node (lf 8191210140077751713934) (lf 112159850332176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 1099000914021089292) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 936826793187835918) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 6715371534432717832222) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906121) (lf 134155385176180) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 882798990016839722) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381381648) (lf 136350717116456) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750363153) (lf 116010288382000) (lf 53331750363153) (lf 53331750363153)) (lf 66528306045013)) (node (node (lf 2080579607) (lf 13087719478) (lf 2080579607) (lf 2080579607)) (node (lf 66524279021593) (lf 123158993305676) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 639585917903945736) (lf 8120967257) (lf 8120967257)) (lf 16443613405))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 6863008534118911098904) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 950363984509779982) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 90170691354660) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 102265185058846) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1044957720103157796) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 107756703416376) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035244958226898321416) (lf 954852740864573456) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1004407182454145074) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007269)) (node (node (lf 31337759301641) (lf 1116999922857476160) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276715) (lf 122606955683882) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 8560081958509419560968) (lf 761883) (lf 761883)) (lf 1148555359906676926))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 1876133) (lf 123155503644696) (lf 1876133) (lf 1876133)) (node (lf 7822338331541218279556) (lf 1004400583371014164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 129753110380604) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906250893) (lf 9372062969021915398174) (lf 15906250893) (lf 15906250893)) (node (lf 121509793800333) (lf 1004410480183771174) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1044949469739221052) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443138197) (lf 9371873833230728282170) (lf 16443138197) (lf 16443138197)) (node (lf 9003002018649834406084) (lf 130856849883192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372063017957968363702)) (node (node (lf 972865490711134344) (lf 15033983072) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823350956087) (lf 122604673761288) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 8781587002582412951560) (lf 2056403) (lf 2056403)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 954863182198259740) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 116009618112550) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1062939679261163556) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3195245) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11476983951) (lf 8265006128515753967656) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 950363986388828202) (lf 131405666967695) (lf 131405666967695)) (lf 1648378493627318350)) (node (node (lf 46731190509587) (lf 878307491057238046) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642841255) (lf 113262583201856) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 1004410481794383934) (lf 1728711) (lf 1728711)) (lf 136905708339416)) (node (node (lf 10478020865789331144716) (lf 6862945479326081286160) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325111) (lf 1004392886252634124) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1044912086343680012) (lf 14832804045) (lf 14832804045)) (lf 3244303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 136349106503696) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362575921) (lf 950349690858405902) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976446263456) (lf 8781587005880947834894) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110510650499207) (lf 3375433) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 92369580261406) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1004396186398179364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757368004648) (lf 1071950177185005610) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381381648) (lf 8264979114614571089974) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858316945) (lf 1004410480854859824) (lf 114912858316945) (lf 114912858316945)) (lf 1675405039932047444)) (node (node (lf 2080563207) (lf 878307492936286266) (lf 2080563207) (lf 2080563207)) (node (lf 1531963) (lf 116562057658446) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 738665109706276872) (lf 8120901657) (lf 8120901657)) (lf 16779149532))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 102264782405656) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 1071972719321268238) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990887) (lf 93469226270762) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 9371810767442782191646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344237589254090412032012) (lf 950352991003951142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 130849266171960) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 10939924496) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11289920815357227327522) (lf 9371954895824997842998) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1745107) (lf 1071972721737187378) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 10330573028832560988180) (lf 954875284275494988) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998013082) (lf 950340894362599432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 1044909887320424456) (lf 614427) (lf 614427)) (lf 8523817025))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192706764834) (lf 9372062965723380514840) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 122605479100436) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 747687702123823140) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3514795) (lf 15944059559941) (lf 15944059559941)) (node (lf 129754184630412) (lf 100066832859176) (lf 129754184630412) (lf 129754184630412)) (node (lf 8707854109071898132620) (lf 1062965521677123622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860933196) (lf 1062977062656868412) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7674566190327676371080) (lf 100060054863900) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16376021140) (lf 9371900854828492554298) (lf 16376021140) (lf 16376021140)) (node (lf 9003002017000365523092) (lf 122608297689148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528440295481)) (node (node (lf 1946378259) (lf 16643981379) (lf 1946378259) (lf 1946378259)) (node (lf 69823216705567) (lf 1004407179635572744) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 7674512144379207122956) (lf 2056347) (lf 2056347)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3277117) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 1116994970222805020) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 116010289201200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 792724797909237798) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789811215) (lf 3342701) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 7527172394363048755240) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 950373881993625642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439)) (node (node (lf 10182728842672787832836) (lf 1008913529518686238) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220161174) (lf 123158187999296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023647) (lf 1071972722542493758) (lf 2023647) (lf 2023647)) (lf 8523833403)) (node (node (lf 10478164998020038557708) (lf 9150341744470226436112) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325179) (lf 1004399483322499084) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 1062926485121630220) (lf 794719) (lf 794719)) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 10200776728) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953567408) (lf 950352989393338382) (lf 12953567408) (lf 12953567408)) (node (lf 827427) (lf 792714902304587796) (lf 827427) (lf 827427))) (node (node (lf 110512261111941) (lf 3539273) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121808009) (lf 7084369466302363254814) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893214411) (lf 122606552809508) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 855780690384879664) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 3506559) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450129) (lf 105565330604086) (lf 1450129) (lf 1450129)) (node (lf 123709085556937) (lf 1071972721602969648) (lf 123709085556937) (lf 123709085556937)) (lf 2007283)) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487979) (lf 123159530176596) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 747672308961034248) (lf 14564368537) (lf 14564368537)) (lf 8523833455))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 950349691261059092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1044931881311469616) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3359063) (lf 5033517067) (lf 5033517067)) (node (lf 11879669925) (lf 112160789856286) (lf 11879669925) (lf 11879669925)) (node (lf 114912724082885) (lf 1004400584578973734) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960523) (lf 936853181466918972) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520417992841) (lf 1116999919636250640) (lf 88520417992841) (lf 88520417992841)) (node (lf 12282388627) (lf 7600923351756606799930) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 122608297689144) (lf 1744981) (lf 1744981)) (lf 16712130803)) (node (node (lf 88520954929301) (lf 1144026468625399884) (lf 88520954929301) (lf 88520954929301)) (node (lf 1423172670715281436) (lf 950350789967396872) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1810643) (lf 1044909887320457224) (lf 1810643) (lf 1810643)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3277107) (lf 1105927) (lf 1105927)) (node (lf 12282306727) (lf 837761893560287260) (lf 12282306727) (lf 12282306727)) (node (lf 15503794375) (lf 950373880517230612) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 792723698397610020) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3228003) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879669903) (lf 7600896320263237877800) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806791) (lf 1099000915765919782) (lf 61028331806791) (lf 61028331806791)) (lf 15906726093)) (node (node (lf 3422724115) (lf 116561319460892) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 127557509644348) (lf 680007) (lf 680007)) (lf 8121032761)) (node (node (lf 3959644179) (lf 17046683715) (lf 3959644179) (lf 3959644179)) (node (lf 106115691405471) (lf 1044951121154342920) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 765688906225369100) (lf 6510321741) (lf 6510321741)) (lf 3293449))) (node (node (node (lf 40133315338247) (lf 3408193) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112241161) (lf 13690830876) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 10738098232) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 855775192826740774) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431691) (lf 3178869) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583311) (lf 112161460944936) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412365) (lf 1062972119015325738) (lf 53331750412365) (lf 53331750412365)) (lf 1990771)) (node (node (lf 10268876947) (lf 1116999920575774750) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 113263120072776) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 1062972120760156228) (lf 2023575) (lf 2023575)) (lf 2056427)) (node (node (lf 10551960982613777399822) (lf 9150404794865009737744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 116007872462860) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 936836692953399310) (lf 1843423) (lf 1843423)) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079192) (lf 7084306412609045069848) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953452704) (lf 116008006647822) (lf 12953452704) (lf 12953452704)) (node (lf 942147) (lf 936830091722719252) (lf 942147) (lf 942147))) (node (node (lf 110512261243017) (lf 3457357) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915957412) (lf 9371765731446508404766) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8634004080183119200394) (lf 1004407181514620964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 1062946276330930224) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 878288798419763216) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460905) (lf 112162400469046) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322191048) (lf 122607492333618) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 136905641205973)) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 9372062998708729348180) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885001) (lf 7674611221371986198536) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 1315106069256880132) (lf 8265069170114444247064) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111478853765) (lf 1004396185324437524) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 104464342564924) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3539287) (lf 13624254603) (lf 13624254603)) (node (lf 15906201765) (lf 123155906297886) (lf 15906201765) (lf 15906201765)) (node (lf 130306155323589) (lf 122606687060006) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 936856480001851452) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 918841536568459288) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 112162668904506) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 127557509644344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783987)) (node (node (lf 119307817394313) (lf 14228414548) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244535) (lf 1004399483054063624) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 7674701293364533772296) (lf 1827019) (lf 1827019)) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3178809) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 11274616860) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1062972117538930708) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 855774093315112996) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3228009) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819243151) (lf 7379562412976084877352) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465414) (lf 116009885696042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1941733)) (node (node (lf 12013707411) (lf 136350381572124) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 109964048269376) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827033) (lf 130856044576828) (lf 1827033) (lf 1827033)) (lf 1121531563521933528)) (node (node (lf 12550627475) (lf 9663905808) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117047) (lf 1071979315988381704) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241755165) (lf 8560081960708442816524) (lf 6241755165) (lf 6241755165)) (lf 3260685))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 1117009263874179100) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 122609506451536) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1062940778772791334) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124972175) (lf 3309941) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731369614) (lf 116559507521576) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412305) (lf 1099000916034355242) (lf 53331750412305) (lf 53331750412305)) (lf 16443662515)) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136281) (lf 139651399532616) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 1071986468652433516) (lf 5973385289) (lf 5973385289)) (lf 17114816699)) (node (node (lf 8191075032088930599054) (lf 8265006115321614434320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356260921) (lf 1004410478438940684) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 792711603769704462) (lf 1843297) (lf 1843297)) (lf 3375385))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 90119) (lf 90119)) (node (lf 106113677910169) (lf 113259361976336) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592305) (lf 950340894765252622) (lf 4362592305) (lf 4362592305)) (node (lf 8302034753247350751392) (lf 1044913185855340558) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 6862945487022662680606) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 950350791846445092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 882798990016872490) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3506553) (lf 113810124955783) (lf 113810124955783)) (node (lf 167130062790696) (lf 139649252048936) (lf 167130062790696) (lf 167130062790696)) (node (lf 12396644407632368042000) (lf 122607358148656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1675405039932162148)) (node (node (lf 1677910023) (lf 1116992774085738550) (lf 1677910023) (lf 1677910023)) (node (lf 11511056563710617518104) (lf 9371954907919625748556) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288921) (lf 7674485120582419595272) (lf 6510288921) (lf 6510288921)) (lf 137455329968348))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 8264961083723387158552) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 90170691387428) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3539279) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342104577679573002) (lf 9150422816960100646942) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162573) (lf 1062972118612672548) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 114354578489400) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389073414974177288) (lf 954870333050617872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 32439284424723) (lf 116560447045686) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008921229187940496) (lf 950373882530496562) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007253)) (node (node (lf 31337759285257) (lf 1144021520621748288) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1004379691844468744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 7674647250169005228040) (lf 680011) (lf 680011)) (lf 1148553160883421374))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 116008409301012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 134151156957244) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 15906152589) (lf 6863008542915004121128) (lf 15906152589) (lf 15906152589)) (node (lf 130305886822541) (lf 950373881725190182) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 1062963868517138492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 1144021517937393688) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443023509) (lf 8265096210403906191418) (lf 16443023509) (lf 16443023509)) (node (lf 8117540287063797563540) (lf 134154579509304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2039929)) (node (node (lf 972865490711117960) (lf 1144037463741677664) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956063) (lf 116007604027400) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 9002947931467330224136) (lf 1728667) (lf 1728667)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 12214255644) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 122606687879206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1071946878650122276) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 105564391079976) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 1004407181917274154) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485263)) (node (node (lf 15944596496389) (lf 918841536971112478) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 9371873836529263165504) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023635) (lf 1044951124778221630) (lf 2023635) (lf 2023635)) (lf 136905574121688)) (node (node (lf 10478164980977407000588) (lf 7084306408210998558736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 1004393985764278284) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 882782497342455820) (lf 1810645) (lf 1810645)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 139647641436176) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543153) (lf 1004392886386851854) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 882793497827508244) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824393) (lf 9150341752166807830558) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 1004399484933111844) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 96761050234928) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1369129474381381648) (lf 102266795671606) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085573321) (lf 950373882396278832) (lf 123709085573321) (lf 123709085573321)) (lf 16712114419)) (node (node (lf 3691241495) (lf 12482723875) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 123159127523406) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 7674584199774221926408) (lf 15101272277) (lf 15101272277)) (lf 137455329968348))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 9150422813661565763608) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 1071979316391034894) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 96767761121328) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3424597) (lf 5033271307) (lf 5033271307)) (node (lf 1532075) (lf 109961766567966) (lf 1532075) (lf 1532075)) (node (lf 100344827885064449117683724) (lf 1004396186532397094) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 936853181466918968) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 136351656640566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728707) (lf 14160461880) (lf 1728707) (lf 1728707)) (lf 8523800679)) (node (node (lf 84628054252196339615170568) (lf 13691805772) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126002723126591642) (lf 116009215262728) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 1098953083654176776) (lf 1007643) (lf 1007643)) (lf 8523620417))) (node (node (node (lf 11074183301) (lf 3162419) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 819741997224149020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302198343) (lf 950363984912433172) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 129754184581260) (lf 9150404808059149271080) (lf 129754184581260) (lf 129754184581260)) (node (lf 8707854107422429315212) (lf 1062972118746890278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 200118431989836) (lf 1071984262045827132) (lf 200118431989836) (lf 200118431989836))) (node (node (lf 7674638247921714299016) (lf 107214597963804) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134152365310100) (lf 123157785346106) (lf 134152365310100) (lf 134152365310100)) (node (lf 729159) (lf 116011630624828) (lf 729159) (lf 729159)) (lf 8121131113)) (node (node (lf 1946378251) (lf 16644595832) (lf 1946378251) (lf 1946378251)) (node (lf 69823216672799) (lf 936823494854443016) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 87970325954572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457287))) (node (node (node (lf 13356032135) (lf 3326269) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 12885426204) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 122607358967856) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 8560081975002093977638) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 3285391) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819161231) (lf 7600959370658021179432) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 1044951123436044330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055)) (node (node (lf 10182981044251920580612) (lf 10940039198) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986125593821334) (lf 136352327729216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 1071979319612260414) (lf 1826967) (lf 1826967)) (lf 13946306040905086091322)) (node (node (lf 1302559) (lf 6863008529720864587792) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1004400582834143244) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 1071933684510588940) (lf 778319) (lf 778319)) (lf 3391763)))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 8264852997332330070040) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953567392) (lf 1004396184921784334) (lf 12953567392) (lf 12953567392)) (node (lf 876647) (lf 8560081965106489327636) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3375437) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 8264961087021922041886) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 116009483075620) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 882802288551755824) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854089) (lf 3539327) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460905) (lf 9371810780636921724982) (lf 12953460905) (lf 12953460905)) (node (lf 114912724066449) (lf 1071979318672736304) (lf 114912724066449) (lf 114912724066449)) (lf 16712114405)) (node (node (lf 10268893319) (lf 1116994973108994106) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 9371954912317672259668) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272265) (lf 7674593206973476683784) (lf 15101272265) (lf 15101272265)) (lf 8523800687))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 1315073083908046852) (lf 8265060162915189489688) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 97926681115943859833552900) (lf 950350790772703252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 10737909816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 11879669901) (lf 9150503881753393463326) (lf 11879669901) (lf 11879669901)) (node (lf 130306155323595) (lf 116009617260582) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1062953972912341052) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316511015049) (lf 1144021517400522768) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308953267) (lf 105565599039546) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045589) (lf 116011630624824) (lf 64327672045589) (lf 64327672045589)) (lf 17114800375)) (node (node (lf 88520954929289) (lf 954876381639639118) (lf 88520954929289) (lf 88520954929289)) (node (lf 173727132655674) (lf 1004393985495842824) (lf 173727132655674) (lf 173727132655674)) (node (lf 1810635) (lf 1062924286098374664) (lf 1810635) (lf 1810635)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 11342766215) (lf 864783491727163420) (lf 11342766215) (lf 11342766215)) (node (lf 13490512007) (lf 1044951121959649300) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 8560081973902582349860) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474035109892) (lf 3309923) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819243175) (lf 8264979106917989695528) (lf 12819243175) (lf 12819243175)) (node (lf 61028331806735) (lf 950356289807319082) (lf 61028331806735) (lf 61028331806735)) (lf 1941739)) (node (node (lf 3422773267) (lf 123158389325852) (lf 3422773267) (lf 3422773267)) (node (lf 34638441930803) (lf 139650460008506) (lf 34638441930803) (lf 34638441930803)) (node (lf 581655) (lf 127558314950716) (lf 581655) (lf 581655)) (lf 113643491687329514818043960)) (node (node (lf 10671579283) (lf 17047249022) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 1044957718224109576) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321693) (lf 765688906493804556) (lf 6510321693) (lf 6510321693)) (lf 3178765))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339370061861) (lf 1117004865827602460) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035269) (lf 14966587448) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 882796790993616934) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956871) (lf 3195253) (lf 9731956871) (lf 9731956871)) (node (lf 855780697633505422) (lf 9150503887250951602216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523155985) (lf 1071972721200316458) (lf 44535523155985) (lf 44535523155985)) (lf 8255348851)) (node (node (lf 14295408787) (lf 1144021518340046878) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023607) (lf 116561655005256) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 1071972723750453328) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056379)) (node (node (lf 10551960982613777367054) (lf 8264979093723850162192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 122604942229516) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 738668408241160206) (lf 1827023) (lf 1827023)) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 7822176175558769311768) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 565315) (lf 122605076414478) (lf 565315) (lf 565315)) (node (lf 942115) (lf 1062930883168141332) (lf 942115) (lf 942115))) (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 7084387480700872769566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 1004410480049553444) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 1071953475719888944) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361882121) (lf 864780748316999696) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879653521) (lf 9150503894947532996662) (lf 11879653521) (lf 11879653521)) (node (lf 8265082710607389065360) (lf 116010422599730) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712114405)) (node (node (lf 10671546503) (lf 12886237248) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 136354475212896) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 792708304966385672) (lf 14564270233) (lf 14564270233)) (lf 140204310388927))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 1384613) (lf 113259898847256) (lf 1384613) (lf 1384613)) (node (lf 125908377247941) (lf 950356288330924052) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 107762877497404) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3359067) (lf 10403045515) (lf 10403045515)) (node (lf 15906201741) (lf 9371954882630858309662) (lf 15906201741) (lf 15906201741)) (node (lf 114912724033677) (lf 950363986120392742) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1044942872669356092) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 954870333587488792) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 9150503897146556252218) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 127558314950712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 720660063086346376) (lf 14228676692) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244511) (lf 950357387037261832) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415)) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 3227961) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8486322021408760414342) (lf 1116985074618007580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1071972719723921428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 882795691481989156) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3309929) (lf 9731940485) (lf 9731940485)) (node (lf 16040583345) (lf 7527136365566029725736) (lf 16040583345) (lf 16040583345)) (node (lf 100948774286038799349235726) (lf 122606955462698) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1941709)) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 130856849883196) (lf 1777863) (lf 1777863)) (lf 136905708437736)) (node (node (lf 12550627467) (lf 86871082516496) (lf 12550627467) (lf 12550627467)) (node (lf 12953575583) (lf 1004380791624548364) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 76969840934924) (lf 15101305045) (lf 15101305045)) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 15033171996) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 129757338665068) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1071947978161750054) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892722831) (lf 3211639) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731336846) (lf 9371900844932887904296) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 950357389721616432) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 954846693886673028) (lf 12214255651) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 113263388508236) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 1099008066416705644) (lf 8120901717) (lf 8120901717)) (lf 16846315707)) (node (node (lf 8191210140627843104918) (lf 105562780467216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260913) (lf 1004417075508805644) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 78069352562702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408153))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 116557896908816) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222010417) (lf 116009215311886) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714764448) (lf 1062927584633257998) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 84122371432583) (lf 3211591) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 7084306415907579953182) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 1004393987374891044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 936842186350624810) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 167129056083984) (lf 9372062974519473537064) (lf 167129056083984) (lf 167129056083984)) (node (lf 114912858317001) (lf 1004407182319927344) (lf 114912858317001) (lf 114912858317001)) (lf 13724918087124272316500)) (node (node (lf 3691192343) (lf 1116999922186387510) (lf 3691192343) (lf 3691192343)) (node (lf 11511308769138242404392) (lf 136353133035596) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901705) (lf 7674512142180183867400) (lf 8120901705) (lf 8120901705)) (lf 16779215084))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 100065759117336) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1044957718626762766) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1044925284241702948) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399556) (lf 3211601) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966965346338) (lf 9371783745845017919518) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928551661581) (lf 1071972720797663268) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 127550328635448) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 63225878470707) (lf 9371900852629469298742) (lf 63225878470707) (lf 63225878470707)) (node (lf 696403) (lf 1044951123972915250) (lf 696403) (lf 696403)) (lf 2023543)) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078634) (lf 950337595827666952) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 74770817679368) (lf 679963) (lf 679963)) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3260721) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546759) (lf 136349643374616) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670170696942895236) (lf 122605479067668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 6494001601647080685604) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3408225) (lf 15944059559947) (lf 15944059559947)) (node (lf 96768433094796) (lf 7822239234749645635624) (lf 96768433094796) (lf 96768433094796)) (node (lf 8707854109071898132676) (lf 1044951123167608870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1071971067906097212) (lf 1941613) (lf 1941613))) (node (node (lf 114910844690577) (lf 107212987154460) (lf 114910844690577) (lf 114910844690577)) (node (lf 11946721428) (lf 116560715481146) (lf 11946721428) (lf 11946721428)) (node (lf 9003002018649834406036) (lf 134155384815672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528440393785)) (node (node (lf 1269787) (lf 16643981347) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 122604673794056) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 639588116927201292) (lf 2056395) (lf 2056395)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3195197) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 1144014369366392860) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 116009886548010) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 765703200144965670) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204107) (lf 3260781) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819193999) (lf 9150449844055423057960) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 950367284923760682) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718443)) (node (node (lf 46731190542357) (lf 954852741804097566) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 8265096213702441074752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 1044957721847988286) (lf 1728663) (lf 1728663)) (lf 2056315)) (node (node (lf 10478164998020038606868) (lf 7379454313390888255504) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140200551866551) (lf 950352989259120652) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 936825693676208140) (lf 1810637) (lf 1810637)) (lf 3375377)))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1138821) (lf 1138821)) (node (lf 106113677861009) (lf 756688302966538264) (lf 106113677861009) (lf 106113677861009)) (node (lf 11806208975238779568176) (lf 950350790370050062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 1044923084413141012) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3424585) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 9371702681051725103134) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 950357388916310052) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757367775272) (lf 1044931877552980016) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450153) (lf 9150422830154240180278) (lf 1450153) (lf 1450153)) (node (lf 114912858284177) (lf 1044957720908464176) (lf 114912858284177) (lf 114912858284177)) (lf 16712114419)) (node (node (lf 3691175943) (lf 12483584058) (lf 3691175943) (lf 3691175943)) (node (lf 34638710399019) (lf 136353267253326) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (lf 16376496348))) (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 9371783742546483036184) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 116009215361044) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 96767761154096) (lf 1990891) (lf 1990891))) (node (node (lf 1812062219) (lf 3473749) (lf 1812062219) (lf 1812062219)) (node (lf 1400971) (lf 9150485867354883948574) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947084) (lf 1004399485067329574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 1044949469739221048) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417992845) (lf 13087408144) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289920815357025861650) (lf 139650191573046) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990867) (lf 14965768248) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 10330573028832560988168) (lf 1117004868713644108) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227823600260169882) (lf 122606285029384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 882780298319200264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8120967233))) (node (node (node (lf 13221666949) (lf 3195187) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 10603446300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1004407180440879124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 765702100633337892) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879669927) (lf 9371765736944066543656) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898083468) (lf 1071972720931880998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639370194860933196) (lf 1071986461069115452) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7674638256168252850316) (lf 112163272884252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134152365310100) (lf 9150593969139103825978) (lf 134152365310100) (lf 134152365310100)) (node (lf 974937) (lf 116012436029500) (lf 974937) (lf 974937)) (lf 8121131065)) (node (node (lf 3959660571) (lf 17046683683) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405495) (lf 950373879711924232) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 738667308729532428) (lf 1810525) (lf 1810525)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 13422362652) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 116010423418930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 91263492096038) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 3342703) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 8265042157312772997160) (lf 16040583335) (lf 16040583335)) (node (lf 1712209) (lf 1044957720505810986) (lf 1712209) (lf 1712209)) (lf 17114718415)) (node (node (lf 10182981046450943836164) (lf 13087522846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 139650862661696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023623) (lf 1098994320306765886) (lf 2023623) (lf 2023623)) (lf 2089211)) (node (node (lf 10551960965571011592206) (lf 8264961079325340647440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 76971384438796) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 9002947933666353479692) (lf 1040479) (lf 1040479)) (lf 3424531)))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1138823) (lf 1138823)) (node (lf 864779649745617040) (lf 86871619387416) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115624206496) (lf 1004399483456716814) (lf 106115624206496) (lf 106115624206496)) (node (lf 942183) (lf 855765297222090772) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3391821) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289417) (lf 100066161770526) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 122606552842276) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 936845484885508144) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898505) (lf 3342721) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 109963377180726) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556881) (lf 1099000916437008432) (lf 123709085556881) (lf 123709085556881)) (lf 16712114389)) (node (node (lf 12282175639) (lf 918841539252813888) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 136353669906516) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711950553) (lf 8560036922513145774088) (lf 16711950553) (lf 16711950553)) (lf 8523735103))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069458231330) (lf 112160387203096) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 117111747322053) (lf 1004393986301149204) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 104464342564920) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 15906250923) (lf 9150512888952648220702) (lf 15906250923) (lf 15906250923)) (node (lf 130305886871749) (lf 122606687027238) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 1071961172301299772) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059465) (lf 878288798956634136) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308986035) (lf 9371810782835944980538) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 122608700391480) (lf 64327135043605) (lf 64327135043605)) (lf 16712130791)) (node (node (lf 88520954912905) (lf 13826023502) (lf 88520954912905) (lf 88520954912905)) (node (lf 173727132655644) (lf 950352988990685192) (lf 173727132655644) (lf 173727132655644)) (node (lf 2056413) (lf 1071931485487333384) (lf 2056413) (lf 2056413)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 954855485616750620) (lf 15503532199) (lf 15503532199)) (node (lf 15503843527) (lf 1044957719029415956) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 90163980468260) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474236461060) (lf 3342691) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879637135) (lf 102265856147496) (lf 11879637135) (lf 11879637135)) (node (lf 61028197556295) (lf 1004399485335765034) (lf 61028197556295) (lf 61028197556295)) (lf 15906726093)) (node (node (lf 82814444134824463330082835) (lf 1335324) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772796967) (lf 9372062984415078187066) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 129756532932668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905775554793)) (node (node (lf 10671579275) (lf 83572547584016) (lf 10671579275) (lf 10671579275)) (node (lf 12953575607) (lf 1062972116733624328) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 792710503989641228) (lf 6241820749) (lf 6241820749)) (lf 3195149))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 13825064988) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 14966587452) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 936839987327369254) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3228021) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731369638) (lf 113260972589096) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412361) (lf 1071979318270083114) (lf 53331750412361) (lf 53331750412361)) (lf 7852679219)) (node (node (lf 10268876933) (lf 11275624488) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 123158724870216) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 1062977070374420584) (lf 1777753) (lf 1777753)) (lf 17114816755)) (node (node (lf 86441664369572064459407374) (lf 102264245534736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9371810785588751548574) (lf 950363984375562252) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2089183) (lf 747675607495917582) (lf 2089183) (lf 2089183)) (lf 3293461)))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624741008) (lf 8264898033328603856920) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 581699) (lf 116008006680590) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8560226080294565445652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 7822257243650597011486) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 42336231399437) (lf 1004417077119418404) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 1098975073886765104) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398541) (lf 900827137522073616) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460881) (lf 113261912113206) (lf 12953460881) (lf 12953460881)) (node (lf 941365585509941392) (lf 122607492366386) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712114389)) (node (node (lf 12282224791) (lf 13087801408) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 139653010145376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 792708305234821128) (lf 16711884953) (lf 16711884953)) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 11342749829) (lf 8265096191712208519192) (lf 11342749829) (lf 11342749829)) (node (lf 117111747289221) (lf 1004399483859370004) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 114359947362364) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 11879620749) (lf 136350046027806) (lf 11879620749) (lf 11879620749)) (node (lf 130306155323533) (lf 1004407181648838694) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1062957271447273532) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817677) (lf 1008913529116033048) (lf 114909770817677) (lf 114909770817677)) (node (lf 12013838485) (lf 113262180548666) (lf 12013838485) (lf 12013838485)) (node (lf 134704738771141) (lf 129756532932664) (lf 134704738771141) (lf 134704738771141)) (lf 17114783927)) (node (node (lf 972865490711134356) (lf 1144030866671910996) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956091) (lf 1004400582565707784) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 3277113) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1144006672784883740) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 1098994317488193556) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 936838887815741476) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468623) (lf 7600923341861002149928) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465358) (lf 116009885728810) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1957999)) (node (node (lf 1220629) (lf 819744752982736926) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 112163071557696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 134154579509308) (lf 2023641) (lf 2023641)) (lf 136905708437720)) (node (node (lf 837756402512576650) (lf 9150296708473952649232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114341567) (lf 1004384090159480844) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 882782497342423052) (lf 15101305037) (lf 15101305037)) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 16643981340) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 130856044986478) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 792726996932493354) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 1004400585250062384) (lf 44535388905489) (lf 44535388905489)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 116561923440716) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 630578718649188360) (lf 5973385241) (lf 5973385241)) (lf 16846250171)) (node (node (lf 8191210140627843104910) (lf 9371810759746200797200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592317) (lf 1044957718492545036) (lf 4362592317) (lf 4362592317)) (node (lf 123709890896033) (lf 855761998687207438) (lf 123709890896033) (lf 123709890896033)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p29426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f405947c98f8601646dd87c904991ede3db800a900b23fc43447c98cde0ba46e147c3844a0d6c12582490cde01646e182eb1b091efe47f88e48f7b3d1c18547b98842112626284488f6b10743238537086913062c78546896f130425b85cc8f1f241c42647878f922012059c0b31b511b3e3e188fa8c27214447f88388a6b1ab433286c90c3e238448388ce87330e64426416f8f0e16dc3c740b39b6205bc6d084070166360436787b90c1e184c15d8d9b01560aa441a87b510ca1ef46c3833f0a691ef66c08db103c20eda3dcc6cf0cb202cc6c0816f1b4236c420388671b8a14d43dc82bb067e366c6c382270156078401983b710ca21a443587b50f7a1efc41a88f70fb60aa406a8619093a1c2429985371b7a1fc621084488f7302cc6c0816f1b4236c420388671b8a01440268dbd1b0e078429b83b710d21ef447b874f0e1514d66d282290d9e05bc6d08db1080e0aec29a8d9a8d9f1b3c028842102de36846d8840710ce37146e082430c8202cc6c088e7093a112479685330b1e1fc419f8da50dee1c2447a88f70f721ef44218869076e033418447f1979e1fc2473c16f1b4236c420388671b8a370432080b31b0223e46d2833f1b0e07841db88e710d523e64338dc51b82190437b88f911ca1ef447b8bcc91f3219c6e28dc10c821b42367c8671b8a370432080b31b0236f425386cf11cf1efc47386d08d9f36f40598d811b82219c6e2864102de36846d884070d9e361c19f8da50dee23e45e6c74f0e09279633986a093c322043e5c8ed11f11b3e2538037083a19040f08537076e10d47948868816705bc6d08db1080e0ae46cd82270166361c19f8da50a6b0e4c7a1839b9e660ed21ccc90710c902ce0b78da11b62101c02482c510ce37146e082430c820ae46cd86af044e03145e88bcd13c214cc29b85351b7a1084224849d0d9e238447187b50f7220d44218f4305520e641cd80b3016216bc45e87cb0fce049418449e182de36846d88407058a219c6e28dc10c820ae46cd86af044e278436488e111ca1ed43de88350fe623dc154870b000600241c1816c93c3219c6e28dc10c821abc0b78da10d920c14475cdbf11c5219e6d888eb057236044f0816f1b420d141a08d871b5236940f08033080e08a40a983b310ca219c43487b50f721ef442688430fe63cec182837702d5278647582b91b0205bc6d083411b523694203838d1b760b9c1708d85029a3654088826906ae27841eb89e49e731f5c6dfc90b108523ae6cd822702de368411588eb1b821abc6d882cb1e7201247a1883510720d141a087b50f7a361c6d48da5108223844288153080e0c2479d832f060a04341a983570c220a0c6ca86cb1b7e127433c80e3002e097279ccf391b3523ae6cd8db111d63ce61c98f3891d70b146c08db11b36089c0b78da1068a361c2058f368f8f1f1c4754f4b920e20a2416c7bd1059235e41f86bd8c3e1f1c46b46bb8d761af42e64f49860a3d1e414890710813d1620583049e873d0c1538d810d5e0b146e04f4381560a927a0c82b1e7f242c41b4f359e6a0ed279ec6790d413cee0a983289e730d046d248538f7e214a79bc1e101560ecc79ac2a51e673c9c4324f3185b63612797cf270fa93cb621080510cbe11123fbc42100a2197c22347c38f861fda793c9071069213e485884e899f08a40038053065a0d4c12e42b38bce133a0b7cf271b7a197c1608dc11b620afc6c082b31b36090405586af1e5a361c0b78da5068237143208d870066078405586af179e3cbc36780d511d21f7646187dc9e5f108424e84450892163c3f8c5e50a8d05be01981e1084202ac113839302a60aac41a87b50faa1fc406a816f093a14cc2244f2d8d5e089c19f83451b5236946e283930c821bdc155883510721ed43de886511e621441da870506ea0caa793c2bf1b020acc6cd80ab0582370435782271b62190c2538f2d1b4a0e4c1558f2710693cb601b841d067e0d046c38dc503c214dc06a84351e571f64794c8ff10fd3c9e3da88e10d9d3c964728f2391fe2082469c7bd11a6187a790c22700b2093278fc7e71e3b24444084f1b8ca21a7a78cc6570f093c5e2ab8815120622da78acabf141603ac5c74f139e2a3c4c50184f114093c565008b7109ea2dca756cf151d5a0ffc7524f15880610247594f1389fe13e45be4f1180ae19a41264f0f853e0a64329869e9b5b1d4c3a68dac912323c444846a98be6165428c86048d4f1aa431086a69e1b17cc2cb86069ddb17cc284849309cd34262fa8eec97f3342c684857497ef2fdc5fc85749e171dfc3be86349e1310842a0865b08913c1e2ce81c09e0b16740e14f03918e1a4648688aa8d1f1a44306868e9e03176429d81e51dff22b477ec90310153bee2ea81e50bfa3be6404890d118d3bde24784aa9deb12642764ef38bea1144249850709cd3bc63ba8eef855a0eaa776c45109d53bae2288ee98be614342734ee78ef61e8a6c7c5f30a26177c30149138eea1e32453cd8f1b3a09c46d1487d835e141640889110ff5071640c88cb122506f60e2856103790e9e23184310a0a21f448588a6874b0e9c2e583a49dcb06640ea82029dc7193c34f4ee18da61b6431a4edf8be2072476c4edd8daa1b6c31a4edb83b207f276cc3c11daf06340f840b7816e02ec2e64ed5844e0e3c1534ed3844608e2768c04701c5) (q (ReplayFast.packedGroup 6 0x22ac23450239f32069a6e1c5f3040e370a810c517042d407e2f8818303e140762ec81671f35406e3b987710c69223e481888e8a77149c0b38f9b1dfe14ea43cc07d06fa406243bc6351ec21ccc3ad4819903221dc207480f90f2203a80cc5d902ce069c7cb8f9a90a323fc42850178e6a3fea80ac7352027167c7fd50118e721d8a807c7190eb93e8e2fc84510a1e3e8a806c68900f610a423745478b26151a41ac5f907e620d2805c5270a75402606681e8a00f0fac3d050058bb2232e0b388ca9c2b1ae47e74ddb9c2a376c0f08e98a00711342364fd98bb63f62800c5e51efd3ffe2cf875e9ffb1ce47fdc7190ebd3fe611583489fef1cd43af4ff5809a05f23e0c00b11861f022a3c7250a8d3fce32686349fe3060c0d54fef80ee06ba76bc5f1079a3b5a1f3c5f707cd3fb6293815f0a791fae43c87ea913b244444e4f7f8eea154638c878883631dd47bf41a7836215440d34feb8bc23f4e2f982071fa5153e2a8854f06c1150e29585429b0b14ac6c24fe98d12161c03d844d09f211b27f3c5610ae61d7a7f2c5e70f09130629585e50e4a13027f1c0f904413f262bf8fc89fc339ec2528dd08a8f14ac2f28546914f39b414388a69b771c646dd4fdf82ce079a7eec52b0a8d3bf60d487ff8bb603343ff8efd03c93f6e0bd8175004d3f6606681e486d31c943c4436786ce15cc1b44dbf8e7e3e0241bc8371b7e0c0a782c5f31fa5023e04b8f04810f023c04380269faf17dc3b7873f07b61e8242bc35d073e215c431c90d10c53f5629384290a71215648888549fa716643034fd18dce3f3a459c9111166155a7e7c73b0e7a18d27e6c32306b9228e47888a29f9701e40d74f338e4a3cca7e4c16703553f1e2f98f5e8a8f05e42a34fc58cf21a8a05bc0b7004d3f0e3b887889f831ce43af4fbf8632104a7dec07903513b6e2fc8eda9f7707540134fb98b02140c2fe4edb87a63b6a6ddc52b1b753ede07e8ef29e9b14ac7a6481b90f2206a7dac3ef06d53ece2ef85170c093ec640a835d10b3240c42c4faf91923eb648187fe9f571cdc39986349f5317847d3c7750f113dd62ab87fb122222ca47bc8ff11ed20462fb83e103fa172c3d047799eea20423bbc7790eee18d27d2c52f0eee1bfa7d1c0fb09cd3e8629585e30a8d3e7e29585468a8710dc2a14e319c6e101c7184f9d8a56150a7cdc1cf0762079a7ccc1e71f2f20243fe4f598392060c7ac81f09f2b14140d54f9383063dea053c4550ae90296052800d014d3e463b78f8f8bc21e227c6c6731f1719343514f898d0e1d8a7c3c6e70dd618d27c2c07908d53da60b385271ed13e0e39a8f818bee1dbc3d04f7f86620ea27bac9111189232e2bf85271ee921de4658876921f24444874f7d821e0792433c33106d50f9e1f388669ed717cc7b54f7b8be20ef40e881f09ef30c6420c4f7788de22ae455890d111922b648188ac9eeb14f40d58f73915624343fe4f718ef61cd47b7c5f707aa1e827b6c8ab121a204a7b5c5971ebd3da629e8f67915a240c40581e69ecb19cc3cf4f638ebe3d8638687150c69202648688089ebf17843034f5d902224444384f5b83923b7c7acc1e71e6b204448888069b87064c76d4dbb8bca16442a34da98e6a368638f8d9b8b221d7a6cac44d08d536362c285fc847300f411c4d858bc610dc2a249058702162c0d748e789323baa341c6830d0215d2433c77b106b1cfc3d048298c761d34345406d845a1a0c0364821856218d2401c9051196200a3e4c64d0d41112641088ff11ca1b22128c0b31b1a088c6d482511b4209d4224881d120e20a441a8d951e6a36ec4338d9b05ce1f246c248679e6a36ec41a8d95089220744838da9016636341288da104ea239c7aa8866906b3cd46dd8449103a241c41a80b31b1a088c17082ef05da370c6cd4f359b5209446d084010166363413a84491e63207c4858dc190860c126d2c3031b0336fc40f44499b5202cc6c682511b4209d42244805900a208237ec59b0ae90d9611886fd06ca369412e47c38dfa15d2128cda904a2366c0598d8d04460adc6e08645056a360401a823b103a241c41487c284a336a40598d8d1e6a365413182511eaa3cc2473c6b511cd3cd66d480b31b1a36c411182d705aa36146dd80b11e69370e6e18d851eaf1ad47a844498166363411184489e6b0fec1c78f349eab01641118f55049a183430a82371e123d427aac223105220ac483890b103a20dc11b860f1ea109460598d8d04c6088c6dd835b1b620944483881d089308dc5e782350c8a37142248dc090d723b44354f538e321dbc3c44f5181620aa2473c66f11cd3d3e33786e09e9b17742a34f438b361a743b047c38166363416782d11b2a36ec13187c29e6717943c44251905220d41284f099e4e2072441c8c311053b567a5881c84a30e3c15382a50c2a00141284dbd88aa009a219c41d0a6e10ca6d2c0190679361e35a8ed497a3078447d44498caa02cc6c68029007a00e401a8dbd1b0e3604210854108912f3e1118649046d2f3635686c891f702a408880ce80db01b412e4765809e3c223aec75d0abe1d9246dc3050d1621140eec8ff11b5076e0ee81db004d23e6113838f07fa3cda47ac053004d239e1138829106a093400282a88faf242c3eb48698bce1e22433cdc305e636123d9c7b3001521960888302909b08941ab832a8167) (ReplayFast.packedGroup 6 0xc54209510f859e0e92886c1c52155442e7958430a17f03ac85f84dea2131a743b1510781d60492882c0eb03dd440e23a8ea4a1570744855510180ee242a374c885104d1b9637486e50c6943fe32b8444a1eb1e7c3d086df077243d427050fd83923b5a87dc1c903e143e629c9071096143de2eb8ef720e214e287ac8a5103607ca879c8071e3a2274862d0c503dd37ce0758df2a1e31dec3d350ef8cee3b8a876c45109c943ae770901b0f0943a60e481e6a1cf123c45a50e58e661bfa871c65b088d438607581f2a1bf113480650dd81ee009a86dc4470cae132a081c20301ff03fc0818026a1b342743c650d78ef217f286ac76f21a71cd43cf50d18d8e1e12867c6990c69433632f87f0a19714042fe50c7a18e14f2864d00b218f1a4446385fca18b155426e50c389e64032860c3c703a2411285fc5ab03dd42f637586e71ec142ee031829aa17320240f250b78bbe3c3285ac7750f153ebe7d78fb8a16715bc276508b819a422a858c76f0e7e0fc43d050af830e0dec7e4509b8896426a856c5c70f193dde21485d71eee402a855c3cb203d42a60258444a14f060c07581a9214b3eb445050a38ae607f2850c44d01d64284450504da09a14f2850c88f08d9427e2ca8606a10f1624380854b084e11bc843846aa13b171c266509b80de122284cc4af212f226c40650958ede0fd43d050938eba424634e8699088940f681e81a6a11f0fb43bd87a0814f228c40b406780ce029a846c4bb02dd3fb63808feca117176c404889703ca16ac25550899ee6069a21dc3ef2095024e049843b090d155e2ab889108d9419e0ec820291ff010404f419b8336419a450c815114223fa843c5550ea206ba842c5911b761c5c0af8f9d0352109c841c55508d5420622884e6a0ff061c1bd81aea0fb113426e48b78d1622dc46c507b808a110a83cc909013d41de2cb8602a0eb060c0e481eea0e702642cd869d207541c644d88ae88d3175c2148469201541be2c68fc683330664013506d8b9213b2835c3f51f0541a63438760a0cf0ccc0ae5065a0361e22831c49309c941862f086089b4b3694769505f8b56137282ec19902b922ae455846aa0b71c947ce50598a963cb41a850578d8e05ba82ac76f0f453c062ed81671f9210a478048b98f8222e2829c5e120a31654301504f8ca21112826cf730351412e129836ea09317742c68602a07b1d3c29e50398ede1e7a806c48f09b53ee62ea90429ed30cc41b34f599f3a3e7c0bd84449ea31a743ae4f3b809e111279bc5e51f393c4638f8f9e9e033dcc8054efb8b361a7448bc4890ade1d82488c5df0c0524363dd87d892170ddc81c4909808201142a2490780ca15d2481c43d1f39240625484db113a225247fc5ed20790e9e20e83a691fb17c47ac48f18bb23da2267c22d099d23be1138f3691db149c78048e38bd63bea46fc57b201923562f58fb88473192c11c48d1844a3d42467c2291e75230e1398f1083e717c40f94249844a0922196c22906590cae114832a865f08a4197432984520ca2126c2250499092e112824a8553089c15442a5844e0a92155c22705550a9e11382a6886310742184435883a10d211bc223046d08ee111823a89bb17b426e453d8a4e14f229cc5270a7107de2f881f683df17c40f741f58be207d23cdc5ef0f3513862f684e089b717b426d44df8bda137a11ac22304691eee47f87ba8fe723fc3f947d191fe1f4242ec8ff10b91db6485876c916f242c45b47b792161eda40fc90b103d230648588e280bb23c402e489b91e2226a3f4c8f10fd11fbe48187ee82af240c0ab48bf92062402444c90d11111f1648687c4912f243444b48b5922222d2430c91110c121be4378916917b21bc47748bb90de237a442c86f1109113e461844e8fa7230c3e9485f91da217a3fac8ed0fe9187e483861e8f67241c3d947e1920e1f823b6c9090ed91cc647e87308c3f233c30f48b991aa187a45bc8d10c3d16be46085ae916b22f42d74889917e16ba2abc8b90aad221e45d85568fdf22dc2ab47ed916a155a227c889089d1f36443844e82af1fbc0ab47c58fda055a02ec7cd00b9002e3e2800a8f771eec00550478cd2093e112824ea08b06340f8c5f103e1410e2c285fd8bd617f22a1c58f0bc6150a76cc5f11db13d962fb8f649f6717cc7d950118b3e40427afc5f71ebd0d9634083648f6b00ec3da4f57844e3d5a773c5f71dcd3bd62fa8ef48883108422044478842111a37fc52f0dfd0576298815c84bb08b412e46098be61822303c5f30c0d18162f986048c0717cc301454b8a56152a2a2c52b0a89152629585488937109424d44438842110a222c4210889139e2fa84e68c1717cc30544e98bea13a2272c5f509c913ae2fa84ea89db17d427647a78bee1e9a3cfc5f70f3d1e8e2fb87a2867b08c419e42018bf208020fdc5f903f507f62fc81fc83ff17e40ff47a18bee1e823d2c5f70f493e9639d8fa49b1f16546c74ee58bf23b92806c4ff2019080e2fc8202a0830ee480f503f88a615d281ec1ef0b56137281dc4510a1e122a81cc1871b1b16142f581af1f5e363281bc493099540d601f809ca067050c052462b8c561a82818c18706c13d9639e8f64a05f1dbc41a502d8bea11442ba502b90c6204a814c4730ae921fe36587bf8f7e21fa813c6530d4540960cb81c0a00f17dc3bd900688d3))) (q (q (ReplayFast.packedGroup 6 0x2f8c65282c3191a325c649840717fa0a848ff80950be617e4901c21d18c12ff62fa85f30bf22b8c56f8c61043a038409f8bfd15b94806182885f108d47fe2f985f923fb086c63051fb85aa0b7416d8c87195230347908f411ead47de02c8669049947d60968bb0a3df04bc6304bfd89e6327a5f6c4cd17c60af48f644cd899a190615d91ec899b190411e85bf0b7a17e48f78be923ee01bc5fa84cd02be0cfc0db83ad17da47d41c98a851432060c2c281a90ffa20245298adb839217540f244cda3de2fd48fb8be90c8208f42b4856b0be615b42fc855b15b60fe42668219021a0c7c0998beb17ba02c463e83030c2a1ad44228841180220b47938f21054a2f941c782ef17ed133611e864123de47dc5fa85b115b60fe45ef85f50b7617cc0d0820f23f62ff48fe85210a4611dc26651fd97e217d42f985210a46127425d845b09022fec5ff803b0c7a10c4440885f0ea60e228fdc9e90bea17cc57f84fb15ed2b6e2fa85f30bf2086c10e8097028605045f88bfd17d6101c5718adf09ee2b6a8fbd1ef047a47dc8fcc5bd0b621e228fbcbf5174a2fa42df85bd0ada156c1a0834503822fc41d68bed17be06941c98a18a3eb2fd45f485bf0b7a17cc1d68bed07262b528f9c8c5223947c62df85bd23e144762bc911ca3e30cc41d651ef858a47b62de85b10f152b4e2fa85f9150a03ac5694af999ba17d43a98af8a3d722ec41951e980be042a8ebc5690ad615b42ad8beb18020b745fb4c839af60bbc6664c7da3ae0c0a320cbe105720b1415f8c6918fa31dc6368c75080e1abc182884110863c9c46082a7072631c41a08c830c821b228f3c0350469478e8f18d3d1a0209e464951e58b3e1d8a8f1d1e31a1e09f464651e384ea0a0c65140a38b36167c05140d1806e10c479580d0a3c300bc76951df9e4a1b2a8eec0ab23b1476e23b8f2ca3b31ad418391d7a28a0aa28eac0590cd20c1c7a3cf470499474e30686150d95474605582a8a2eb0f748ba4fb38b3208447d949ab889a13dc26e49a9935626a40135175841245d28d3c5730f3e0bbc3d04b7d807e04b48d34b7196e62dc427b8b7c96e713cc27e8b72a39f16442f287171f39473623d8651008a111a48bc59b122d441e27a9106a1f314f477f8fd88ef315ec87c40bd82b202f401345358c7214d22a6c54d0aaa17f43bc81f0a3971bdc42651c9808a194423d8444a38f260c4a1837b137a260c4a188cb12b147162f285e70fe1470e32b865b02dd47062f386d90f1546fe1a8815b06793f467c0876f1fa146f6007801d02f946ee133826d1ca546e625f8520a36f06dc04e51b59e4e0a9a8d9c3110825431e2bc90c6a27f15e489f51b1819a04aa8d7c5090c0546b61098fc6a35744b4350514382ce415a78cd14310253be686b81ee8b4717943908f191f3907ae77c81e883c7078c2d181ea8e8719d43a151a98096469e05a80e291bb02e4071444f883e199c22788dd0d190d7e112822906bd45568aa88c68b4b205c45188150be203ac22687ef0b4a13728d2c6ef1dcd42e640980cd0bb642e28d1c58b0355468676e878a89331264013519f8b92080a6c2c58f1b09467680d878aa337193414e51999f9e1e928cbc0f101ea009a044c0910112009a7d7cfaf1f9146563bb91938f423f467e887a29edf1dec7b7519184120f4c20b518f8b8e131a8c6c1d903fd462e2dc8ef0a31323247dc40f788b203dc27351878bce3e9a374c6e9086141760ea905ca30b15e42ea88131e3a202434888c503ca402c25185fca307179c8c0c6dd0f15415e2bc85d90a0203342fe88e3118e16ac44b8691095e415c29e5135819644d28bfc4e30a4145f605c917b807e038a8bcc7a9149145de15683a4a29b171c3d1419d830e45320ccc19d033145d607c81fea2df177c8b74f9582ce15fc0e48f94a2e714443044a4d830e060c5264a678e561ca453350a387ba03e41004811a146181c2af85611021428e2dc85b707c2428c1f087a08c17165428c860a8aaf17b42268556919717640c388caa2e3072480f516f8a2e182283fc58b00f241fa8b6c44d1e2d43e62eb842921f145ae2478b1e9f2b06347ca9044a14f113485351699e461f628b3c5610c0d45961e483cd1549458e58587a9162145860c18f95203d457e02787f0a14f01e4853515d89b21e6a238c47d08e215d28adc6770cea15d28abd15709cd45662e8853ca2af0bcc2725155912e12ba838c5d7095e41c429e512d8c9e44b2402c237100a0eda8a9c18703554546214900aa29f1ca43958b2aa29b060c54c514b87a23bba8a4c31b0599451e18291459e7e210a8a1c80903d145060c190ab102a1d3c7d68fc8a27f1de488e513d870601dc0d3513b8a0203344715041a082104a89cc5971ff93df60c181c90afe059c2ec904d0a7a22a44588f1d101e3df40f75137916a201a82bc70120ad44d606680c7001710c4442800aa2670f3c2095131863244be1eb8412a25b19340b7512b8e32067c39c83d906de1d743af859b0cf205bc209864d051e1a8a894c5b50c05449e0378245053d3fbe1c18feea24b10942e651239176002a890c3b90825447e03d8128a23b17442fe511b84b2009a88cc6730c9e18d2433c5610abe0f3c43341b183b206c27fac33103620d2c1a481591fe91a6e129829a8d2f1a5c34d8634a22f3c7485551158caa444e35c8634a223) (ReplayFast.packedGroup 6 0xea657383a9150e0ad406285f30bf20c3c16382ad055e2ebc608821b046215b42ad809503820a640ad817704a6095419e8633004d2ebe2fa85f918c231b48f3881f10860c0c086811b17be47a45d74ae9982231e21d4cae90752300a61dc7190691300e2f98b6a95d30ea42fb8b6f07521ea45b6856b0ab63fea1d4c5bf0b7a300c6088c3b15d20ea4189863718b717e462d8a91878a0f0c1df8a9098b717dc2fc8c5b16220ef454d4c5b8bee17e41dd83c1154d18de31b8d0698772a1c15a80c50ad615b41b5836d05aa0b841634c298812102c6804c118be617e410e4ae98b7e16f42fb85f915d20fda543ca8723f1300e63b840918e92fd663b8c6d080e31d2543ca870b7e16f45fa4c018fba033a233cd5d08ce34525fac34115d30ab41d64a87847a2a1c573c5f315c617dc57485bd0b621ea42a88ae6950f08f454385f30bf22fd41d88c77043a0c4c5fdcd2f081a34125fbc133010e0abc0614bf58bee17cc56cca590f5a297a543c23d0bee17cc56a87ad15b12a162fb85f9150a17dc2fc8bf5150e0f2c5744bf58bee17e41de83bf151d2fb62b585f70ada17e41fb82ed06d92a761e683c915392f8e02b8aea979f17dc2fc83f705c20d4c5e78cae966f0f1c59b4baf8be617e4086821d175d2f7e2f985f9021a044410e8c0897af0e741aa832a8ecb0d6c12540b181620aa231bc40b1a9513162fa85f9016a1d92233c4071a850b3e65d82e11a950ad623382b5059e131431b8467056a0b3c2628305056a17cc2fc83f917ae101c10e8c7497af17cc2fc821d18ed2bbe1fe84011a5d2b4e35a82a88ecb04b48f44637821a0c1a266c6650d191316111884510823c8c7938239046a08dc001802f007218dc307863f0c92191426682bd055233a461d8cfb098a15048af44cd97ae35da167c2b508ce2fd42668765059e08d23b2c649180618fc5ff864b17f600bc01c8ba517c62f7a266cbf5046e0b3e40f88431e890ad62b4856b0ada156c16784cd0eca0ad41688bf68ecb119c2668aef103a3c9c1678ad318021d947aa8bed184a0b7c6b64bed85ba0b6c616476597da1d92600cce505ba33da5f6c0b105521abc8eb82c3190635a2569caef103a3c9c7a58ad30d6a3d5c154800515d61d963b282db05aa30423b2cc2505ae32fa266c2cf08ce13345f58d0717da0b2466b8765103a3d2c7938c011a2a0bbc1798caf1eaa305a600c6b51eae0aa460b800505da2bac6574bed859e341c5f58467057a3444322823717d320747a582e705c20ba460b8caf1a2a2f7602c8aea95a3018c01349e38f520e1a167c5bf0b7a0ee4777846713c62b4415a8aef103a3d2c5f482cf05a62f945ee805904912fa615a82cf17ca0d6c5f84ad193c6119c5f582bd1a22191411b881d1e962b446578bcf06b634025e7c24b049219bc02c8d1505d6305a568c2bd1a22191411b88270f8e0b945e68d1493c7119c26689e317d634141648cd7071e1d9440e8f4b1e4e361c68a82a7054a185400280b1049a305c1788cae8ecb088c2b4856b0ada156c11c8235179e2fe401c8d17098a1d9461f49e388ce2b444f14aef844608e411a8237005e00e431f86490c8a30045eb82c317f62e945ef8be318052b462fb85f9061e0c445698aef103a08dc3228bed071e2a165688a85078a2b625ebcbd718b635f46b98be38a824732577c6b51e963c9c7ab8d870552308400282d715d632ea569cbe9058633cc32286ad089208da4f1c46715a62bbc4f18be9058647b24f1cbe301ca3d5416c89e305862f924f1c9e30d5e33325f1cbe319160b7c6144c8b85860b7c5ee4c019aee0b0c5ff4bed9ab20b0c5fa4be38d8e1abc16c82df13c52bbe6008cf71af23574161863f071e35ec11b86af17c52b4e2338aef180233dc6ae82c3071e35ec357864515a52f8e8da881c95df17d42fb867317fa1bc416c82df0d56278c6798cad182a191402c8237103a3d2c124835b19b9278e4f18c29184219141c78ad3854e3c2411b49e381623d541548ccd10721914791823688cf13342df85bd17c62fb4645846715de32a464f8c8d061e0c4c16e82df192e0eac64d8c0d071e2b4c4f14c9f97fa0bfc1644bfd8ce617d42fb86b90de12bbe64585f50be61ad45fe83f90622325c1648c8d193e326c6528c0d016231f40868aee994b0fe435a85f50bf202d41768c870cde3294086810b00a63d241264ca598fa0c0c0028f46993f1b7c2fa85f90772361c17d82f71e4e02d40348841021604341814bfd991616fc2de8bfd1936327c646830f192e0eac1c78ad6993f1b7c2fa85f905fe0bec17b80b500d247bc0854bfd9916327c6468bfd05da303405885f30bf232948ec4bfd9916327c5fe8c86994b04349014bfd8cde32342fb85f9192e2ff41c5840b07ee0d4c651cf490495327e16a91fb0cde321a5fecc8b0d6a0a9c79388411e8a325a577c1192372327a575c66f0499119e57584cd08ce2f8a575c4cd0be617e457592030342328c1fc8311191a0e246494aeb899a2f8c5f681a119160c4c6468aef15d62ff2577c10d0d5e0c1c42288410fa23c9c1548003000a02c403f91f518192bb635a8c7c88cf17cc2fc91fd18c217cc2fc846704320c6c09d82a087131d4c900838895d7083c6304467994617d42b485f30bf2156c630821901c204fc09d8c9f09162ec42338aef15da13cc5754bfd899a)) (q (ReplayFast.packedGroup 6 0x32ea0cdd12f02e70ad42fb85f9104218dc0b983331a0e0fdc1a9819b23f20d6412c8341068a0b84177832886b347e42fc85f707ee097c8f18bcf0c9e096c350419b8c6e17e42fb88210666341c1fb8d0502e62fd415a819b179e0b841768a86866718dc41082b506660d640cd85e886b316ec15a88210c6e0ccc12f835923c62f3c12d82e10f920b221acc5bb056a208431b833306a605cc12c82e105de0d8c1ac832998ee30c46388c691902054c1c986b506520a9a2ddc82102e631e2199c5f70bf20fdc1998a8e833705cc5fa882104b2066c63c425982e62a1415a419b8ad6156c12d825905c20bb4177875f048208ac2df85bd0b760d140cd86131ec2009c36282c5018517a631b8821056a478c5e783330bd20d8c61d45e99a6609d464d417382e617a2309c5f70be6156c4cd417382e630a45fd433384be17dc2fc83f70666341a0b9c2b5104218dc309825f0bee17e45ef817307ee0cce699826905022e920b9c2b50ad615b40b982310666262c699836f04ea0a0412c8c9b17960ea41a0833f161247344cc8d71189e14dc6b141738ad617dc2f9856d0ab60db41168259134a07040b989a2934b15b42b5836d04b208b42df85f70be6156c0db819b13472c244cdc9a513361ea47fe89a293170ad42b6855b04620d8c1998baf07520d0419f89e303822b3c8e6898b17cb34dc1348cc297bf0ad441086370c2617dc2b685f90ab6341468383f717be08c41b18333179e0ea41a0833f1a2e070461f91cd1a16262e29b899913152f7e2fc85f71a0e0fdc2b5856d06da2fb41708a8785de305c66b8a871a29184e2fb85f917be34146838d011a1e0fdc138828706a632bc5dd82ed05c20bbc1b181b7182e335c68a8cff0c2630fa5efc5f70bf219040db8a8f07ee0d4c5ed82ed05c20bbc1b18acd17be0a0c6aa8d2919de315c3098c2697bf34bc6238c1d19ba346c309c1531eae0e4c194c61306512f6e5ed8cb704da34f25edc26905063322547cd330506359a31bc5bf0b7a0ab41d68637151d262e4c58c10953b0ddc7ca4a85950a31b2547c5bd0b7e0ab41d68337046247c41c582b504be15ac2ad91e3058e0b245e78a8f0c9a2f6c33c825d001a006c31a86ab0d421d7c38f87b90bd22a74630864b007a08ec40e8f27054e335c13b8bb897b713145eacbfd15ce0be459bc67904b92b9e031805f05f12a3e2de85bf055a0eb48f882b504be15ac2b6855b23c60b245e7864d0cf2097403181c106862a3a410c5bf0b7a0ee47778ae715260ee44b18820962b0abc88d48218b7a15ac2b685b106de0dac116825b066a3b743c683410e4620841644b098b7e16ec2f9856d0bf2156c10d821d131607040bb8027055e03c406c80c2931716fc2dd813b17ed258e2fb85f9131626941e58962953b15a42b5856d0ab632745fc82751a6d2a4e2fb85f918b62a4c54e8b3715552a4e62d85f70bf22a4c58a83cb16112f3e5d78d01191a098c6574baf975e321c13a8cb6975f09a41308c92974b32fc5e58ba38cf2018c12e4b078d5e0aa257cca8114fa1ea453f4acf988e09a461b4acd9af20a0c6a14a8f8ebe1a82543cf57107621ac1da838f0726341c1b18cfe950b31941348c7493c7351c1348cd2908f04cc20d4641908e19045ea4847850a0a0469e47958d5a1b2a320c283050a2f0a2f4c5f30bf2086a26cc03303c230021cacba517b62ee40888f57228a0c221c4cbf104d22f921acc34523f10b46087805500fd0b3e0e2879a856b0ad48d982ce856b0ad4168835919c202ac16783110b7a0314163864105960fe42fa85f30b6234bc36e878906820d1468f8c4b02a60e24086811f0a4235421c4cc7d0606186435a88451aba2144177832d06ae32ea1acc2b5059e0c442de82d1018a0b1c11e85b106b20e240f0878906820d1462143898ad617dc2f9855b14be29643d48ffb14b90d6616783f9056a031418882d1058e08f4320884707260b2c5428cf7060a21043f088450fa20774428839507ae0ee42fb85f919ba0e242f48a8f159e0d6426c45e9859e0b4415a80c506220b1c11e83b907ae19041fc884707260e54182884503ba0b2c1c48cdd150a33dc42087e10fa2217442885f90f2a2a2c1c985f309b2278c56444d9974617a40c690c1064e0d5c40a8cad05da19e42678c1504ba02a4088806301de2ee426c802b010601fc2c487ee871333745d183f90bd215ac2fb85f90ab633bc3b1875307122be45468acd160e06743478589203e1cbc8b64a8597fa0bcc1778cef182a32b408891d4908f0ed44358847060919061fc8d0519ae02ac31b839b99fe0e4c1cd82a48c6f16f42d883410f110b4616882af059e0c4415a86410c6e32346838be923cd18de1fc86370bea17e464d91e7103e210c4328303184a043408d810b00be2f2a31bc3f905ce0b841748a850c6e0c1464388451e46479a542cca9185a479c6c088648c6f0c144228f23105a479c5ee8c0c88cf0d5c52843a98b62156c19f83411f3d0b46167831122410b3e1d482d1061e2b9c16742d18b7e16f416883b91dde2a12168ca87059e0c4c6088c7918c20b6c16882d5181231a47aa8c64859f0ea454382b5018a0b1c156863705c20ba4173846717be2f3c2038c9718422ebc1674bcf991a2f3c76a91e697bf324c60e8cb7175f479c577ced517b918de31b83a895cf2bbc68283fb1a01) (ReplayFast.packedGroup 6 0xf141e08b2a991b094c6084c8b8e461c4c7c34c87914622ba641c68304b91896312862d0d3d0c6e18d841a80a301448664441a3861102640cf65235531ee24086a698f308f41a84c77a37e0d2263ac64d054131c644b84ac921311dc484844498db08ac630c22f058d12c6150869718c112b625685a1096131a663483cb078e2caa634cb51079a2c2a632c23d058d2c463928b1098c30a8414c86791dc5316e11e914898af11d48274c4f81d61372625c05f0139309e3958c2687330e641d94c4786c60cf2621c65b00961fc261fc183220930ee39f87a48ab7156c2e640f381e6437261bc8151f5a2f7a618c76f0f1530b615682fa9317262c11e90bb013d2c5617e8b1505f51a6e11e869a985313cc5b14c278e522cba612c97f1306009a610c0630141307627484ed08a2149260bc079210d2c465888f9e879f0f3c1988413221e0d9a588c58f20b12a9e115834695370f041de8b1095232a4454d8aa6814f123c07581ef014e137260ac3e31ed1304611e8298981b108c296857481b3036406e802698130b6416a87a69807385c75885371d71300674a8e9709423a6a5ffceb51d6212847594a9b877a2a6a5fdc48b090e19443f8495380be00fc05049518a4e175c444494d92a2254c0134949929a2524013496187e21cfc0cb904a8df70d441a386fb0679257e4af8961004d27b61de83c113d92fe61f4918c840307fc10085b922cd2fde07e8bf58a1e42025f8c76f0f42464c2af85a297db067c1f7820097d703f437784ea8c0b1444302855d0ac2139c2e481fa97d3175c8a84a9b87760efc54d4be584da47525f0c5db20112f7e2c58fee97b715ec7bb44698af611a25eac041236d2f462e890c68127163c04945298baa43a20abc52902ad1f1629487c48f9b107c3e64ba58bee2e92320c65b0c812f3e33987c89797177c8d74bc78412428a1f2c5971fed06c61f281b08473088c11c4bc38af21744864464f8b1a193a5dfc5992359204610688109777178483b4bb98eea3cca5dac3371f49126627584e908b2126226dc4f7089a136a480c48f12012ec60ec85f90eea179c2e64baf83b207ea5d4c48f13552e9629684230b3e1cd42ba4ba39c620fec1fe8e2c969f3aa46ee84a71d452d2604c851a96631ea44ea4b098e3205ba574c0fd09d92b3e04a86a2959b16342ee8f9c9527172c3c54a8f862244ba543c31f08352a1688b88a893371cfc4cd4a7b8eea1732535c3cb21c128b62e984f3091e455488e49e38842108c04b859d090d07ae2e881eb223926264c489a58b3e3ff24d1c59f0a5a108c39c899b832e15d21f0c3e12365266689f81f0931708f418d82a092c70fc47c148f187ae0cf2461c3d1082920861ef91b290070e048d147b9847a0d22327c5dd0a8919062a084468c6f1a5486746138afe23c22f4c5991ebd16ee02586570f7116c63d48b6a8adb08c411783ac8ad71b1431a43a9844a230a1cdc1d1203d0e5604a821a87130a445d14335904a1f4c03f42b58fa620920b9c173056a0b7416d8311062617d42de85f30b621e2c36e82c30a4230446048c8117c231ec08984d514090ad60b9831106262ba42b6856b02e60c441c48a9306de08b412d836b066a0c4c15a825f0bea16f42b485f30b62156c3c586dd1ffa46ac76e85210842258c2428f131d590e262df85bd1ddd0966031867f04b9066e0198bd082f3200c3aa41738ad6156c7fd8173056a097c0bc91e3179e19e40cd8063225e09720cdc19b04b2323413d8bba84b30a0413a8bb0833734046498277178505e60b983f9056a097c120819b04b247b415d82c5073605e466e8bf101560e245ed864100c6097433f8acd0d6a0aa4793884106120434088809d183a31d40db82ed188e23e4547438999ba02ac1fc8bfd1a861ad41548f2710820c2408681110236047c60e8bc31a72017c194c481014105e61cd91ed058a0aec15a819b04b205cc1fc825f05060a0413481790bd244843098329072a104a194c179073647b416282b5159e0e2415a839b0652066c12c91ed058a0a0c0bc825f05760a0413485e902e6448430983f911de07841c985bb07520d044f191cd17ca14dc531837914f50e565fe82ed17aa0e545d4461397b62ffc6b38c5705da0bbc0f08033184e2b3447d8f2f1ead17a65dc8cad174633ba0bcc2b5073609a4140828323da0aec0cd825902e60cfc0bc8379224216f42df817322960ad412f85f70be617a42dd839322c505e619f82b5073609a4140828323da0aec0cd82590b7a16fc0b9914b04be17dc2fc8179161e2a6459883cb0bd20e4c2dd4179867e0ad41cd826905020a0c8f682bb033609642de85bf02e6452c2fb85f906ee05e41dc835522ca10445df81b7149505e615a85bd0b7e05cc8a5825f0bd216ec1c98a6b0bf22a940e481788b77348c5df8d290b7632ca2f4cce5177232b467785bb85da2f520bcc2b506ee057c2fb85f30bf22d5c5528b4f145a3b5c0bc8b490dba461459e439ba3da0b1415d82b5033609640b983f919ae2fac05585bb067e0e6a2ddd1ed058a2fac15d8cd7056a066c12c8243048205cc1fc85690ad615b42ad8c3f11de07841c98cff07520d0468b85bb14f614dc5fc86dd0fe116ee3a78d0086b30b8420943338e2618d2194c32904d209ac5e14329996e0a045da425984be34146978283050209a46aa8bc71746)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c2c380eb03a207de2d281f699ef0ef467b518d9e5603524cdc5f71335241e0ca8906a31708b411782f8816f064405b51778bc2180a834c44d0bda162429381670bb241340d487010ff6200445988910e4e41a4801516d8a4e407440788868dfb1a8c35087390df9459e2c885e51fc506b61bb807703590046008833ca1cb09ec1378e4a990339dc1318e5e924b1dbc640470f9f46170481643378e1e0cdc8724557889a162c2ab88870ea61e1c7e543d587aa46ca491c9251246458a8b2c3110821458e2cb85e122bf2c2438c871d1fc53b9e0ec915e9c2b3e442f087750f1619547c08e151dcd457e1f48ef0a2b317847bf50bda07242f47fb51558e6a42f481c4fe38f121d743af8675203506ae0c3837b035535c67e790388e3b1c74326875c9adb07f47f18202974735b45d18d711c69454e1828845105a2f723d2c7350f4915ae296852f0b82170c2b544478ca2111a058c6af01612786250846308611c1e29b843313c21c1a8a8cb63171a1eb45c850f18b6243c2769c06d04ba01ac2ba4aef95de3b4a007c017001e02828a4ce2f04c238a28a0c017001e027289fce951cba098473a51258dee0cb215ac031056a020a890c63f1da5447e1318ed2a237093400282a8a22f46a45be8486a21f0f1447e508986e6454a305c20b0c15414628c90509e0b08447824fcb8b123f2a825c5d30a02410a7a2c2131e0934568448be88e13227478e81c91e891b3e2ed8cc3159a057c2138d1503c51816288860482db054c29b86f702da1b3c384448982da412c21a416b82a605aa229c4530911196e32d90a8a1f3166c2cb8524a1e73f3c24bc49709d943c65b68b9d0f5a2e822d8d0e90b622dba874c7ab0f5e2e7a538c5d10ba6175453850e1845608b414c42b5856a08e277cc1c90b06175477c4fdd841e2a1a72ccb0315fe1ea45824e3384161aa2710ce331c41070e1528f41049506fe0e181bf00be010405e4e519fb6330a0d1c5890aaa068c23645938b263f72542c57f0bb245045428eb48ecb09a43b24e3987b21052067c03303c2033a713c0a901a5388e7288e5904da3922710ce211c460a0c7134e339c6609e413a8e389c6738cc13e8e2ca1bf1cbc1b050dd8bca1dbc3c24f498a063d2286dc55309ae2222302c0fb0c0a082c2da85b909ce15c40fd4f07821a3c1c5b550d182ce45825b2c16711f92d0e0e883bd03e52cce59983cb077a2d92599cb33078a2d0a867c7ad17313dde44e8f1d1eed240e180911e8e371c6c2c8890295232a6c548460584161812866c57922b140fe2bc903e97d315ec5f44953825a254a842c5e52109432e2ec90f88b4b13e42d24f018afe3c02826c57f20990e9e01883a6a16742cc3d250c98d261d6a863c7170a8543162c887171f8142fe4fe87ad141942ee27d90ada15a47ca452c0eb114a137a856c4fb212d41e6128845920f1428e1f590f0a1371dd48c04f0b8c6e0a823bfc6930ec51df63be877f0c6e3c2c39b87608c3f187c38250999de60b7c2834e319c622d6a7d0c5911f41242e03e890aa12f227478e80eb20bf07d40f9855520bd35a62878d68a103143c0a650598a5a4492783cb5b0a0627f2553c231154d02360468f06a09f124c27442b38566132c2a090ac94470e04511504b8fea220281fc5d10a7140ae298852f0679402627d8b1e9fdf11ac03781c09f0b10fc2a24f7781d642fc2aa84e08a0f124c28390ec9ed30fac8c94f5587a23bc27a6c3d722213d2603c81289e8f174c86543db8e7e0f6c3d24f45891e3c7e07590c49ddf0fc4604836e99531dbc65440b78ace065405b445788ae15d20e2c1c503ed3ae63b589509d6b059c29e4d518dba03846a84eb18e4a244a756c49f12a138ee7cf854b0b1e3cb2718c4f716c5195e32b87f09c5700bc70bc6451da536f67b2869f1dc61e12320c04f0c81361e1568e2a906722f44194c2d87c630b26bec70121a12a6e1e28a9a9af71c946614d178662345a6bcc3eb1aef3d7c2af8f809ae709ac5f14d7187f610047174d6d974638ea6b4c45117d50e96118822f07492c462f28b109acf1134278846a9ac701a412e4d5d8cae19547ce4d59808e05f2452c8a5103607ba6a8c23d063a0b326a5c23d055a0b2243ec18310fa07ba6a3c515086e13226a1d02b074134f602f80269a73033421488ec9a6f436c264461f8c3e23ca699c323073d049e09381f29a5f0fac8c54d298c7e08ea691c50d163d347e1f5917694d707445354a0f847a283a68bc3e322ed321e2148c871a2d346e062814e9a2f13c486f4d15891e425c2554d11886e163c65b808b090d343e1c09160887b10f45664d0b81d6123c87981e89a0f1a2457d4d01819a42645f04cf787822c32643cc8719ed33fe2148cf699f714345ad4cf78afa175c29c4cf38e8240fa677c30115fd33a61bf837515912fee228850f17f50cce391833299cb12344444ce1905a1f62659c595193d11167968cb30889337627a8ef699af3aec2538de699a7109c84d4ccd89ea1372664c5650f3d330e2c68f4c997f1654228850d090d32de2118dbc9967195c1644caf8d8e12b260ac253182932b627f8f84890b195c3268484824f3c7c0934c8d861e323234dc30f0d0e1a6a652c5f1194932a639f879e994b123c07584f5014e07bc2a988891025327e2868602993b026434fc64d0d3d326e24789509927) (ReplayFast.packedGroup 6 0x180c2778baf06fa1d7c3ae8acb0aca1ccc343869d0d3218dc58b807917b62c6c2848495163e400c4468809203a2c340ec877d0b992ebe2cb860309de299402e8a2702ce2ebc5979137162e01e480c8d15161a2c6c2848b1f196e41a289bc5970c06299402e8a271b1e143458d8b1f091e313c842cf7f161932de0bf83e920cd313e2f785d90a4e073c80e876b226d2ebe02e8a2714ca1cd4847875b161a406403c8077162e1a7456545a9837a2c940ff8b1300ba289c2bf8a6502ce176438089f107023ea458681cf203a0ec480c87ab101601bc03c8b2f115a2c5c3b7900b0b2a363c3c284270c062c6c3638cbf09de45ac68041ff8e0208342f08fc70ac21e242e581fa837b27c459481ff164a313c4f88b29196e16a45868a6500ba289c0b385d50b0a17f44648fad118e1a445898221175e05fc2b98fc910060df459681bd1595313e65b8b250b522c34532805d144e059c5e184270baa16142fe88c91f5a1c041e9906702fe3f240d4806f00f201dc58b8acb1df6305e3a78b2c8b53299402e8a2702ce17542c285fd118e20242f5901d189e2c4a0ffcb2913e232dc532805d144e17542c285fd11923eb4447870103fe2c4c60b8b0d0bca16a458d8543162e01e484390851659421e843815f034e06a43a881a28b53299402e8a270baa16142fe88c71012073c7ec815f07c236ec2d44c1783fe2c4c59483d320ce15cc60b50bd82fe1584532805d144e3e747cf842702be06a484580791edf2c6c2a18b16982f3dbc59787a920022cb20ffcb2913e232dc532805d144e17542c285fd11923eb444788c710120fe41108c17161a07640ff83ed03ad305e3808a6500ba289c0e783b11f362f840af8b1b0a863e842f18b17182e2cb2354c2111ed50176354805d165e25fc4c187ab2179452e7a78ffea2531ccc88dcedd161143ce7bf8b2c996f32dc2818b168d532c4c354818b92fe260c0c590bd965a41062cf8ffb1e9f2c2439b87331db93d0e1e891b28b271c7c2c94eb9884e057c8454cb78a0240247798b1a989f1a44532853d20161c0475c4bf98e2e459a2d4c5a9165d2d0e0af8fd88b531ea459644398ae63fea0c5c14b00bb01740c583e1162507ce76e816e8317062c59487af165a41ac02e418b80ba01ce10385e880bb10e4594805d196e27c202ec4391652166402e84ef22ed01765328bf916263d0c58683b1152e33dc21c8b290b32072402e89111636176c06681e91a16201c58f8f1d0dde07cc072912909d101765328bf916263d0c58683b1152e33dc21c8b2903921e444c0897d2082032c06680c71636144c2848b17163e113407590971686201c409881710c6228c2708c4f0d6616a42d083a1073e3e6c1548153107220fc3dd88bd00e6062c7a7805ca08329945fc8b131e862c341d88a9719ee10e459485990392410458f80eb212e2d0c403881703d2078c45185a10bb2176c0af84dd164a2c6c6c2844d162d41062f0876f14ca07244bf89830dde142428690d520722c6c58b8b2d0ade1cf439d85db1dba07a43c2880710161c0478e88ad19fe07cc59280e50b4643ca7a1c439165225fc4c18d4787d63852685c1c9019a13d46854d119b1e2c6a65bc2110bd12fe621c86a9977e2ca221cc82108722c4c4bf89830f5e2cb42cf90bc8b933d847fb4455812a070221cc735165a1ebc4108b1283b71b1419941d78f5a2cba0dfcf6b0f562cb20dec1a90a7a01e43808f43162d056607c8bf882971ea4597408f887214544bf89830296289c0de808e8297260c4bf8159164a10e428a81670afe06fc594814b152e075c0cc81d4837f15fc0b385d9038e16e44bf89830d5238cc2ca8215152e2c4c0c181bf03b6022c22a8487084e402c45488b11e3a1e1c407901f1f920fec0f341bf8bb22c3467b83b116c9052e4c1897f02b2052c5924159887217242dc85151b0a351c0ac80db1a223f6a0a5c4390a2a06fc0b3814b144d06fe2bc85d50a2a06fc5138183196e202c7d688ad1f9206a475a900b00de1c043a78427165a166c3af856f090d32de2ea85c9038e16e486c45bf8af217543d787ad165a2cbc7c183b922c210245b241bf887214540a5c14b037b3ecc594820f16261ebc3d68b2d202a2cba0a5c97f1306023a05bc7af1659023e2ce80970b9616fc2dc81bd037e023c05b814a887317242dc85150872446a0eaca650baa075c0ea85c90b8a071c2dc85f912fe3e8c58f90410bfa13bc2798b1b21b2202c4568bc716261ebc3d68b2d165e166c8638735164a15d48058cb7084e446e06f84c8a1b3079406286dd099541060ec8b0d14ca231c4048f9b178e2c4a790c31f2082204c7908a970412106a820c5370e0220248208a9703062b6c0628391161a1dd47d385b92295410618f85d10bd63ae48c88b0c9d73202421381cf03ca031446883e116362cbc24f8eb89e4307248204391901214a40e484270ba2149c2f588d11636127c251888907222662468c5e70dba4362245c59b091506fe05e8195037d0d9e118822d06cd15c633786b5223515a67a58f271e42185446842978ad215742b8856322b60a5c23986a2a3af09348f5868aa3ab0724075887ca37f0fb47c151b98bc610dc26347a787ea04243d385c70b9613b42b88202a36f13f488e51b5821e06a28d7c5210a86148a8d6c3c1077a2c3a1d7c231045e0eba8d1c72b031a)) (q (ReplayFast.packedGroup 6 0x2c6c02e8a2714ca2ca47dc88cd0fd623247d688c51e3a16144f8898112fa2a5c10c81830392407c88281ef07722c7c07280e901ce3bcc58b80791f9606a40b081650f7620e4128916516263e4c67b82a51b0d09461dc8a6503c20fec128812a837b002c02e8a2714ca2ca42ea85851f72231c3488eb5164a1c944f88a65019a1274594800b00ba289c0de8b170a4a01e46f78dc508b300fc04f81fd802e038a0dec00b00ba289c53285d50b0a3ee446386911d6a2c944f8858f0bca3e7c75c8f9c8017299402e8a2713e21c040058a97030607240de81fd00f22c5c22c8b290baa3ee446288c71e3a20240f7810f01820794592815f0b1e17947cf445993e2017451381fd00f22c5c03781bd00162a5c3808d1114ca072402e8a27019a07fc59281670afe23b40608427100e32fc3848b1e83ff299406685db039201745138183159a330c213815f21163f64409880d0b5207bc44d8b1f01ca12ac2468eea83fb06f4532800b152e072402e8a2703061c044f881fd164a07fc58d85db019a11645668cc3084e057c8458fd9102622343fe880d0b5207bc0d4889b163e03942c484ab0efa2c5c2468ee888b327c453281ff163603342ed81bd00162a5c0e4805d144e060c59482191f72363446288c7119a3c7440487eb203e07a48d883b907f6094617f8411162507fe4f8800b152e06f40fe8b2500ba289c0c1870114ca150c58b858904a206a40af8cc303fe2ca4447918884a327c40058a97037a07f459287010a8629940e4805d144e060c3fd8fad1e3a232488281ef1f722c7c0728b291dda1424661845911fe09420feca650392017451381830bb2059c2bf81a90ff61ff47d68f1d10121a44464910501823f648058fb9163e031458d84271652124c2ef8509099106f6532800b152e072402e8a2703061c044f881bd03fa2c940b3857f03521fec3fe8f1d101207bc08980c083fb27c438084ef09c2412459441bd94ca072402e8a27030601e408e8117162e07bc409880901822c94270854316522c6c5a18cc2818317640b381e4801727c402e8a2700160304037807900ee2b2c58b84ef037a414c59441bd962e13bc8048451037a2cb40e6c7af0f522c4c1f08b2e837b1a7424540c1801613bc0de89f101822c4c0e68b290bc2083430441cd82124022091c59b1fed030600584ef00ba289c0608b250afe29940b385d9037a03944f8898112fa07345868f9b2032202c40683811f5a22b43f48b2d0352402c5dd8181030a191c5948503226a103409141cd87f2002c532805d144e03045928167037a27c403a8b29044214048048b1b020204142498bb10a6230bc5d68041184901d63808fa88017030459281cd1652002c03a8b130e0207f47d48b0c83fb1784532805d144e25fc4c1901907020df45968acb0b2e1d7434c8fe280eb1c0410685e11a2a15843c485cb07ba07f2005c1cd165227c402e8a2700f22c5c2ca849b13e2017451381cd165203045928a65037a0394005901d1dce2c32005c05d144e01e458b807100ea01bc2bf8a6502ce1764380898112fa201c405889d1f5a22b4259900b0aaa06042138647197e2c7c26e848f0922002a259c05d144e01dc5658079162e29940b388031ea22cb20e6c05d144e0304592857f14ca059c0de80e513e226044be911d1786233432387eb09662c6c0e680c514ca017451381671786109c38088d0839b0494471807500f201c40e581cd001512ce532805d144e27c40609143164903060de80e50182042425944e18a0614047b744b380ba289c59485850e0229944f8898112fa2c7c80491af1f72231446488cd113a223c7d687eb0966057c2d08b1b0a86178c58b8079135611348018f49024a069c0d4908709221384141863b0cca1a2c0658181030a448a2d0c05d144e29947dc88cd0fd6231c44b88c5113a03342478495199a2ea4092842708962c5c037858f090d12ce02e8a2714ca40247dc88c91f5a223c4638897118a227458f85850e0207fc58d84951752109c58b858f0a9107fe380805d144e150c2f18fa1162e2cb403c9086818306f4380858d0bba330c0ff80c10937345458940c18a5617e4532897f13060ec458681d912261dd48c386d50b9a030424d843d820a3f6a0ffc701159a330c0af8427037a29944f881ff03c616a40848b1e83ff1c045668427037a27c44bf898303fe16a458f8101020a39420ffc70113e229940668b1b0a862c5c661815f0b1a06f402e8a2709662c340e781e70b423454589843d03fe0e045964d15841a3f1a259c9f10e022b3466185dd0bf2076425941ff93e20174513807901ca069c3fd889d02122c7c27c907c837b1c044f881bd03fe32b45968d15161a17747d344b38a561dd42e68a65018a033458d84b3096e0aca68acacd1986013c2ee858d14ca32dc58983b10f562cbc86e8603097643fc2778b1b0a1a033466ec6cf163d32de106906e995b27c45dc8b0d159a330c02784270bba163421e85a9163e2f2c3018bdb98ae1d7221eca65039e2b34661815f0bba25fc4c18fd916362eec21e8baf89761e1480d87371b411df602e8a270896114458b8589195916a6406889b1016223c02e8a2714ca125458d8543162e162403c84f91b2912562ed80cd19b907fe0de85e1037a2c940ff8b130e0227c42d48b2d0b2e0174513857f14ca059c2fc897f1306) (ReplayFast.packedGroup 6 0x2c3d68b131f4e2c348559175152d049653285d500ba289c2c288ad2016109c866870117d213dc58d8fb9118e202409285ab03ca0314468412580ba289c53284f71f72231c40488c5113a11342ea8585115a402c21590cd0c8e149c2f584db1356049405780ed039606040ab81e7116a3ebc3f786f7072e1e6435887470cd61db439840af815202bc06040ed8a4e29942ea85eb0016043402e8a27130225f43dd87e3039a07fc45c86f501d907fe2ea85eb0d6203b645a81c901d907362c285eb0cd603b40c187ee824b01540c281a8818f0854786409384121042005c9f1012613bc00590491652140c2809009162e2c6c24986dd2371002e04989f1164a031c59485011636179c0928b2d210a024c4f880c71652140458d900909260174513857f001629942ec81670a7a22c440784ef039e43620b2c5e71efd04960638b2900ba289c0058a6513e23df40e68a96818f0174513857f001629942ec81670a7a22c440789f11efa2a5c04984ef177617840638b2d0c062c4c3d5855f203a2cbc8478b0c820b176475a40c78bc2024c27781048127024c59689f114ca049458d80c700160174513816503fe2c942bf90cb039e456458641ff818e024c5968597024a1774824871f1f3e3e740bd8bda82cb165c02e8a2714ca057c0b38b250bba3c42049c9f114ca0174513816500f22c5c049815f02ce1304592409380ba289c2c589f114ca049458d80cd01262c4c063800b03fe0ec458685e1177242d459286c7219616ac83841ff93e20174513816500f22c5c2c58a65024a2c6c06685db018e002c0f1880b115a3ad459290490a1a1c9466e416581262c4c02e8a270702162c53281251636176c063800b02ca069c3fe88090d223e6c75a81bd961a2ee4592416580ba289c532815f02ce35ec592412581262c4c063805d144e27c46c78b1700f20494592858d17962c7c0b28b2d070206f409481a6837b01745138b17089a27c403c8589018e2004448846b084e068e3928acc82cb049459280c70e3e32b2092c9f100ba289c0638d8f162e01e42c485df01262c4c0058a650bb2059c75a88b10f0e203c0d3901d070204068798b0c8127031c532805d144e27c40808b0d039e024c2ef81ff024a2c7c6c78105162e01e40b2820d0c022a5c0c191050b4a42848ea87270d0e1d2c3b18b2c82cb2994005805d144e27c48378f0d164a2cb42ec8eb5115e224418d8fe9159504962ef8509020b002c4f8805d144e29948248609164a08347be8a96812729940808b0d039e031c005805d144e27c458d80cd02c22c940498105100e203478e87e9024a32dc0728a9702ca407c8558b1f07722cbc377914d2165041653281cf02523f62049ca6500ba289c4f8800b02022c340e78b1b02c22c940638129018e27c402e8a2700f22c5c532800b02022c340e78b1b02c22c9465b8a97020a024a0b0c1670afe432a080c161018e29944f8805d144e002c0808a971efa2c940c181ff037a068c40a888f1f5a06a40d7815f1986193c6c28427162e1c7c2378753165906f64f8805d144e01e40de41ff80ba289c2c481bd9b1e2c5a0d1c0c714ca27c402e8a2700163df459285dd0b1a07240c1910503de2c7c07285091de641e4776416194ca27c402e8a270016040454b8f7d164a07240c180c71636058458b858900f204a477e416182022a5c4f88b1b14ca0174513800b1efa2c9406385dd0b1a05840b28c9f163d059606687090fce441a0b0c101152e04140b0809380ba289c4f88077159601bc58d8a6500163df459280c703fe03340e48fd9100e1c2458f850d11ce32fc228809301c615046e5416180ba289c4f88101152e29940058f7d164a031c094c15f1af504164f88a65163603342ed805d144e002c7be8b250392060c06380e503de204c40b8809112e1fa47ec812502be0694327842723523bdc6918de08203031c065c20d1db6158468a40c782ca002c02e8a2714ca2ca42ea85851f72231c3488eb5164a06f458d85e3119a1fac464888f13e204040658543018e2c5c0af81e100f209442a5812b165a109c21f82ff08de1a1c344898b1595032e005805d144e299459485d50b0a3ee446386911d6a1c9459240c782ca0584005805d144e299459485d50b0a3ee446386911d6a2c940de8b1b0bc623247d6888f101227c44c0897d0a8642f458b80790352069c2aa8181030a068c23586870c7a109c7ce854b0b2205ec59683831596041407280c703ca071c0e7820307a62c32063c0cb018e1ecc43d8434820b27c402e8a27162e01e40b28a6516523ee446687eb02520bfc4c5410182ca0584005805d144e299459485d50b0a3ee446386911d6a2c940de8b1b0bc623247d6880913e225fc4c1848b161a0f4c0828725217a3b2483391af020210f2082c165165201745138a651f72231c404800b0baa16143488eb5164a06f458d848b161a1c944f8805d144e06f458d800b14ca2ca42ea85851f72231c3488eb5164a361458b807902c205941e985e311923eb485e854b1b723b24833843f013e04148d7448b94ca1754005805d144e27c40e781e703d2057c0628d85162e01e436e872518b602946dc42518e3e3e820b2c1bd1636002c02e8a2714ca2ca42ea85851f72231c3488eb5164a2c4c2f18a6502ca0ec458686dd1d61059602e822100161c947224161837a))) (q (q (ReplayFast.packedGroup 6 0x18cc19e80150e322c2463b834b02fa0814160841a8247082409148038392461487e47ed8e721fae2fc819f18191f960e490b921f51f8e35686450d923c948f047cb941a2b040758b908f8b16e45494689877a2d52335c1830cd501ee344807b1b55195632a863483ef1ab40fb40c785ce104a038c071018d155e63985568f67073c2c48429019a059c47646bd844a19bc35e479d9b1609ac7254321864210423ccc3ed1aed1e4e3b78dbc8efb098c747461f820a022c323861e8edb1cfc7774749912a12ba3a3c0790b0e060c85087530d311cc60b385d90b0e1cc480187530e9a069c7b98eb48e63223444986910f0e40f2387c5d90b1222ac045443b833e1ce421d455380f203ac85088a10d0e1d8c39385a50fde169c88240a78bb607242f7848f09ea029c88288a50aa6204c3c988888deb16247de46b18bb2059c1e2910f0812123234cc0eb09f211340c190a51f9519f62ef8f448cd7162403c90a08c9f149c443461d8bb603340e48f191db118061b98187091640122dfc48d081210fa2d4c3731195168624085248a971d3c67f45418b6e1b1220cc3d70831146679282388a2b13ec77c450b86e6061c274d01d1f2e3f22270c72521b9137639a900689b739c413c8e68896f43946c944b3881e3d7476f449b830e3f2a246c1c90afe43420efc021004a077c82c40118e4a1794260854b1c7643fc008834e89171c047c8446f8a024402235c21522e511a603b845f83a221f221fc5d916c910f62ed8d0a886b3e5c844443383924582215c70111950fa62798fb887cb174c2fe439189ee4472128c4bd18ad07fe32890a8839719a413881ca805b0694016808483ef19bc26a80ef0dc622f43f24081834202020ebc38b067907561ab824a839b00ec21941cb80b2475a0dfc28f1f8906f60ee88388333082c0914185861e0b1a0a5c89f1026417a092c59b0e724422091c0f917d904061e083731f2903ee2ec8167077a0ec447e40f7833215d2076c3bd06ea206486040db831a1cbc1e681f6818f1074323843110f622043e587050c3a1bdc3e287b2816f0fa46e1408f8bce426a045c167201501762f2852b1b761c5c8e78785009e12dc87f400b80ba289c532800b02be059c5928d7b165236ec5968f330ede052a005c00b14ca022c59485e1011e2c4c10a80c720a23f1c837860922de2cb458b8577164a13bc2888b1b0bb22c7c5f48429091e113445488af08d22274448889b0d1213746b38ef71596039403780c506420522047c08b16521784005805d144e29940478b2f20a22c5c05b8a97041635dc837916f07da2c9458d8b0d17d23bfc80e40b781162ca40478b2f12fe260c05b83b91c2a33da05bca6503920174513808b16521784005808f165e414458b85891a1e2cb4057c71907c9023e532805d144e022c594800b011e2a5c0c181c9078a07c4409881510121a447d68803165a2eec28c8517162e2c6c2ed8be91f3606f2047c08b1652002c10581be8117023c589808b164a1eb459787af1b522cb2047c08f01162c94392897f13060f7c59787a9165a05bc38e9166811f3efc005408b80ba289c2c28a650baa022c3fe8fad10121a4446490cd20163ee4380808f152e060c56d80c509460e4458d91871619023e04587fd101202bc5898a650baa0174513858501161ff4348900b219a3c84005408b80ba289c005808b1016023c0c18a97015e037c58940af94ca17547cd87af0f5a2c3459691bf165d023e02e8a2714ca022c4648fb9101616142ea81a900de02bc58f84f31636179c05b8a97011e2c4c4018f9b0201023e02e8a2714ca3ee458f84f7162e002c2798b1b011e45d205bc05d144e29944648fb909de202c40a800b03922b6c0f785bf018a03945898319029902be02e8a2714ca3f242c281a9011623247dc88150a4e17ac06d8b17016e46dc22f869116361fb43938749165a03b40578a9681db124c02e8a2714ca3ee4277800b01f6139c2ae8ffa81b701745138a651f92022c00580db152e037c589880306fa2cb48398aca81bf082454340db80ba289c5328815015f002c0e481f10b7e0ee47df8b1281170174513858514ca175400588ad219a402c213808b163e02bc7e481a900de02dc58b84510a1e121c2cd8c16816f29942ea805d144e16148058427001625fc4c18be908c62c6c7dc85e70a16124c46380f70992202406280df01b6079456d8027039e2a5c2988bb1161902be2fa8a650baa017451385852016109c005897f1306060c54b80fb015e2c5c5f48b1b0bce142c24984e909ce03dc26484c70cfa158c06f80db0db2406c7dd85cc815f002c02e8a2703062a5c07d817f0b0a143c68481d5040607ec1048b130f5a2cbc3ce870f0b3602da045c05d144e002c0458b13015e05fc0c18bc7152d02be0928b17115a433453285d500ba289c2c2900b084e1c047e481a900de305c4bf89830b36245c3af86932251022e0eb8125162e22b4866870114ca175402e8a270b0a402c21381cb118e2024462889d0116191c0e68b1b09e610bc0918faf0aaa06040c290c309ba02bc07641238e021d3c0918b2c839b1dbc43441cb8ede299402e8a271f7213cc4348b1a811701745138a65001616ac246848f1636179c28a808f0992031406f80db0182201c78e81cb165e17dc3b785cd0ab2158c2988487011630920e5c05d144e) (ReplayFast.packedGroup 6 0x270c2f08bbf042a1e240d1894312b224bc3808f7d1379005600a89931dce25ba1f9c72b030e22ca18ccf9d068a1512167c3ed03b2401c2b98d6c83eb17cc212852d0bc229ea0b2c62502ca45644e641ef879a1cbc16790fc82cb05944e1418b8bbe082c78641658ac205944d689cd031607bc00a84dd132507be4db896f002a18c431686f1132627543d6899f03de3f744a141ef8f5a267c27985d30bda16140c19043118a3c7448781ef00160f3476b872f03ea169c2d6915d116507be18c818312b207240f780e51859062e0b289cd0ac20fcc2fd85210036008408589b7125e17ec4b789ad043a062a1f9c015132617ec290801b0042042c4db892f0c6218b47b886f107e603ac4b743f389f6382c4b783f313a9158631287310c9d10e62b084388e6307641e98ef08c9f267c4e6864f0f5a2752327d1bf0c4905960b289cc87e713ec3cb90ad07e505960b28625802a264a2c7c3b921f501c60b39088802b01c400a89cc824708548b740158246163c00a45ff8baa3f7a1f0c5f707c1163e3d4882113a900560918071136e270c5df894312b20e2c2108015004a068c2f0858f02fa26f44ea8a8512de0834304909f09de18944d381671c1a383c23287308b1f17842f988108b0f15845e343e187c220620c5c4f51be5048e2c38123133e01c42c7849112b214b42118595031617fc4a1899b09ed17fe07d87ab12de275439f87ea8317002c3d589d50316250c0c388a48b1f26f4091858f0ba310842f2905a8b0f01c44e64123824601c42a4c99f09232734234c7af1385048e038899f0a9218941c589a7139a048c4ac81cf0762161c00a802512860e040d189bd02fa17640b384910a76406423489ad08c6119449785171c3d1526038899f139a13de3d589d489af082c8b744918bb610a429d4469870201e48114419891e176c68043c98b160e0c234418b8716048e2fb85e10ede3fac0ef4071910e01c458486dd1359036e36e8b0880e317fc4db80710316036c09185d3091e13ec3b585ed1286410c46383f312a2073c4ac4123928a271427d812312b90c860e88c3e8247161421081cf1f72231c40481231fb2238c4d980c50e32234206dc0db110e2752091c42102be059c2a489be81b7036c4cf841907921e44318862d0de224bc316801b092225bc1048123063203e417e832104b9124600a80250042006c1ee83d712bd10661e4835307161084248896e87930f2403889b70832002c27b85d10e5e060c1e581d10ed617b444685270afe42ac4098815103622243f7891509ae1e6a27bc72f03060f2c0e8876b00e226dc2f68585203e204c40d85d1122a1e6c86d864f07e5106627b892f0632106227bc3d703da01c40c58fbf04310f264a1818b8fda0f240c5835307161084248d1cf101d0f264b7818b110e0f240388491031a270c27b83f2910f20843f6488187be104a1e4c3c7079225d23f6c0db133d062e03889a5031625ea358d0d721f513de27b89988bff01c44e145d18ba225542ec888c8ba317542e88886892307440e7894680e3036c4cf8bbf0b2e036c038899f1102124468a8968892326dc03880db133e1244358848f093a0054440802502fa17cc1c585ed0042149c2eb8f6b041a08544a380e31236073c0b384f5019a3f646e588070bfe22d43b381de8d63165c68a8936892301c406d899f0922177c786820d12dd12462cb8d1512c90fa61058f6a80e3036c4db8071133e3dac2f08421239e07440f685f3071608540ef87670ede0fa424888871246176c1c84491891e07442f685d712a20e4440990ab12690fa624781d10bda24f448c894512a2204c535439183063292038c1ed0b2e17cc06d838b136e17b421091cf1ed617845dd80710722145c6c78919123e281c0c18589089a149c0ef876f126a42ac40a87ef0e4e3fea1c8c997042a2482038cbbb09de178421091cf03a207b42f98745071626dc2f68015004a008400d8391127626a40c185270afe44140ef894f102620543b385d91efa059c3488fad1112022c85381a9092200c4038439183a2250c0c19105102a3eb435883f30dea059c4ac40db87220fa42cb80db0fda3ff449c47ed81b60fa42f989a30015036e4db83910fda25bc1f489430be607441c588ab0bc2077c3b788a101d626b41f989d50d6215ec06d48ab92b20fcc35483b10bb2342c49743e987d2270a3f6c3e90722250c3f689c2914324bc7d989ac8fdb081c7b543e987d225bc3f683bd03a21eb427b83f3133205fc0c68ba5131113de4db84ef09ee13ec4d389e3125d1fb61c8894287d31eb483589d487230fa445089c307d20e440c387ad13aa40bc005439187220fce21091cf13790e464db83e9114222941a987ed0b360fcc80e8809118e270c1c889a687e725543d683f312b922862cb87ed110222844de88a592b213a400548a18b2e1fb40c3800a8d63363c4d343e987d210848e789bd01f625621f2c4f307c90fa64db86b1084225d43b791cf0bee25a41c5894703be40742f085e7101225ac4b288c707d11ac64b788a11102256435889bc91431eb44aa86b11119224e21091cf137d223621091cf1371221e2108015004a008400d91cf12990fce00a80250042006c4a483f31f0513a61b984e89103108438f8acc90d33e647f845498b221c7c2a44811902220663b781de834710840d1480f804a)) (q (ReplayFast.packedGroup 6 0xc0a168cbb701a2335466d828119be2f9c01e8c890ace156461c81c103c20694507424981a233541248f4b1ae5092602b80d119aa0a0401e8c890f9e216c03f8387034a0d5c1248c388527034466a8bcf1e7a33d465587bd1ae5093e0998c4a844b337c5f38225187207840688cd519b6101c5364225807a32242e183450b661e22068c03d19120b042e185b30f1a336c1128bb7007a322415f8be70056337c2b38559068a30e40e081e1034a283c1a0826f19b232ac0b582d70fea304c3ed810f01a1092619f8cd8844b089401e8c89049e0b6c6718c39045622d45f38cdb0b8a170c2b2856719be0eac0f08249068233641b58355071a2982124c03d04923222127c03d1912089402f8293026a2f546334225807a322411283450493170c2d982c10f1908966098cdb007a32240218293045617142e0852d0a5614c42b2856718720afc1608be70186337c67880a900660784013805300c632ac112823706820db466c835702a629444a587bb04e21f6467680d5239a129c67342378b8616cc3c640d18152033a022c673046d00f666d804519aa09d401e881f1086034211bc52f0a5a193488940d199aa337c2038304807b011466a8275046a08dc01e864519e100f6295803d006a339c2dd8be6810b170c2d9878a808b0c4466f804519560b5467183fb0b8a170c1d5856705ae080c60985630b820b642768cf50aca302459a80850f2e2aaa042cb330796319c26a80eb19d6051c4ff405980aa04540414045849e098c295860d104a1f4c022864b0c8a192431f8ce719e233e467685bb239a2f9c5db803500ae0b44041807f08b606943208c38808b093c1a182db04c6183441287d3008a339c01e808517ce01641ab8cd904620d0c45a8bb700ae034405a824f0a5e0d4c298833d19be091411985670ab2335414c840704920b2425f80e3008e30e40e083d1034a286a1a1c60d00b20d5c66c852f06a614c419e8cdf0716208c435834319aa101c1da434384c618340228ce7007a304c5778cf505ba093a02cc60d103a3d2c127826300b109265db8ce70ac61564675848708c604844f340d1821a04c4041846319d5016612582490cde016467a82f3182502166338085046603442988351008214ac45340d18466098c0428cdf01a233641a18c3903c2102440240d1848a17142e1852b0a6215942b3832306da0eb40688c3900820cd60be81b718cd0346298815f0df50216306804519ce00f441287d30fba093c1318bb700ae0b440418c67176e118c67582d1018a00f4119852b058e051c16d8a07182610a47134045904a1f4c0428be7008a209c45d82630a56034419a8bb7239a11dc67690e30cd220a467c4335806a093c131852b0a62015c168833500fe30e40d0817c85a3043c2214045849e098c022804f176e30e402b81a5066a0b44221c11b18260b6c66a40d1810a2f9c01a826319d60344022804f176e30e402b811d066903466758be7104e22ec41287d30b8214ac2d980d119da19a4346845b1a6e110a068c52b239a111c5db845b00ae1faa042c827117620943e982630a56012c4558ced239a111c5db845b005e015c04280d10342229461c48ab8a56012c334868d0d16116c3a890e319f1183630682630a5622e2127c2630a56093c415881f115622e6325864519ce33c42dd91e717cd22ae127882b103e183688f8029005e00e45db8c39065722ac633424f99c60d6c131852b06561e3c40e88b9208e093c676860d223e00f40178ce7239a2eda45cc2630a56000402b911f22422edc3258ced239a339a195ccdf19c60d6c2b28567048a0dbc13185c50b8614bc29883ab067a3364125838d0c2e0caa45ac03f0a5a14c405a8d3c915714ac29888a7836e05f2452c52b0a623562450cc4d034a2f22443cc49034a2f122adc5590ab50cd6132802f034a0cd488f41f7822607da41bc66f17ba20cc371481b9dba42d240cc57b1fa920460b2821c901f08e470b8ebe8fdb1ad45f18f4105511fae08e808283ef016405481f682b7056c0be41d7870e0ed41a981d68f4f1dec7b4462b807a18aa168c02b05a106ae2c581aa87c30f541f0446f8ba611ba045c57f01151c6e32189e0820b15fc08241cd8c8e07322f1c5e30e3512c678584b08efb462c58a4731883a44d2159c5e505651c1e2c28ff08dd33cd45f046b187ae0e22327c7370cf24792318c5d50d611226202830481a3069404240098c8e14dc0688009091118ae32586e904710a9e35a8837054d18962f18f848b5b191c38345a78b4e16b445382830502365a2d6c5a71b2239a41428e708b4f169c2d6826b04da36aa2d6c5a71b3a09cc74745a784d209c41378da289b7136c2d38e2304d209c472a44db8b5a136c13a827d1cd916b67248e47050639322d3c26104ce1df22b0c75116051516311862a89f70c3c6a541938dde064c1fa81090f4e080c2b7906c89ef0f447bc41658bc218248bb8599042d00563128165002a13dc1ea8545138513de00a81651662270a00ac0150c4a059427d84f70bc2267c7e38bbf1f4e41bc3808867238d13ee00a8d790c4911a62af9038802b18942b083e7130613ec0b28375002a18942b0846903ea071c76c83c10e56063440a885906ba0c8c68f456189f613de27b816489f713ec4cf45458f5e267a27dc16509f61ea431283d513a913ee3128775002a) (ReplayFast.packedGroup 6 0xa2c040838906d60f5c59a41c3809a0e4c2e280c50b860a8c19183ad03ae3114553834b01560bfc15286630ce619fc62a8c3505060d5c0e142a583aa0b2a113c24322260b2a0ebc2a305fe03140f082c7047a294c05582a511de20f418084d8809b01341198323068d0756297852d2229013664a81d7073a089c0268d4905de356a026cd2d044e32e40ea82a3009907561ab822b0a5e14b432c8d5b0d7218d433181d51056213c79f91d10c320cb40a98c48844f34b40558ad3107220b411382a7197100f601e8cc0854f09a41ab866f0495075613481d4844f02ac569883d0dbe075c1ce82430482089c33c82a6844f08ac05582a3044e03142e285c10a5e14b429585310c6a15ac36b8657189235246a6803302a610743e08053066a009a168c6b515a6199441f88bd0dc10aae2e18cc883af34b405582a3044e03142e285c10a5a14c40eb832b103a0894624803302a60b4419788cf0c3618641a9835706aa0aac41c87bb00a632e4116867f05e2097406182ef004e08fc64c432b9e4e0a920ebc1d71ab50b46429883b0549075e0558ad310723c9c420840d054e075c6244225806a09d411a41d790a23c8c05582270066054c467832f06a60d5c1aa86110c3608ec3dd8053044a097c0eb422590ca08946058c8505da3262153c0ab15a63c9c420840d1aa60a4e1418304844b075c1458cb883af2cdc65c4081880e159c2ac81c1010223bc5d5408182360a0450c82a7034a3172003c2ff000e0314165404d818a0bfc1654007847a08ac0228009039a191c01b841d0156194c113852b0a62075c1128bc1188a34b46a0811b009a0cfc35a8ad31a3220e41c986f710a21f44469832f0cc6001c351845b010205f2112c1cd001208ac02281d701560894124811b05260cfc6248c5d080e2bb2149c1cd0456011400481d7044a092408d8037015617142e183ad0526101c6ad8d1d15a61fb437b8839197221443e88679099e3e2c22d80828527194c115852f0a5a15942b38aed1ab634ac1c98c7d0d5618d433c836d199e0d5c5624249801202ac5ec8bab178a1ad4569833f080e31f441c8bbd022221441c986f7174e2f5c4268bc905da2eca112c22b008a191c0558653050209a45ec8bab17662b4c19f867910722ef435088f70dee1d1438241d78e0214dc2ac856702be0704055852b0696075c0f088f914ae28441128bc11a82046c5698f2f019d08962958281114209a41bb8bb306c6298a0ebc5590ace07042958d2d178a221c1408a1c839b191c00480ab0456010c14a8225058201140eb853704920a4c25181a11ab6353c5698c7b10721d1447b870a834314dc01b8009015607841688885039a116c19580cf0fb21f543f98f2702e22b4c0d08d75206631fa195c10d15ce0282168c0ab0fbe1fe441f88fb02e22b4c63f8c2b049f06841274293806e02ac3da887b110a3c9c3ef8ad301aa07846ad42498e0200dc68181e1049246343da42498aca156425182931a19075e1158225008a0b0414a8647083a002405582270492128c0eb8d131a0630f468686b5067e120467e8f8b07261bdc33188d70555075e14a8701001202ac11382d10d6a2b4c41c81d71892353c19f84811a3a3e2c37b866311a5075e00480ab15a620ec435883910ba0a54021822b0a5e14c4195833f188a314c203848118f63e2c3a28679186a09a40eb432b801202ac06285c50b8214b429885650ace0cac0318389004e0dac19ac2ed01850cae5698839105a20fc35a82270656185c37b8d19196234942038269090231f4126810d00a60282195c8d30d7a198c66284811f150b461158045052a15942ac8d7505271d7c63d42498456089402282c1052a010c3238037084e002405580c50b8216cc12482d1067e0a4c26484811f1619e419587d90faa21447938ad31a8234ac667839323950cae069810d014a02840db805f18d6044460342d1806e02ac62e8c3d0d6a0aa441c883d1e521f7421880d308b6043408880a100be3012149c22b044a011414a8647006e002405585c50b860cfc1d68b3b072634ac35a82a9107220f479487dd0862034c22d810d014a06dc637424984560114323841d0ca6089c6248d5b067e1ad468e82a90dee20e479488d30862198c22d86a2844b1c0411b40098b8616cc004878a807b12740284009801200f41628c8881a30d541c68399119d0026149803d19120924021822501a2335466f8be7045614b429585310aca159c66d82cb04860b448e6804519ce00dc1958269195619e41c486b10d460dac3be841108b612041a0833f049e33ac67c8c390342047c25181e100110cae124852b05a247346738cdb052608945f38cdf007a32242e285c30aca159c1958c3903c2295c29b8cf9068233641d68a53071a0cd4671432b807a3224124804306550cd63588cab06da119a168c03d19120924021852b0a620cd40688cd519b633b4141829317ce337c2b28559187207843b1875314b90a4e01e823d1911092601e8c89047a2f9c5db802b01a2335408d822507f200f4644852b0a6215942ac82cb0482336c14082d1068a0cfc67c8cd9049233b43b0875118ce27ac107817c8493034466a8281007a3224121822b05261d140228cf5049232ac33c80d119aa0a0414987450dee1a8c22d83430f9e216c041838700a60d4c59b43438f1e133c04187d31092))))) (q (q (q (ReplayFast.packedGroup 6 0xcc01e8ccf04be330432184a7015223944748f290fe61f743da8cb919a207841a088fb01ae32c4607811b048205ac5d9824f18c5066e0678153800e0aec00440cf809a321413a8cb481531ab425386ca810308bc297852d0101013605480cf0cf20132068cc9504f2354a026c0d1009a3282068c27504f234ea067c0070012031405482ff06a208bc297852d0562195416640a9800e0024117819b01522f1405482811a5902a600380090342033c11781e10152070c1a082af02a62ef45e0840701a20b845e441c3838608da0a9c52d0a62010c56840a983860a04142823703c200cc06283411a3234ec114815305c6073460d8d350152015447d841d121907362e0852b0b6601443fb84750995070e117852f0a5a1afc32c8634834319e40d08281050a34ea0d0c67903422f4c1418bc08343001c0d08008819f001c00480cf03422eac1408c44834308bc0cdc52d0a62010c03182af004d033e117852f0a5a14ac0298c3304f209dc62a8bab05c619e48e68c0518a202a4088864b047620943ee80d3019e020635f8ff2807b020401e8c448103020400382eb001102060cd81e10342070c040800700120bfc06282cd045e01141a881d50cfe321413c8cc683870204029803d183623ec3ec8f2323ce32420d0c03d0102014c0038009045e06841308235103e210c06a8c1a83430bfc0628c0b11f61f6441681a1194206f613691f683430114166419b807a34b206ac111060d020601e8d2d007a3114003800903c208bc36180811a7614bc296823d048618d433f8cb504da296a040c52f0a5a19cc3298634807b001c00482e5007a001c00486c3045e14bc2968081048618d2040c081000e0ab40044081800e0024174800700120bac3398663007a08f429785310aca159c1b7833d06961c0406a8007001209040cd822f0a5a14c404082af11e9066e29785310aca159c1b7833d196232e465e8355071a2b1206ac2690506331a040c5670b8a080c295824d105620bc7a587d710be2104040840106b60c0c5288ac7070a3df454140819a9231340cd8c22807b001c00486c3045e0bfc062853106a20b3404081d50cc619fc14d84db01aa00f437d40d5868e001c004838b06620e8c06a8225192a30cc6428c9903c20d6c52840d5903a208c7a5886b03421d946a480d51899068665c8c3501ab101c0f083b2807b15942b3803c819f31642538c50810314bc2969118807b0b94174836e800f0bfc06282a3058e001c040867f007a08c415182ff018a14bc296822681030314040803d0462001c15182ff0aca15640e18341047a0b2c0228761019e068414180d514b607840e641a19aa6331c0f0826914b503561418560819f15642b2876118be30d462a826d0ac1020601e8007054602046228231018a34b464881e105fe14bc296823d04860b2c35c80450c6a296c69d867f04da32d2040c2330385014e01a8033186501361418c90807b013462080071a3a23e4690803301560a8c17f80c500a6033c3ec82cb05460bfc01e8d27008a08ac163403d905a3c8c01e8d29191d00f635c852f0a5a08ac32c86350cfe32c413691f70079014e088803d85e63062003c081009a02ac0038d2b1a3a32c45698f271082346420382690609001e0e1808101560a8c17f852b068208f412081bd000e31146a08cb51a8a00cc0f08ad3107220f441687dd1ae6033c06a8bc1023e12740d080511a69001e04081c3037a08f42978531080e001c62e8ccf11f207841348d6b11de075c52a40078102070c0de8407068202ac151852b15a620f479387dd10820a4c0298c3519a2331c01981e1000e00f406a40538102070c0de840701562b4c7938841052620e44168241047a0d04151852f0a6219bc1348d7304962bb45758353021a047c029833d071623bc62f8c5504920ca462941bd868202ac151852b1972356c6af8d2d04d206f43f68d53178a001c8e68d4c83af0e2c47841c385460bfc06282c6810301340408d1d038607340558d5b1a5a32545698f09044907361a08d5e8387020411682a30a5e14b429581c3039a354c33c8653000e15ac31a8d4d0dae01420e6c70106a1070e05581bd8c76356c6968ad3037a199414187510d1502060268081080e311468c84071a82078401983fd080e02ac15182ff0a562b4c41c883d1e461f7406788fb01aa047c08d8301093a479c0e1834100a22f046a28d350512010c0d041c399320bb46054081809a02ac04086790386317462a8ad31e4e21041498c44838702ac47c88ef0716073456981c31e4e349c42082931a310736297853103ad02060268081039a0e2c47741d79a56311c6b541cd83c223e401980ab038634ac6908ad3107a1f7447d82ed1831070e0f088f9006602ac151852f0a5614c419e83631a6235ac5698839107a3c9c79187dd1082089406780d50526326408d849d1aca0d045e480511ade07346b04081809a02ac2978531188231745698f271082070c19e808106c60e3c62641c3809a310419882a30b8a170c1d582ff018a0b1c11e825d188a0bb40318c0517560a044324081815631745698f27108220e4791804d18820a8c2958c45044a0a4c6198c5506820a2c62f8081000e4734628404d81560a8c2e285c30aca159c191804d07260eb40eb8c45068e101c0e18c5d15a620e4793882d10820a9c1498c3518aa) (q (ReplayFast.packedGroup 6 0x2da4221831d07560f4c0398ab887a70eac5cb80cb16d20c741e984438f562e621e9cb69137a26ec2f090b10ede3c140058a0707a6351c5a343d39dbe204c40481c907622f848c08b7e8717073c1d881e8863b0e2c1d58b97063a1eac5cc876f137a26ec1e9431d871629045cb8381075617840658ab90392060c3d58b990886002c3958ed9078220547d68859120a0d84037824501022dd43c9907f00fa281c57d831d053d0206040909e88872e5c3d590b117310f4e1fa91930e463e42084c109233e3baa1d5c38b172e1ebc5c941c59dba07121c5c0cb16d10566105815886ab098472f42019efe16e47aa41fd8b3a025c5fd41c58886244a065c0cb038a1e444dd89bd177e2e4c82084ce838b20845cc417989e62e4a065c0cb14f1037e00681fc8197071406f80cb02f229020e3c0cd0bb6123c384874882f3071c5bf80df038a080450387750bc21e2438083d507160f448888ab917322bec0c180a7171632cc5ba836f0b121ca45ef8d07070605e2100c21509ed071606f81c5041a178484f9061038e0d54100851e86ab161c68a41c5968e29040e280df06aa0eac4dd89bd22c50eae2f08b8b1966281c5478b7509b22e5a1aac5e108d62e2a0e2cb47148207140e38b7f0bb60eac503882106aa2e621d5c0df072308545434201841a0f74084820086ab1dac1c88ab8838b07240e78a9e81bf037c1ea877506aa07641e983ab17260714267435581be08d410c88c2846b0f447df41c596120adc20941bf983a148206fca79168e29045c98235038e2dfc0df8585039e1c6406f912b140e44ec0af8c79001611bc57d41bf972608d40e38b7f0e322c2438e836b037e20840e7800b1572061c1e382a709de13cc5cc8355137a2e2c3b5872f0b3611440e285b51fc506fe1eb81be86ab2ae41aa8b74879313b4190c5b50b8e1e2211acb931042133a0e3c49d08ee071c33e8b92838f023c52085590bbe071c304850909de45bc50390b71b1e208411a8b9716ea2e2c5cc87290bda01e471c800b030e0dec2ab423586422d1a0e3c1c70ab2363c5ba41c7838e15641068ab8838f154c24983c90ab2177c10a82351796281c2ae85771dda039452080790eea156c0e3887d172e0dec433800a879315646c78b750ab2083410a85530a12124c11a8bcb0aba15dc77680e51042290455c8a0700f2060c1e4845f168e14de0e8876b0796071222fc729172d0f265a58b9b08be0f241bd8537164d154e2ac820d0bce00542b1907709de154c4b391628aa708545038a410b2e00542a989b522c5154e0c185890be211342a94563972e156410a8a07041a29045c5841115711586075844d09f243d22acc49d08ee2e4a26cc00b09b2141483f45379e9a2bf2223cea5088e3aaa190cd8f0bbe42dc303860922de15dc2778509140e290455c8b75172e2e2c0c1866b06421a643a585a48a5b025c56744d98016430455c447796fe136423384cb08ed13665bf882101b6133e5cc87a9172d132e2f38f528993179c36e8c3088ef2da43d78b9688cf119c5cc446989da0052233c7ad16d1111e26a8dfc837f1c647f381be88870d04164436f972e3dfc5a341bf8e723ff438c8b090eba104c1b7859b0e3a06fa208c4f90e8d093e04b824e86333cb418c44079aba089204fc59b013d10061308e6e87fb3d840b743fb8f7a47da1edc13b0835030e2da85b901850ed609c82f8876735cc73343ad851619e46b143a3884610942728014873b430487e8a2e87333eac3b1438f8e4a05ba1c6c183020a22a42098f1d0b1d0e1e2eb8818870b17943b887110f110dae009802302fa2a9a1b1ca39170229d455a81051eda45c21adc5ed19350d5e27e863086ab13f415343439f561d7a19fd15b0d490cd60e88d4321810cc621484fd17850cb6375873d21450cae2348fc6860738d46c482871c810a9e0c185850c610a964f4850115e506563108629233102360ca808c85271ba487e424f8b3a40ea0e2c4e509ce1b7c07281c50f35092e2ed8f5a8493059c3ff8fc88477026477d4237884e40fa11ac597179508ce8d68a9907762a920adc15b0691040e0cf83ef0205089e31b875c844b2b3479d8cc283af190c01b843083ab1c3437f41c38f16179c07141a1802a4654378416b822a02c48a2830682a70f6c005403d807a364a06ac5d511a9033e0878d92807b00f473c4081a0a2085a029c659233501366cf82731d3100f613f8e4a8067167c7e040099442296c57d843f1515001e019804d00a600f411a881f1086001c0048081081610146a482e701aa307a040c033009a014c01e8f31046900f6026803d010230cc0298033000e002464a81e1019e302c0b5815305c632120cdc47720f505ae17f82e30535033e08880ce81030bfc0268081018a0b32040c04d0066001c040800882a7329c2e185650f3e297c205879722a632641738c0a8103020464a8679190a198c298840b19460ab41a986fa819f23ec79c8306809b16cc0a985c30f1500ce003800900660aec026826104d23242019c04d04c209a4648804d04da09ac134803d000e002411780c50a5a14c40678c451a8234fc5e08d3b0066078402181cd1a6a190c05488e9055e1f7401388fb00be306a067c04d04d234b2026c0cf009a03142e0852b0b66066c0b580510fee07342658cc708ee0a145d9416b809a066c66580cf186a) (ReplayFast.packedGroup 6 0xdf4564405d80e2062c24e906b01f6431c02e8dbb02be431c2a390c5173e17545aa8b7b1492002c7cd8581086901762fc81d90eea017207dc477172901d62ec821080e301c41ce856316a60ec403a8a0b087603ec7f58abf0b3245dc27784cf03022e1c149843d17c2002c5c788071016065c2868f1d111e22b45bc8f7b17d215ec214855502be3fba0c0c56300e20e745a9876b076201d4505843b01f63fac55f85530b3245dc27784cf0bb2363c2848b79171e3c5484b814b0fce201c431890307160e841198b0281f701c42a88353073a158c5a989c71396291c62783bf0ed6073c1d8901d100e21841d086b70c260e7c37b880b115a243c2ec857f0a76191c2f787050c3e23cc396878f0f364494336818122d901d621d85e11e0a01c421d839d0aa2066403a85530ab2291a03ac39d00ea2d5c52580fb158515461ce855080e30e742b18775087617847d4878b0e021b1c0388a470b3202dc7829177157e282c2779183170e071c0668b8f0ef214345bc4071873a079c0388abf0362002a2b1c39d00ea2e82119c0c5054608ca2abc015232d0d262f690e6868f0d1c1a44553877e0f1455244cf8392073c55240718a1601c221dc075073a0f8e1fc90f087a70e8c7d541e782ce079a1e1c4a71ce905567618e5f04ce39da038c5ef0afe149c2d4818700e20dcc39783c30aa61fec3fe8fad116610743238855121e1a4486f835f02aa0d721cec3e317763dac2cb80750bb20fe438c913922b2002c21d83f715220e74809900f0e6e1ccc1e983b1099e3d6c0af8b090aca300c36e8c56899f25b44b7911a87a7263c4c9911a873b01d41fc8567042e133c2358511039e1dac2858a37147a285c1e9839c88770f8c89c800b22b217842cb80751fd610ec267850b1282250c8af44cf87861cbc2f78527145626344c8857f00e20dcc2d481870ff61ff47d6855310aa243c45986910c8e0d7486f81558ce205521f1c07507c6404c3998737099e1eb44e189c12235133e80987330e6e27544e8911a87c714cc2ab856300160f8c2b387ad099e290a2b3ca49158203ec5aa45638ac61eb41e18abb0b7e290a2b1ca4902022b022abc5d91dce10ec3d68a43169a059c0e783b10ed60efc7cd8807101621847d6839f00e20c8c2ab800a88771764524816716aa3e6c4058fad00e2002c21d8ffd160a166c43c8b7a87c70f8c2b1440385c20a620f3c5bf07fe07242ec81e710163eb42bf88fd08063fc22b2c1770ac90cde3ba83368acb09041a845638e323fd21d5c7010755155e39c819f1f690eae7e0800a83f706a408e80c081ff03fc0fd43479fda0d1a197c50920c508ce1878c64830b08f4156818482ab1bdc2bf85ef0bb2149c30f87050ed223cc3cd878f0d660cbc0aa85ae84233d9c5f442078e5e17bc87e818d1e2d01c62bf807083d7061c1b98f0080eb42c400583ab03d601d42f48207042208cc2ab876f0ac6460c55f861d170d158e03a85e904220eac50545578ede17dc2f081df07623e443c58995154a27e48c187230e261b1c28f8b3d038e1b945a042cf859e3e42204c4930a3d08ce0f583ab1f521c8c1198985130e1e9a119c1eb00ea17a410383ab04660ffc20485631dbe063440a8859200e347c3938fcc846707ac7d4872300ea16642f48211040e0eac11985570ac618744d789b11a8d158e4b989711a8d155e5e5801507d60e943d34233926224cc6a341f38af634e20f5c00b03e60eac2ab856304661dbc8c181eb0ede460c55f8b87039206344cc84fd09e62de46b48b8e8ac710fc1968d2f0922272440d455b887e0cb4697881a8aaf0eac5ce44558abe15cc22a44e98bce1dbc8e0878b0f121b4c6458d70887f1c4c5da41eb94162d4c5c381cf0762140406681ea8833230436441f380ea0eac0c9801507ea1dbc84a87a313921cec39e8c8b03e501d685883ab00ea291a167c7231916147c3c541f599163e4203ac2cf03ea01d41d5819d0466106421f84e880eb0eac1678075130e26146a3407586e601d4465441987560ec43008b0e83eb0eac0fa82cf07ea1dbc2f08f811aee1e8c2af873b0e7a082c37386ef22ee00542778557130a2c3c4f98b210666073c1d887850d8e3b8420c8b1c8aaf180416741f583ea0b3a1f6c5df075f142481b41f587da1dec0ec83af03ea351a274ca9909d22a92167c2cf0756291c2ab83b90ab316fc55f45579b7e0b3c1d5800b148e040455f44fb9dba13ea167d02f07560b3c2a845538bb23f247b9808a859f0fe4167455196a6002c2858a468a3f40e436a8fce89ef0fd417d41c789ea071a007c03f001e038a26cce35081a38ba1b8ca2506e2287a1a6c17d0699124e37780151f0d110e3bb90d287e30f9c00543aba02a0eac1f8859707f241ac10b8f5e87e341ac22183ab12c60fc450b800b13ae43541e086ef217628f21f8ca1507e2124a221d06b0885133e55d80fb16990eae83583aa88bf166c3ad43ab815e117c4b184cf142e0eac7c144cf87f2086c2ec8f8321aa0ee42df84930af228dc00585e71dbe06344098631101213bc7bf8a2b05ba0bcc68d838a89273e0c1dc85bf0ede28d42f3855088d7145c488445f8886285c22180af07e33e0c86a8a430af20ee41f886ef001628f40c684f30c61110e7c183b90b7e0eae39a900707e20eaa1e9c35b10250eae551831d8a16002a039cb970196))) (q (q (ReplayFast.packedGroup 6 0x68c2f080b720a201743c9815900fa01cc08685fb00e22ab450b816707020dbc80c861300ea191c1d384651566145c75741e382b2068c03e805d00e601c45518a1707ce3ea41c0842b0015068e56081598bc202dc719860502b2068c3b78835041645bc19586df0c1213bc03e805d00e617642f080710016142c5198a3d146e11342148c871afa24020d1c5e11c6601f402e807309ae2e245248b7b08520dba0acc0b7041605643b788350f321784719820b22de01f402e80731456002c59c81eb167505665aa8159016f02dc0d1876f0bc217cc0f18feb03be25b416741e380fa017403981e321620c743b78a1707ea1e8c4a1894103e9078e0f1902f1545078e03e805d00e6122c03881e31456232c00541e386ea288a0d1c1a3141a01f402e8073016e01c45aa8a490702142c80c800b00de01dc6468b0483473fac560410982b631e205bc775016e0fac3d186ef002a0e946a340b7821202dc560410987f204246bc8ee7042d04267738ac0815f0ee46df89ec80fb151c1258071015e162c1c08d7b02be0fe408481e303462b0403e843307620f045aa8d170015078e2c683a103c610e450641e3815e35ec0af807102120e845c485db17722d547cd880d1136073c1c083b1204617742c687251f3a109c03c8495086a32cc5c841098b1a11ac0848bb916aa0ec4392854316f602bc038858b070217742c68f9d084e35ec0af8a0d00f2069c3fe8801101222440f186dd018a0acc1d784ef1b2a2e42057c07107f202bc20781a382120d4a057c07103462504057840e80fb01c42c5838115822e240e4807c8873082c7e3443584962dea207c7ab14910fce33786e2807700ec2d6416d807605b21f7c3a309310dbe2ec836e83af129c0eb41d58e660752045c5d901150eee018871a84a3012c128439f8f5e01c202ec74500b90dce87084b082db191c0b643718b160fca1b7c57f0a750d9e26a883684971eac03841039b1e32cc5c4843d172101c6038805d020601ca0bcc18d1f623b7a081c5470496040c5dc8179209213bc2ee805d06e21c946bd8acd02be109c5c3908b0ffa0d9c6598b8f073e0dba1b3c05d148e0dcc1b343a18e4a3e421b8c17920921c948468acc849705e4837805d06e2092c1058a0a84972ee402e839f020605e402e8d7b02be2e1c1258abe86e305e4824805d0a2e282a081c10300150d9e523849b16f104a61fa8fd08213412439284e109762b32081c07100ba01cc08481790bba163409483ef0c062f2c00a83710e4a35ec566817509763f942e5836702050dc60bd8624825304240bc858d07f241bc2358370821304a40d8805d02f204a45c3819902120eec1d0836f171d0eee02e839f87622d4a1b7c0cd02f216342ee860309de0dba084c58d0ba20fbc0cf8109073d0e8602e8a0a873f17742c687251af63d640bd81750c4e168c2e58102825304a40bc83f906fb41bc1b8c547042d0dbe39286ce825305e42ee8f0500ba04a41d88d1716a504a602e90b102522e821a9c725159a35ec0bd85e109c2020487f412982f201745c38abf148e176c094910e852717d43a084568467108c212846882f301741fc90f100e2017403980fb8ede3cca057c3f517e101f62ed886880bb03ec03e85dd0b2603ec03e805d0e3e330c0bd8acd0b2e0fe48379049042e11ac5ed407d81f644e407d85e100ba01c403e86a9140e2ae400580af07620dba057c61d01b62dfa03ec0fb177613bc2f08f6b0b2e017403883f902f2085c040810d08d614445bf8ab9001629045ba8b8b0782063476f83730b1211344098815102e3c744048fad114621c40d7900d015e0dbc03e8b9907621dac1c5840f23ba0cd20bcc5cf0bb6181c301902116fd03ee038805d01f605e411985e50a8e1eb47bf8292846705e486780fa82f31cd46d090151f060ee486a80fb157211dc52082a702f21bbc5c540fb81f643145c940fb911a0fe41a98b930bca151c10d8abb19263dfc1fb823301f638da1a9cda9202a2c8c51f837306a60ec426e8b4486a70fe480a821b1c6908461e084b281f703ec1b840f381e62fd207fc15f08650176038805d01fe08440d1837c809f36ec8e7804f0e2e068c2f0835317750df638b85e117760df41cec2311ff10df66dd91cf009e1c5c1a9cbdb239e1c5c2f18bae842345648358feb22722e645038bbb14822d1c0058373030e073c1d883bf0ed61cbc42b83230422103c439887510123eb45f08fcb16fe144c5ba42118e32281c18087b915f503fe02e807104221eb407f8547172503fe4468b931b7605d40bd83f9044210e479989c10b9603fa108c07106a60df42a382111b520a4a108cda916a2036c108437d87f241ac2338b9486a701c480091bf173101761f4805c83b3082c837405d80e201743d681d90b2217444e08f4f1b4108ce6dd91cf009e1c5c2f28da10eba1cdc39989c10ca243ac84841d98f5a2e4a02ec3e900ba01c483588930466433c0ec8547052736ec0af85910baa3ff45aa8f9b10163eb40058a490b0a4222119cb9520022d442a38211970a176c6dd815f1f362024439880b1f5a201c42a83b1239e013c38b8591148a3ff4595908907760dcc2a7840f034e09ac8498b0083b31dd40ec856d0bf217940ec852b1b76473c02787170b220cdc48990ff0d7635747d590c90c69062e27e890a8303139c00a40fb86e6) (ReplayFast.packedGroup 6 0x3d2c575403182e200c41c08e091cca08a40178d81101d0e066b9882b1e96207c4208e2b045237d20b8cecf1cc635cc0178ed5101d00c60188e5d1cca190c3568d7300ab10644154031859200bc407881d103e3d2c4218d7309120b9c75b402d87160dd412882c9017200c412880b9005e203c4118825104e1fd43e987c706d23a546fd8e9b1d3a3a3432580550d5a0e0436580e3008e384c0d2802d085205c21b4c36906fe0b841d2438b85920e2c1718e4a87170944164802f101e207c4218353071639aa1d7d01b03850e9e7008e091c0e192c3ca43759cd6392c73d8df706ea38aa1d2ce011bf637fc11c8d8109110e8674d8bcd1d390e7e46e82c8871712241738e728063394c72e8e571bea0454018822900aa21143e8807f034a38447128047027e038a1c0c13f1be20dfc7174369805e3afc7518e951c021914206836886ff08e41bac81f108608a21b7cda506db10347554369822a36921a9c2e3059107ae02f81ea83d312040f4434f80c619e41c480a1013a11cc0cb86fc865b0984322879511c223947a58f2315d6000470b432b80c60a44159432985de068218ec61504990bfe7998050859f13f453741e78902079a159c03f027a0ca2125c4a10c55090e6b9883307e508a608a8306844300dc08f84a32216035a108c569103a08e20fac037094e075c79580d683d704dc05041e98ce60a5481341e7828a14920f1c4d514ed07164ed8a6f00f2284a0d1ca0919de2daa0c9c03f189506162f08c3082f3124c16e8c6c82db0c4420d412b891e04aa0acc16d02b21a245b7416d95522b041df8aa282b30f141e58b3480e301e42c4888f1f5a01c2095c5f11112204c44f8f1e81270f6404940ed96b610a45af4075894e3af2038d0830de901761ee820d082d016e1cf807500b601741fc807103ce01cc799876f21e101c609580ed00e2016c81790e8821309e471240ed801601c4076807500b6017428580730bca43a43b7836881db01c402d87af169a03b402e805b0345040e11e8108820308847144075873e01c43d58074815f367c74b84631d2901d603a81010206064c07690b10762016c038815902da2c2c4fa872b06ea3b7c1e08d510a8e08f40bc8813015e2d1419186910afa0d1a0b6c05b087e0fac1d2832d061e13ec0c28ba308460054493813f17d505661d8805b169a016c21f83eb065a0ab46978d1f074a0c8c0ac83c113de25ec18981c482b3016c0388ce9001601c439581788257016c55d410382b204040c980ed0206002c03a805b00e21cac1ba818d1dbe0f04095881505fe21641b0824514120254608410380b601c46748103001601d42a3876f00b601c402e872b031a3b7c1e0812b02f2204c40a8323101222fc42c836100e62bfc5a6857d0bb209b47cd875502be1c040b69183069e24940288ebc8207016c0388ce900160fac1e08ea08203040c08083b100b62d32080c10102b342c4076410183c6040402d83f9021a08740ac82ff09b1078e081810100b60fe4086821d00ea01c45508abd03c62a540cb896115120dfc1808e2d0ede1db20f1c3b10202016c1fc810d043a01c41ba8e348207016c02e810303470fac1d284910ab5064e02d81011575052e12b807c824f367c0878dfa8207016c5cf4101873e01d402d80ed03260fd400a876f212a27043d1873d0e763f446458edd048644b48e1866081db016c02e83e2816f1ad402b866f049a20cc370407d847a0a6a03ac0710f5e290c02dc0710f5601f402e807500e6079c03e805d00e2178402d8f0500e617848288a491282250c519876f1f22460c3c587010e461c4c51b851f0dbe1b946438a3c80b701c43d5805a815f17642ed8b7e80b702dc0808103216201d40f683f902ca13bc2f085f30ede077c057807d140e1764038857d0a4e07242f889f7001624b4494892b07621cac1ba8edf02f206340768f5b1026205440b83250fde05a44048691117e216445181e906c219c402d8127140603243db882b1f221e2c38087230a3e0e1c29c87550dbe1f3424f81bd09bd049e6c78509140211345024103941a040608090b1016e049c03a80b702022d541de81ed00fa01740398567032e16640e485e100e20fe40b2810316f6052c5c4844117c210a44058ea3115a152a0a5c4ef13aa27440f685f323061b7428485c30ece1dcc0b787cb17220ccc0a587410d06218c699836c82b3002c095c07106ea0842080c07503da040405b85e10be61dbc0ef85f100fa01c402e807300163e443c585270afa176439583751dbe0f040bc818d0e021c8c3898813102a08a44048691117e21643f7853d0a721d541b0805b02c618f422e87310716263c204410180ea07b41fc80b707ee2a6c09381010015049e1d88b54820301c41ba8ea0816f01c405b837f02020f9c60a8b04820301c405b8375001502de05b892f1256351c50640b79a2e02dc2cc917709de01d40e485f100fa01c402e8fa90e0201cc00585270afa17643958edf078205e40c68813102a205c11488090d2222fc42c87ef0fd214f429c875506c2016c0b1863d08ba1cc40f4840b024e04ac0758273089d02de05b807d00ba01cc03a89d7141a04041f840b787f201d40f6821700fa01740398775039217840f380811f521c8c3898fc70abe25044a18a4906561b9451e8561146501d612585e1016e3c140f181cf0762)) (q (ReplayFast.packedGroup 6 0x767b08fab0ec61574342400f804203bc010800102e60ae43298295009208ac0718b7d001e007424083ef14ee276c53984f505f2353c1a7402d814202942cf890680430004010804b057200b41a9c0e114b500be3d48a80805b097c02c802f025e00b43a98307961229fa0c2c7af0f5629f40c28a80805f0164097802e8097008400082b906a6296c183800106a6296c32986790d46043402c813f025e34240258a771e4e2104184840d088d0d4e1458059025e0be2196ceab1d5239bc6fe8ea50d5a0d9a010c00100920ae401080e3016a0be2142c28504d639e2183c3071b260cae1348da6860f09ac13bc2811cdd092e5048a0b0f5228320f1c1211c7d01566cc8db71b260c144228841105a3c9c2b840218002012402a80e3002e007401080b501c2097c59b877d07ae29b418089da832304546c4404b80960a040b5ceab1d023d5c6fe40e181c236cc1408ea681c30a141418da680ab296c11e8000809736646da80b11b0500be6d38dfd1d5205ac740402d9d1236cc765816b1c090006000802d1ca6012c0178e6b04c63a32025c04b005a000c166402f8096018c01782cd007e00b46818d050002097c16480b9045e0274050859d1b1e141c00a80270322320c17182e11c5e3b94547821c805f012c01682cd00060b34017804b805a394c0008d9f04f63a32016c001059a0b2401680e10096015472580bd84d2395a02ac2750801012e4ed82e10602104c536402d80020b2416680b9005a0154731804b1c9646ec73091c91cba0db405e8e5e809700b402a8001009639841418e5680970b24171804a80ab000416482cd017209e413080551cf239ec8e48e7506da39dc05ec4a114e50156166800116fa09d413c8ea70097018c166803f059202e411791c906560e241d18027055a0b847728c3b14e62a045348a4f07962ffa01cc0391b160a14730403984f209dc6d9402d800200b46c582811cad00b6000827704ea369a014c79d04ee09846c94003827638ba000c0011d363a7472986450d5a00b46cf82cd00060e8c74b8029093a1b2c4728f230472385c74a80390972130c70981e3059a00fc6818d05059208bc02f82e7017a3a4c2e687970ede2a02014ce9b1d3a1ab472982cd16fa37ec1b38e6b00523a648e482911d2a128457940299d363a74322866500963a5401488d91052133474f845b0cb500a674d864511820e82001c2cd005a00046cf803f1d363a743568e53059202e409e80e30c8a127425e86cb0a323a52000c2cd059200a400180e113b6000472f8119074a37d2000c02900060b3407089db059200047638119074a3822000c02900060b3407089db14b60b240168055093a092c8278a77065a19143ca88e111ca3d2c7918e1700022bac1838df7023239da183c291060d0cb676281191c0d0c1e322879511ca0774183811909f2133470243079d860dbc752424b874a0b2202ac49d1b1636c46da8db7065a364c07089db02320b8c6c14003805a0b3416480031b1603bc8be400380060b3402a80ef8276016620d84d914d90156166802f807e0e7a001c029005a36c46da8db7005e360c08c84d5060e21144208f230fc2385c000800301dd00be0168db51b6e00bc1a98d9280971184125402f8c8a1ab40178e17000201545754029859a00a424e84bd00b23b3c7328ec10c8a08e441387c71176474c0258ecd0d161d4c7554059859a00a425e849d059201647318e5d0d5a190c36588e10f8e3d2c42584891cb60b9c6fa8bdd05c2392a02cc029059a12f424e802d05920dd41d28059074e381c1b48e7a80b30cac02c8ecb1d5218fc1b740598c8a01644728f2304723af41b78ea2874f016447088e51e963c8c11c8e171cea000457543a5818e0e2e5368405081a0b9c750437f97ba38021bacdb51b5e146402c4029805a0b2416680b9005236dc1b6c03f027a038a025c2511d8208e440f884306da0c12014c02d059a00a409f813d1b1100a601682c9059a02e40718029007e012c6c58db5101e1ab4322844886df19943a9840d11b50da675f8bdd1daa08e2114c40d1b8100be3568448805b00b4017836883c737ec82781e2805f00bc01682cd04523b1c09080e113b508a6017802d059a127407089db0242397c1148ec4805f00b40178369893a394c74d8e9d04531ab432291df1c5500be01682cd097a12740178ecf1cca3b04715881d104e3d2c3e391d3045239f41a9837f1c1108a602b824c805f0b240178e631cba1ab432186cb11c21f1c7a5884b1ae608a472582e31be900be164802f101e2074413881f1e961f1c4218d7304520e9c02c82e31cf501663228794805b00b403782a114b500b6166802d00b20b341b4805706de3b3c7638e65024200bc715882511061f4c1dd80831d82116c0ff436f9ae620ac7a5881f10820c1c0908e5f1c563b1202cc05906d3394c74d87e31d390166166802d06de0dd41b48ecf00b239921b4c2cd005a0b241c5836900b207fc7628e071a12078a1c5ce57081a0d645364381824204547014059859a0b2401783690c8a38ac0ff882508b61f4c02c8dfd1c0610340908da486df0b3401683811d9e3b1c7328645024200bc1b74381859a00b41c587e31d8a0e04754438b9cae397c1c0c40d024229b44ed8031825e106a016c031005905c635682428063015c12880311ca63a74017880f103a) (ReplayFast.packedGroup 6 0x9be6cf826f1d1902f60a083c5017a394a1e2c26304c23a3219fc029067e394a1dfc39903ce09c20a0c31102810c0e2768522857f2e1c5c187a9171107e60fc821a84fb16dc84e414182de1c640a0414780b6284a0a2cb8916be1eb45c14141877e0afc87883690ede1e2c2da85e50bce01440a0827d028a051c18183ba84fb14843778c1d05b641520a0c36d028229ca01ec369007a0a020a0c05b16bd00f601e814104f904d609a839887872b9402d8a5a87832dac02d8a7c857f0c4415f83bf877609c41b482dd077b05bc38c90f087770c0416e828187760a0216ed0d505ba3e0a180c3010777016c57243b18b360292075caf713d203ac54543a799023a921d2c9c1133a1eb44e84399873212dc7374399873209948728e568733362c1318da684e30e641388ea704c639821d0cdb11afe044c6c141cb8ea6072a1cfcf571be90e267668f571c090e061d08db684cf0e041c481131c0a099c6fa43899b9e099c6f4427d9c4a38a41338e4084e309c41cc427b84f639846c582871cad09ee1c4827b04fa36ca1c4cea704fe369a138c27104ce395a1b6c36d1d8a0e246f54273821e362a01ec2730079065665482d5032a0972139c39f04ce09cc6c543a19b323d5c6c1439f9cc236cc1328e78873339e4725827d1cdd0e262518ebe870337440898df686db335c25284a11bc90c662c6831886cf3a64746841304e20bbc7354353843638ba19fc2651b3d049e0938dd8866b3a64197c2711d190cb674684130ea60bbc0e58e6a822b045c6fd4001854600040b78115065a17843c586c1065e1c542cb895907310cbe19685e10f161dbc3ba876700021b7c5348a81030a29fc3948bbf1426017452783cb221a1e6a196c16f0e320614183c82115f10c0656c8a5485fb026c10c42ad837606d42ba411582de1c6489680010ce605bc1518ee3055a17846598114855b44b4000816f05462be43898492854708ac11782c88503297452a87af14b108867218e3d094238fa109c21301c5085609d8a868167035c0594213807e0a620fac1f504c209b473041f59c9609e473c41eb9cee128473a419196be064451841cd9bee09846fa41c58ca627920c8c1f5169d05c675e8e0117ca39d207bc5f901ed048e720826d1c51035e090811b1bcd019e1c08db10232360a007c1911be100060078e9d0002019c2ef80a114ee05bc3c5876f15021e5c74987191b1e29bc0c28a7f0cfa048c1ee80d71425019e584800114fe019c53e4001961200020a9c99f13aa1eb44e14001801e00040c28a7f02a629f42f08bbf0f16284c3b8877302e2296c1c18e8c82e325641158e8d08361d4c10a8e990d2e0a540e28d9e82a7003c74d8a7f12b229cc000822b0f522a043b7816f207230c432e8fcf0b6a1794362805105723a542538dd8801f2c2400740598bce4672007c00f030a29fc0338a7d1b1e19f45378a13014229dc02c8215041a035e4ed8411149d0286197855d1795019e3d48a8100cb179c618400f8002003c03380650142276c0a98a5b14e6010c02c820f042a284c53e83070f520e0c5408b4f1862197c8e240a1801e019c52d82cb05460c0453682ad14d220842098a8f15020ee41ee800b0ed60cd45274067801e0b2c1d28001001e01941448a7305960a8c17e83b900ce10345368f4d07be0f741e8800b1502293c534876b0669019e144825f169e476c196406580ca0d4c032800f0596019c1ac829e80cf003c0008067021a0614536840d02de1c5c02880d680cf003c165836d13b50196007800100ce47240a980651fba29cc5098b09052a296c53f8383169d0196000800f0596019c0a9817323920a540218653045601941d18061039a028422d848308e605c41c48574839b1a9c350845b090605c48ad406180c202740da841a82e32fcc6ab8d4d1a9e190c11041539612061205fcb5f16d22d6c1988b6a814305cc14a80430ca61a8c05080a50cea01842cf8fff22b60d140034065890207ac11980a1014a106c03280610376084c28e849709da17044838fab067d019e0008653001e0b2c1158171021a054c4ac8a7300ce02fc028871f073d02fe52d80d705020d3a033c001001e194c0b8815314e6256452d82cb04561a9c350845b0cf219d41b3805108ea11e40e68173029a02fc0338fdb09810d9e1b3826b1ba20f0c73d439f9b360e261588faa800f001c5f940d79bba369c7558ea9169e3a8c01580d70c861f7c3e380a883eb07d40d2834e83eb38746e484a71c31054e0b8810d001e0e2422d869d073e106c53981531bba3aa40fa84a522050e7e1c4869d030b29b40c28a7e871300041458171021a003c7968389073e106c5848153841e085453e8a1314fe1ea41bd815315010e7e0078171021a00041458f2d07121034536438ba07243c21c4cda71bba3aac5a78e6f005635cc67080d686eb014423a904886db0e2c0104369924a43c21b3cd7f1b6a36dc6d781d70d5a129c321887e83eb377475481f51d450d3e6bf8db5094e36ba059cd7f023e02ca0b8c00f0596276c1d28020822b00548ce40ef823637b46f581711ba100860108d7f0222360a025c55d09d9008608a811b1b8d005e08d8db6801f0084077800f0042000402482b901c62df44ed801705f20bec1448a5b22820c0453683d707ba002c036825d149e3bd43408a7723ca03ac53f83791bf9)))) (q (q (q (ReplayFast.packedGroup 6 0x194002888100010016584800500ca00041ac8001001e019400282cb00a200040078065000a012420d82cb025e104c0b7865d045a095c177823320361e2c2da81da80a33964058821501bd0126002806505920d64000402787b600e2000cb09009208f4024816f077a1dbc1a08005234e1f14032800100b6267c0078ae506d20d140ae8051004e0b2a028c22d01b2018c06f404980ca0b241de800505ca012417087a48093001403282c9004f0b9417080a8801f0014032800f05960d640328001004e1dbc3c5800f059a179c0b7865d00b60014116899f13fa2d7c0668dcd02520872013c065000a003c16583590779003e013823d001e01940808004801f009c007804907be4442024c00f000a009c12b806506b20b2414582890836104c1ee82ed043201243ae91e50b3e15cc1a281c0809308cc013800505120124032822d049605bc32e83af00b2406c05d82bf037e01d40338c00801f001401380650002016c4fe805105c20bb41648289001e087427b83bc804f02140028117004d021601380650002016c4cf8b09000a08b48788c8b02dd009e05c80650836104c1ee83d70432009c58480650002016c00280f702e6037c03181b503760974042868281bf038474c8e8d050e367a013c027000a19e43298b090d4102e60028173161243c41c584c9055632a42af857301be320a013c02700ca0b241ac8004807300e47298d9f04fe3a62013c0650002016c4cf8ae5059202e4002822d024209ec71091e300c600fc81a81b517aa087401381bb0a624174641833b06ca40441c5412180ca000402d899f059200141b48679045a0ac41fe411780ca04561778412821f0bb4209410185ca0b22071c067022a367a05ec10f074102c633c91aa806700b401940658622001416c8064815341548784065800a0b54028d0550779001658480051cf6045c735800100b602a412f805100ca0b2c1668dd1016239e431c8e6f018e1d4c6fb8865108a210c0ee88c10d1e1a2c22d819123a502c673d8e6b1ba20b34000805b04be0a546c9811b061a210c46081851fc2129c0c88e7708ea39d2032c051000a39ec08b8e6b0002016c054825f00ca39e431c80bd1cde104c15c80b105e60dbc73e40bd83ae01960328051022e0a8c0548295017a0882032c11701520a7c0028d9300a239ec08b800100b602a412f82990836019409782b9016101960248e7b1cd60ae473380b10d5e02d4071849d00ca048473b82511cea190c09f40b19cd6399c6fb914701610146028824d000a39ec08b800100b602a4878876f02de1e2c2f385e516be01cc6218e7503d603b409e809b0201064624e84a71e5a39d20c2c6cd0c1e1b4203ad1c50f15001603a80a9000a316a093c3dd04310086010812680cb01941254005961202a4002823d03ad0016002824d00ea045c15180a9052a02f616480b9007e106c09d841302de070c26485c30b7a1be405e8f4d07ba06443a18219090243bc15640bd884211ec8e681850a7e43bc33a82ad017900161268075022e000402d80a904be08840028117015201d4126829b04430a54164841b017204ec8bd41918bce463c3c54185886e3c6a09fc30511d61b2a077c58106ad01d609f8b0900a3045c166800100b602a4878876f0f16179c2f2805101de0a540c2807516bd03be08b82cd21e21dbc3c585e70bca014400082cb00b60a8c0548b5f06da0d3c077829f21e21dbc3c585e70bca014402d8b5f06da13bc1e0807302de1c047b28bd100b6267c878876f0f16179c0b7815f0322115419986c3071503be000805b16be072c29080cd09a2376407782eb0041001615c8b7d000904fe58481170002016c878876f02de1e2c2f385e5188609a409f813d027608845af413f822e02a414f8269022e0004878876f0f16179403985e702de310c2da80a904be3d948968ee3027e1dbc3c582b902de00042da805b0546267c199871309261b1209fc70100020434062805b07822d7c2bc826b09de04fc2878b6321ee10b42178e251b4a38ba135c0c504d604bc110426b8af2116c0868bf516c613cc87b8db11cbe015c15a4269a1e21dbc3c585e7022e000402d80a904be09348bd8b7d01720b2414a8004849b045c60880a882831ef46bf8d731bd901d65a787531d9601d46f4400582820c144228841105a3c9c13485691c0e38145838669000a0932134ce89037a37e20ebc117053602a208ac1151d2d003e0078e2e830b061402d8b6c822f0c3c054410f822e379c0878e02822f047408b8dc68397276c02d89fc82833a6c7358e991d1a37ec31c81ca815305040548b090002016c07bcae51042396205ec0f7043102a60a080bd1cd602a40e2ce79050639ba054cb09017a39ec13581410d4e11ec73a864308b632ec65c8e6b1cde09d472580430ca607141e28e7d1ba202a43df81d6817b050405e833503ef09b41348ea6817b09ac05e814107b209a458481730ca6010c0e28c7b06d234b475483c508263aac75282cb1bba0b9c0fb8dfc87b3050474d826b017a0f641658dd916120da40e28c7b018e3a7474b81f71bf50f660a08d0304d602f40b9865300862c241e2402d8eae1d6401643c586d21a9c350841b0906456c09d806086570f14729402da05200b2135c141065609da026c04d04da09ac6d942779cd609dc6c9432b828209be137826b0655) (ReplayFast.packedGroup 6 0x45a47134083823e0444701407f80ea44fc251803707f2031c042830910861f5c71381cc809737646f68dd100ae454c6e3403b8062000432680050d7e08bc87886dd239201fc041869d0d2a0254048803b0a3604dc025403b8d2a1a748e78745000219341d18fab0c6e3d8480d81450de61d7c3c4855d0b6a13941e0815b16e6119c70d8ebb1d9210a401d408380fe00c400086dd2392001415b82bd060244fc02b8083028602f2041c0750946051203fc03100021b748e48005056e168409a805900ea397c74b8ebb0472207c1148ea480af37646e882611b9d00c6026829900ae013401480310002001435f822f057a020c36e807f0002193420d813904663eac38c875f0aba11f41e4851a8107000415e89e9018e008203fcaff001e27a40a8814d041e08240728a2114b62a2c0e490751026202429485ff02be36ec57d4057809a00a414c8300809b000415b8004806300c401482991cb100c6878831507323962007c00f00623a5c06b8db08063047408f8d9e801f376406b8d7e800f0bf42924005800e403c0008005000e00c4160800f0cb208ac14a86dd0daa106c026813305f101362d083a31f563fec80983b0806300c411e8004809708cc80d8f611f561e243af85b5009500c605a80310002001432c800f000e08ac0dd841b0826083c10483b9076a00261d18bf9001100c605a8001000a001c36e86d500020b1432c822b037627a405990f91ff625e47d5402b809a015c735400f800e403c00390d5016a001400082f90dba00ac14a869d0d2a003c01880fd0a3500c600280b5000e435417c802b052a1a7434a800f00021b54162865904560e8c0a88fab1ec23ffc07c821a801f000436e82c50cb200c429286330166003a015c0010daa001405a82f9000e1964115807f0056010c573813701461c641d1834280ff000436a86dd016a0be400380050cb208ac0158043189616841e9901280ab3a542518e9680630b14115813502a602cc7708524805702d400390d503760c02003c0b5000e04fc00380050002005e11585490091001e00b80b521e20be44238005047a000400280b5002e001c87882f9058a010c72c8c4b083606dc0d18af8800f005c0028295124a005c002829502e600041628043016a43c417c88471896018420d81b7022e001c6814017816a0014000802b00621e4402a8017021a020c1fc82c500fd020e01580b500621e4402a8057053e0a0200bc0b5006204fc01580b500621e4402a8057000a000416280bb02ba005c08d8d99038636ca02ace6b1cfe3a746cf804d016d00c601580b500aa015c018407f80ae07040854057809a075a02ace6b009a00c614f8e58805700ac0e28005016a02ac01581bb04560004140876f1eca3c3c0f5850f002a0122015c0ab021a02d400090f105f200c4015807f21e20fe4085830b15f2015442288410dba20b479382bf034a032473e8e8b0552015c18e407f816a06ea015c005016a43c405582f9006204341158e6b1d3a367c6ec8057005603c407e80f5002a06ec5f188310fa6106c746808300fe04e422d80ae815705040e280aa82830644055879103ba097c05a81410176057408d8da7081a01520f5d0390e7615bc2af876f04560e8c2438ee105fd06460f38004802f005c6f640ab8156001405a824b03ba079c059825f00021b7487883f904961484268819102360152055c005016a07740f3825f1cd639fc74e8d9f1bb202ac3f641e7858a00020eec0b5124a43c41fc81bb01ed076e0a1841a83af0a146c941c5816a04fa0e1c0ab05a107061868055108a20b40d28e7d07523b320d2d1dd076502be05781a50fee3f6c70941bb84de09da0d1c1a3036b07dc0e241a39cd60cbc6ed41919bda37446ea8d7f0d6a090a059c0b31b3e376408e8e9682bb37b46e88dd5016e35fa0a0c15d1cd5042e6ec81411ba102d600082c1000b02d408582c7000a0be40968298830b1a7c2b7855f222d057673f8e9d016e367a09fc3df05ed02d600086dd000a042c16382f9016a084a09ad0bf1411042e1878004817727f450587af1411001605d810b058e001401882f88177042c05d800507f2000417b83d707a20f7407b86dd0db60ee4090caff12f225dc0058ad715160a945fc818d03a2266457d40bb82160b1c01480cf000a042c163802900ce2b9c15980ba822f1f24353848322b5042e1888004820345e452340e19ec23f8a067c13b017b452471240bb85f20bdc1ee8ae7016a254c085848308e6141c88b4005800a0c0486a8280800b001416382f900522b9c096806700020da486a80b980ce00a41598075010a068c85f85010dba0512042c32b1cd501d674b83551ced019e0fa8e6b23763a62014c33f005239aa024c6db0a3d00161dd8005026a0b6c82a83bb00021b7402483bf074d012600086dd09de0e8c024805980b20f02032cf6120c901662808144800b0eec0028df71bea098c6fe4005800a09c2024c6db001d001600283c100b61eb40288a80801f2824495800e800b09c40028e7d1cca098c755400580020124161810d0c9a016414b800503ce120425a8302800b13ac00283a680b3043405e806500b209cc6e74065819e374202cc66f04ca36641c086b5107e22f437184d10dba1482024c00104661934189804880a30b744924049923a27ec007c51f217d001626a8b628003)) (q (ReplayFast.packedGroup 6 0x1ae436d8c6d1f061bbc0bc870d00b101fe35c86731f1a143c23e801518da1722029c6ef0dd60bcc175800f058d00ee25f808280632db402d8a7e803b0c3c00380050dd6007436e8000803b08f414d8005000e1bbc0188001003e1dbc00e823d00fe0af401d82f31f0606143d0403b84be0bd41fa80530d3a02ec071809b043e38fc01d8e2e80a707fc7898e771d76397c70182111d0d00c60028007003a08f403f86ef00620a7404c813b00a638fa018c005000208f4018801d000a001c377807f003e1a7414c813b09b238fc7188b6a80ff000400e84bf000e001403f80838dde148203fc01d047a04f414c405396e22ddc5c184f1171901360fc8574803b007c003800500021bbc375804d00a602ec03f8521003a0024179800e80ff1bac37786b90db201fc0078c61034101fe377801505d20b1c11584e880a7001400386ef002a1bac3b7801f0002014c03f87a1001e1cec163822f1db901fe1fa82f3029e0e540a64053800a001c37586ef00021ae411e82c7045e0ba40d086d91692014a026c005000e01347c140578a3611c402c403185360a643398c9c803f2084003401d858e0bac004400f8d7208ac32c81a0800f001c807801f0062003c000801d083601fc09d805680ff0074018800f000a104c026c2e918c900760268001000a007c35c800f000e00c403f8295058e08bc00e82af0c661dc40ea8339011101fe0078031182101d63d68a80809b0004002801f0d7219cc37880fd0062001c0078057007e025409e82bd05ea01342b787570642455a026c0070002001435c800f006219cc36e869d088a473c00f86f101fa0bd401a864d06d601947b085b50ebe15748ab401f8062001c0078005009a007c20d841305e60f7417482c7201e08ac000871d0d7219cc14a8021125e017e31a8fab0e1a3ffc10c401f800e403c000800f0062015c00f84bf0b41007e00080050d7219cc00780070062013402b869d08260bcc01a86dd0e3a007a02bc2c5053101360188007001e000400286b9026a01341758057058e08ac32c807500be010c14a875d0f0600b433d876323ca027a03ac6b90166138c8bf86f10a4612ec339859b08a5015e02680010dba2df400082c500620a64007404d826a00c40038001000a1ae4026802100121b6c36e8c6d0b4243e429086ed02a621da026c031000e003c00080050d721c7480786730d3a1b741628525053200d400fc4590b3e45ec00f804b9ec20d0a018c30f001d00b60a98064803b054c31b4007800e00b402590f0800f43c4016800f009a01d420d84130086015c1fc825f000a0004174807f000e043404c814300621b7422282bf003a0c2c0b88845094620b473b8e03037a3b0a003c07f21e200b4007804d08260f7420d80010496002436e800680ff079c03ac057005a0a6c0074057809a00b4878800f00020014339869f0826106c04d8099024d0136016800f000a000414f86b90ce61bc434f8299058a0084840824a805b43c418a800f801e00b402b804b809a0012007c02d00ae012c002800100ea403c00082c50cb208ac35c86730de203f408384e3026a003c021809d2026054c7d5407586021ae403380290ce6017c17586f1058e03f405c402d809600b48074059802a146c7d5845e805b00b402b804b0002001435c864d0ce63e34378859b1f6e143c5fa80350b6a171c3c480650e2e004c6368bfb0276106c1d2402d8096403c02c80570096000400286b917fa19cc7c686f108a23bcc01681bb0002001435c804b00ae01645fe86730de23e342288ef30c9a00b454789e900420af417a83b907ba0f44090402d8c9a168401a84e70b6a17042e380650f12004c030802c80b3012c807813500ae00140008059058a00840f4800880b3000400286b90ce61bc47c68ef3026a0c0402b80290b42016403a40578096403c00080050d7219cc7c686f121320c44180800106260c4409a82c1077e01641d3404b800200145e78e5900ae012c87840579cb22f3c1608270803b37ec74c8e950c7a0cb2004c0090106007202ac133024638ba026c2f30825012e0da8366806337646e880311bd100d62118425030100260258dc6800b0024002905505ce00240008005046608bc024401d9bf6044c74b40098002001415d803500120a6c004803500ce002472c8001000a08bc35f89790039012e6ec81191bcd00ee08c8df0806b00d400082bb000900d601a8315006a001400082d30466002435f822f003a0fe413880f6806b001400082d30466002435f822f21e2007638e801c80630fec6e3401d803a1d72004c001000a0aec00086dd00760134018800908360014063825f00020af41fc91c900aa04340a180350095015601891c90002193400286bf009a00ec00480c70466104c20d82bd07f208bc2d0804b00aa1a547d58f611ffe049a02ac24b057e020c02a400980021b740008005006200ec02682bd010a015c0ed91c90002193400282bd021a0fe411780c70836104c025820f04120ee403f800880af472463d8056810b00c48e480010c9a001435f803b009a0af42d08057074608bc7d580c7083602142cd86931ec5021635180a50cee08142758f1300ea03ac70140579cb20afc02b8075094644fa01ac03506122114791882d010a08e47258e6517ba37d2042ce7506fe3b0201ace5300aa37ec74a80350472) (ReplayFast.packedGroup 6 0x2e8c7838db103c63a5a00bc003000a000438e800704ae0bb411680170c5e3b7200bc257045a01947b08fab00be16e47f38fff1ad9003e00f8004801b00140878002800f001400182e3001a03f400a82ed045a00040038fd10cb231d2003c0050006001c08790f0801b04b414482c6800f001400182ed05e21e94087900f01f203f412982ed05c60eb434e82c7026204bc5d1800b16d62dbc5548e31079a3aca001c00500060b641168007051a08cc0318195001a003c8784007801a000c0038001061e0eec160827a801b0c44001c00f00060084004c005000243c401386590daa00ec00b400387f20084007800700060014000882101ee092c00c806300120b1401f9035006a3084030859d001a44bc641400d81a2340a004c0050002001c01083f9001e208407b80030496006408a800d0012018c000835900860bec610806107ae11fc0b986dd0036320a010c00504ae003c1168001004243c401e823320721cec76e403da1e208b435c803b0a92188c76e4021800a0084144825704be001c116800107f2104c17782e1058e08cc76e86f3070a16ec02883051d3a3a647298e8d1d2a39fc33282230c7e1d4c20e86b5116d00860078003000a08b4000804521e202ec0718021097e1484377803c808b003c0038003000220841258021058a0a8201acd551a0a09e464b401b8b8206fa00cc021058a00e2007c007201d00361ac82c6800f001c000864d000a19e43e4800d05b2003a006c001000e001400d80190cf21f2432686b90076054c006401b800a0004003912f0036006633c80190f91006e59b801b0cf21f2432686a30b3608b435c804517fa3eac7694007800e00141168001009a08cc01a804921e100d6119800505220a3c000864d0cf2000c116869d088604d401a8020809b001c0028291051e00043268679000608b435c803b02a643c409a804b00ca038c2f390f8800f0014147841305de0b841ef83dd000a0a3c14582c70466106c14880010cf2000c11680070496038c25f81bf0daa0ccc190403581c6007625f8524800f08cc00280010c9a19e4001822d0daa017a001c001000e0b0c000801d000e0b1400180278bee0014410876f234e009c1558ca921aa40e414083690abe00e40318c82804f1dbc410800500021ae4177803b1f061e8489682810e7e096401c4003800e000400e82c5000a00d4119804d0006014c0138e5880a70004026900e80070c0401c800302760424720404d8daa1b6c00680b0806b000436a86db000e007416280050cfe0bbc3788035201e43c472c8417027600e201ac67f045a2f3c01a8f8c80532dbc02d8a80800f0c4c003400d845a19e4351859b0095001e0008005000e0134006801d21e2001c0028001201e006638e800f846608b433c86a30b361b54025400d80021b7400086d50826001417082c7003a0f5c03683d107be106c10783f9000e043400686790016403c72c80df028613ac0078dfb1d1a3a5c74e84d506f22e3a007c30910823c9c014828302d500360008659003a00140368007046608b412e8635001a0064031806b0a5e0e140be814d02e60ccc1a5832106ca13b428d805708e2037c72c4007800e0b640024007800a0074000805305ca0b1c32c867f0d7208b4177803b001e43c401a8f8d02a6001a01ac50f17ea166c01a85b501c1014e08a8004803b0c5c00e4051908a21047918f2700a208e47608e011eae3a12028ce65073e393a014c3891d1100760008005003a00a4026c22d007b08cc024403b8cfe08b43778328805300a400e402b81da2da2014c0050cfe000435c822d0dde0bbc36d81a0803f0a2c807401d800a095c12a822d00020074014823301b200ac87886db003d00ae00e8029000a095c119800101ba001411686d51dba0e1418d820f0666040a014c01d000a0bbc20990f102a6000436d800504ae095411680d9003f406c76e833903a900760028257045a000411e82c70d7e0b941708233082643c47b086db20363f9c3c48fab0b72080c00382911ffe086c0a440079ec21d72002c01d003e000401582c5000a0da414082c300cd00160008005000e007c00e802b05ba00a401d82c520d60f0c40880bc805300a400f801d000200ac162800705ba019c1e14029800e0b747c1800505e60004002801f003a00ac02680350056000436e80050ce6193400e82c5018a007c00386b90d8e1bbc01e80cf005100f64bb8a5b00ca016c2f2803c809b3e3416280c50d8e12fc09e82510a1e00a48e78a5b00b600f656e8ae315be28b4570402b800e007400f8005000200ac160803d07761bbc02882dd05be1b7429080bb04ce055201ec001003e007401582c1007a00ac16e80068057001c00f8001000a00ac02686dd00a602ec0418008809b001c002800100a600ac00f804d0012072a026c005000e132c041802b803a007c0268369050200ac02a801d003e01341b4828100ce000432c802b057608ac02c80070ede001435c8035029e3f3c3d083f502f2322c7d2878904360ce40618086809b0004002800700a601640008005000e17dc00f801d0e6a3e0c0a68035029e013463691550eb9013632686731f1a14b4241847318da01140264059803a007c0038001000a01641b4828100ce00ac09b81430dba0aec37782f507ea146c04b812306a5016600384cb00020014003801d00fe))) (q (q (ReplayFast.packedGroup 6 0x6c20f844b229e31a42ec800102de1c04389853d02be00940538e59047a01f417082c8814f430440a8859117e06341bc875506c20d741af826d064e0e5c5cf8e910a6a07ba012c70102e61a1c3a1875506f2396411e86fb0592009429882b1055a0dca051c8b10f0e42bc005409f84962efc4eb409d806e00ba001c58b117e3eb442c875517be06bc0018687224e296a00acb090db61c641ce900f0bc2458c04a862d002a08f465986a28137170c2de915b2035026680d91a0812f08f404acfc318ed00ce38087250065011e0c381ac800b00148264041847a056c02380410805024603b800c811b1cdc2cd877e81131b5476e8fab2191018e0318aba810f060c5ef850503e102165858aa1153a28a2041cfd9049201d203fcd8f196628dc0538a3c80eb057c6bd80ca80db284c4ed8a691502293c8558183186d01a60808a4280af057c02b835c8077062401d403780d200dc06585790a4e01142fd85eb00da0f5403181c907a20f3c888800b1cb2063403a87a9184e0de44e789d300fe134404182bf0a023d1c89d846f1df22314464815f02d2058c08080e901ce22cc44787b711be1f345bd86630cce19c4046825d235639c2041c08f00d901fe08680450f9614545c84075808a01a403683d500c60f3c005818d07a200dc06585790bf62e841e690bb0c622e3c2808503057e2de484c841280db01a401b80cb0af201142ea806d00862a8c7eb91b303920ee485d8b3f161a41140c688130c621a44280806116761dbc2f391c118620f843c486d30e263f3c372903880db17ec0e78069006e032c2bc804510422a3c031800b078e41140c688130c621a442778501057e179c36e918302de171c3808237098d018e0318ac080d30804034406b9ffe1d748968faa80d301a401b80cb0e320e7480987370e6601ac0af905701b626b488d406b934a1c6480987330e6e0e741a5833d004a446a034c037021a01142fd821902d9019e0e485790306407c1538167102620544048fad03f501964648fad118e20244628f1d0392059c0c19075236a0302031c7a9157d00de03180370bf601941ea824a80cb08d401b4063840200da030c23104560d1a02cd1b71e060e1a01bc821006e27dc02180cb00b23f745154059808a2a8c5aa81672262002c40180db167500de0e780cb00b201840b38037141a0c7c1c6870102de1b745c4918521822a3c00540618bf6000403081011fba092a030c0611fba24ac497904080c3032c1b58060806f0f2c3b581cf0af2149c2ea85eb02ce42ac0c182a7102620548c288090d2222247d680c1011602b40d4803708c6034c3ec8f29020a191c21840619286403c58480db225a1b1c36a8a371f563fec2cd8a33236e0cc421484fd118e07846384059808a25b44b78ac113ba1ea47ee8abf142e403c58480db02ce44b436a8ab31f560cc47fd859b1559012e0bb8058808b0114030805b1339011602280610bf6016c2d8899f009605bc39181288097018402d899f0db604a2022c061008a016c018859f201e2c24809912d0daa1cdc4cf804a80c30f7402282050829017e1ee8412808b0134022805f0bf6016c030803901761dbc2648f3316be450c0394061809a0114835805f8bf617548788039026a036c58480650d8e412c0668501118e202444b84af095a16ac21380c1239e119a022c063008a017c026876f106a3ccc039800b00c21c04465837b0061018602d804d00be011403184c90ede3ccc039816700c226740b783210db63e8c00a812880c7011402685fb21e10116835805f009a036c58486db00c6119c80090c50089018e02d80650e320c842fd816700c6166c7d18ffd1626061c0338bc31f5e109c1bb823b0601019e2fd84f322a101962fd814480c714cc030c5fb017d017e02680388077058c01d4059847e0d4202bc32306950156484819a8077074c01d4035831e00d200fc4f1003d000e1bd800280a7177418c405186ea3cb2023c24106a2011c163404d87ba46ca022c719070a17942c885d118ee08ac7f1404396aa1ea45a9403f801642bc5b6403d80b601d201dc32502ad00e60a38a30806b1cac1bc824706c100ce08280ca803f10a42eb801e805b284c1cd8a68804f0fac8d24021901622b4082401f889a240200ec349112a125200dc5f1031a1cac78b90c080333ddc3cb9096802f113403c84f90e1d00362bf816703510026518800786f6002a002caaf00f2277a001c72b20610006002800305ae00040028003000e0bc417182ed021e002416380a9025a064c11688b5007e1314006819700664042006c12d0326193c6b14009800e000402180050006043c0348009201e028c7fe83ac8003001400182f105da003405480050032096c0038001002e0b14006800305e232a418080390c9a1a8c2cd8739045a1d7c3c186d5005900660008007002e0b14002800305da0034034822d1ac62cdc310862d00723f441804017800a000c17182f1058e005c12d8ca90002003400390f10602196406f86a30b363ff200bc0010006001417182c70cb208b417680071ac618b47e88069166e003400380df0601003e2e9818a800f000c002822d00020bc41768257000e0a4420980a90f4a1d740a9870d1db9001e001800505e20bb400680a9000a000c17682f10f4a003400382e30002003c15082c70d3a007409a83a3002e) (ReplayFast.packedGroup 6 0x2c39c875f0e02041445788911f12400a027c5ef0e5e061c7ba86f4805b0014026804f005a2d7c36e838e805b01442ee8fd3007200c482484ef0b1a14ac53680050be6014c5ad84c10e4a3ccc0af8acd005a109c02a908b00161ff40d54055833e33ca029c49d00a2116c392822480a3470c3908acc8013000c0248009039600a402880531552076402640538a4e17bc0288a6d1552082c302860b22de2d8c5ad80ed089a0fa40188feb0072022c0cc88a906e2002a028c05b0f56293c1f48030801300a40e58009006b001401a400980a2013401885e10f563c145368a31150a060c59a8fa90e0240140048383182a0f0a028c1ed0bba412478280810b1a145c392840702dd013653c805b16d1012600183c080831b6c020400f801e026a021c00f013101060078088807b003c035403b801e012201bc00f066500d600791628067003c645402f801e4552016c00f203500960078fce803b000c4ab8719002a29f401e8a6c802b003c0b7871d0bc2165c7f140118bc232ca007c00312b2016c4cf40078ed61cbc0c681d119ca14da002c99d00b6255a001c003063e00b47ee8413000a1c6400e804118f100160168f43151e2084001831f08260ee454382091fba004400780070e32036c584801d06d60c8436d86d5019600940e7802f000a2af454a8a89156217bc3b5818706ee00543fe8fc8800b073c2f8800522e21dac409801516322a74578402f839e208450a893f148a289451a90fd1f561dac4098ffb06b607bc2ae8a3b0dbe2ba2016c00f000e2e74001831f08260ee454382091fba0044007800710422a3c0318069229e2ca40c191710b1600b41bd881500e610cc42c872500ad00b61c6874f091900960428ad48023003c0038a7c801f0e44001400780060c7c2fd800f00223f74543841304120ee401280370e4a007407d839d02de133c08080630dba407c2c282a703062c44409881509de057c0bd817510123eb456d81a9018a01bc003814c804b2a3c0018a87041217ec0128a4f003a032c58486d50db61c64190839d01b60fe400083b710da21bc18f841307723f74008800f142629343d8895914d2002c0168a731f5607443b5872f10263fec4cc835b0aba13bc29b8a76804b17ec183401d8e4a0e7400dc5e51612473c2c886db08423f8a008c00f0bf6000c18f87450b0600447eb8093003a00dc3d4804300c63f742098f33149227444ea8725039e0ee42e3818302de407c36e8f1d057e2c4446283e501de05ec0ba8b9101e62dea008c5830e8a003c2fd801b1042007401b80450e4a010c080800b00c60e140b7837b078e1b7407f8010803b2084017400f801e2ee401b400f80060c7c899801b07aa17ec57c8a131612023c38c833712ae25640058a730daa446c113808d14b6003c537401b9fba000a00ac69110120304756808a800f03f42ab4005948a2cac54e8b0080070c4402f8003000a456489c8014800b000c38c839d0622106c10c85472296256401b89c28007001c001820d02d9000e00385e1177e000c7a18311151e104c1dc80050e4a35ec7998acd02de02540af8767084e1b7411e82c500a632cc5058a7f099e291c0ce801b156a2a645468ab70bb603341bb8bef0039006e3f28b86800b0c4420983b9151e001c2f08bbf00063d0c06580050dba009453f84cf00361c0401983628037133c36e8095047a291c00d819d156a2a64546837704910096188841307722a3c00385e1177e000c7a189db13be27644f98025153a1c0404b89ea800b032c5df816f0e020094002836314fe133c019c161148d00166c78a7f0bb2291c0b3819d1efa0012012c9db13be0e344ec401b82ce45c40c188150fca3eb40488af4800f0134001882115f205b410c8547006e2e72001c0031e86001c5df85e106222a3c02e8a4f142e006c545823d012a1c9401980a30195006e0038bbf00060c4402e8a1713ba2a3c2f08f43070601dc01280cb0b1a41243928f3702de02548e186dd00a2015400d4025800e2efc001831100ba285c4ee8383149e2a3c7a18167227a1ff44048691006605bc36e800b15462acc0c381cf0105006e6d68daa800f000c410804d00c5000e00d85e1177e20847a18311151e104c1dc8007047a025438087250196000c1c6809f1456289c524818d21821dac409807f146607bc34891a3070e1b7c51e80a1146d000e53489db14ce284c005839b03060dec0018814800f0c4420983b9151e006c5df803514b628842c58007004900d6410801b0622104c1dc8035151e17845df81ed1e8601b40e48087144e29240c6837900fe28cc35380a500f500d64ed809f13d2162c1c18025891a01d4219401b9042092c00081ed1e8605cc57c816d0432151c065809d0a4e15f42ec8b4d06222a3c2098c69229e2ca40c690c10036204c40a844b0d2222fc42c803b00c2009436d86d5006a1c0438987830f0214f40ef809902be078403e80a702963962053c37906c21d54122826d09b60b146eb407d8e0205cc34387430eaa0de472c823d06e61bec29882ac806b1b7436d85470aca1fc403e8e59006a0de41b0835d048a0c8c2d381b7069501f60b9823d18f21ee463b81b9036640ac3e140358d0e15f472c86a70a8a0de401a845b18ee1d541ae835f058a0aec38183931ba61cc47414025969a2ca48608815117e204c34885270afa)) (q (ReplayFast.packedGroup 5 0x6e26480068033268402d895a802f0ffc00040158b6a1502008c3f900921ebc018400f809214044fe400d805e3fda004c0091492051c4108a3080131e44003c003002a00a40038b6d0f520042003c719002a005c5368029000a05bc00689fd0012003c5b485270af2001c00589a51ffa28c42cd816716b60cc436e8b5e800f17545548719064206341e682070c62001c59a8f7f0bce2d7c27e8c2917ee2d6a003c4ef0896072476b88130bde1dac00381ef09a62d8a007c7190035003638c816f002a29b400b8aa9039200a4002800d078200640058ed7079a3c7446280d516b6166c00e8b69001e3cca00ec71902de15e40338f4714622d7c369803c803343144d28ffd16d228c42bb859b00ca03545ad4017802a29b40228010802b005c014401180060124004800d801a00a400881ed021a0594277801516be14245b18019111622a400e86dd02dd007608681ed02ca14245b18d8f16b613bc00e837d009900763808a6d089a149c2ec8f7d0af6081c518853d001616640af8719204a00c40378fe908da1a6c1e14015821a00340f6816509de1784014801114da072400285db002a1c0400e859900420134293802d0d8e1e2c2e187670ee61dd4095815916c614345ad8387115200dc78e90fd21f6002c0bf8292805b033427781c70ef233ec5b1402183da29b40e487010a8e00760868039042e058400e4015821a07b40b28a6d03923e3c0b787750d8e2cd40e38b630a1a2d6c00a8039042e1ecc00ed06f009900560868015006205942778b5b02de1b1c53680cd093a151c02684410ef203b40f9874f02be377c1628350802b001400a40178f5600c402d801c801b00a400680118f5600d4018400f8ee21e04020400d94da2aa4016800d1fd600e400780c5019a2d7c6c791830dba2d6c1f6827d16c6109c00b400f94da17847f58039008e059c01885d9000a04340f2880b1f5a22b4010803f020a00440cf87010e9a1d3c6f18f8f034e44b400780790b2a2d6a023c1cf166a1dd43c48701020a22c43c381b1007d0086536816700623eb4456913d020a0f0c3808c78802329b401c81670bb214cc8de8ed1011e1b7459a816f039e1c0401081e4801b00347f58a30801b165c536802d0bb2149c01485ef0afe059c0278b5b1b1e2d7c0088b6309ea123c023869d024a002c397818700a23eb445687ef001a334c0454051819a202c44c8fd9095e073c3638b350bc242d2023ca6d02ce17641e1804710163f640e78ee71669011e2bf8fad115a011c1d5853c809f059c2cb85d908b6013c5b18bcb16be03b406681f309fe01c42d588990955013e03c81670afe149c27c844d009e) (ReplayFast.packedGroup 4 0x1000e000c7c885e1006600ec618400380060012000c01b000e005c000859b202d0006008800300022db400380010012005c2cd800c8013000c3b782310026008c1158019202a1c64799834c8003000c000899d0e461c4c003876f00661e7c39e80250076010c1588014800301240018a6d0e8a001c3b787890bca01cc190816f002e00040228b5f1552072400584ef1852003c8768bf501ca00740048167230a41d200ec4510b3a093c0fe848500962792005c003008a2aa40e48745133a1dbc3c485e500e615f42e785b302de1b1c2fe88c5118e232478e889d10123eb400581e117a200ec36d86d50e9e1b7c01287071f0200241dc859d21f615340bf90c3205a2d8a005c003008a2aa40e480c1145a00245b1859d08a2266c00590c1004e2cd200bc0030002005c00e8049003e29b4039802b16b62d7c8db833100b213f446381e10e02225c657816e803f03ec003401d8006005c00e8b59000e2d740018da916ce435436f8b090d8e007c3778b60803b000c00b8b5f16b6001c6d48b6914da0cc480a81670011005e003805b002e0124008801d059e29ca00ec0031b5229c402d8a73009a29bc88e8429118a231c78e8897161240543638009095216ac80f906b149d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29426 : (runProg 6 (evenMask 217) (s29426,get4 s29426 0) p29426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,(R (R Z4872 u56 56) u120 120),Z775,Z775⟩,⟨Z1630,Z6092,Z1630,Z1630⟩,⟨Z2479,(R Z7138 u94 94),Z2479,Z2479⟩⟩,⟨⟨Z163,Z3637,Z163,Z163⟩,⟨Z1006,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1006,Z1006⟩,⟨Z1882,(R Z6284 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R Z7588 u92 92) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z341,Z3860,Z341,Z341⟩,⟨Z1218,Z5411,Z1218,Z1218⟩,⟨Z2064,(R Z6456 u92 92),Z2064,Z2064⟩,Z2946⟩,⟨⟨(R u43 Z516 43),(R (R Z4499 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1432,Z5825,Z1432,Z1432⟩,⟨(R u43 Z2247 43),Z6725,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3189 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z829 u78 78),(R (R Z4948 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6136 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7295 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3683,Z190,Z190⟩,⟨(R Z1041 u92 92),Z5263,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1955,Z6330,Z1955,Z1955⟩,⟨(R Z2676 u120 120),(R (R Z7733 u92 92) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,⟨Z1244,Z5690,Z1244,Z1244⟩,⟨(R Z2099 u120 120),Z6502,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u126 Z2989 126)⟩,⟨⟨Z565,Z4578,Z565,Z565⟩,⟨Z1490,(R (R Z5870 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u45 Z2299 45),Z6823,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u86 Z926 86) 90),(R (R Z5043 u56 56) u120 120),(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,⟨Z1778,Z6190,Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1134 86),(R (R Z5309 u56 56) u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1986,Z6374,Z1986,Z1986⟩,⟨(R u113 Z2718 113),(R Z7779 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z396,(R (R Z4106 u56 56) u120 120),Z396,Z396⟩,⟨(R u90 Z1342 90),Z5735,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,(R Z6558 u92 92),Z2201,Z2201⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z615 u92 92),(R (R Z4694 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1578,(R Z5990 u92 92),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z6870,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R Z5127 u78 78),Z990,Z990⟩,⟨Z1849,(R Z6236 u16 16),Z1849,Z1849⟩,⟨Z2574,(R Z7456 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u86 Z289 86),Z3810,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 Z1185 87),Z5376,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(R Z6416 u94 94),Z2021,Z2021⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z460,Z4208,Z460,Z460⟩,⟨Z1385,Z5769,Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z6602,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z688,Z4787,Z688,Z688⟩,⟨Z1608,(R Z6040 u16 16),Z1608,Z1608⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6995 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z4894 u56 56) u120 120),Z811,Z811⟩,⟨(R u64 Z1638 64),(R Z6108 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2485 u128 128),(R Z7142 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z173,Z3649,Z173,Z173⟩,⟨Z1018,Z5203,Z1018,Z1018⟩,⟨Z1887,Z6298,Z1887,Z1887⟩,⟨Z2648,(R Z7600 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z346 87),Z3867,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z5653,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2077,Z6466,Z2077,Z2077⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u43 Z528 43),Z4512,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1439 u26 26),(R (R Z5834 u56 56) u120 120),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2251 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z5007,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,Z6156,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5273 u56 56) u120 120),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1964,Z6340,Z1964,Z1964⟩,⟨(R Z2680 u120 120),(R (R Z7737 u92 92) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4033 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1275 u26 26),(R (R Z5698 u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6516,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z587 u16 16),Z4626,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1515 u94 94),Z5960,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6842 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z957 u23 23),(R (R Z5053 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1782,(R Z6198 u94 94),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z7401 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,Z3760,Z256,Z256⟩,⟨(R (R u86 Z1143 86) u94 94),Z5358,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z1991,Z6384,Z1991,Z1991⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R Z7785 u94 94),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z400,(R Z4142 u78 78),Z400,Z400⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5740,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2205,(R Z6570 u94 94),Z2205,Z2205⟩,(R u64 Z3059 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4710 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1585,Z5998,Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z6908 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,(R (R (R Z5144 u56 56) u78 78) u120 120),Z994,Z994⟩,⟨Z1858,(R Z6244 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z7502 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z305,Z3816,Z305,Z305⟩,⟨(R u87 Z1189 87),Z5381,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,Z6424,Z2046,Z2046⟩,Z2830⟩,⟨⟨Z477,Z4232,Z477,Z477⟩,⟨(R Z1408 u92 92),(R (R Z5775 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2235 107),Z6616,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z695 u16 16),(R (R Z4795 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u87 Z1612 87),Z6052,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2382,(R Z7004 u94 94),Z2382,Z2382⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,(R Z4915 u78 78),Z821,Z821⟩,⟨(R (R Z1672 u92 92) u94 94),Z6116,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2492 49),(R Z7193 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3656,Z179,Z179⟩,⟨Z1025,Z5247,Z1025,Z1025⟩,⟨(R u45 Z1905 45),(R Z6310 u92 92),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2654 u56 56),(R Z7648 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z356,Z3881,Z356,Z356⟩,⟨(R u87 (R u86 Z1229 86) 87),Z5662,(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2084,Z6480,Z2084,Z2084⟩,(R u126 Z2978 126)⟩,⟨⟨(R u107 Z542 107),(R (R Z4539 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1470,(R (R Z5849 u56 56) u120 120),Z1470,Z1470⟩,⟨(R u107 Z2271 107),(R Z6796 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5017 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z6172 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z7335 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z5287,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R u49 Z2692 49),(R Z7769 u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z383,Z4038,Z383,Z383⟩,⟨(R u90 Z1281 90),Z5706,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6538 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3021⟩,⟨⟨(R Z591 u16 16),Z4640,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1522,Z5972,Z1522,Z1522⟩,⟨(R u109 Z2313 109),(R Z6850 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u23 23),(R Z5076 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1815 107),Z6206,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z7424 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z3767,Z269,Z269⟩,⟨(R u87 Z1176 87),Z5363,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,Z6394,Z1996,Z1996⟩,(R (R (R Z2760 u22 22) u56 56) u62 62)⟩,⟨⟨Z405,(R Z4166 u78 78),Z405,Z405⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5746,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2214 43),(R Z6580 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3067⟩,⟨⟨(R u45 Z634 45),(R (R Z4718 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1600 87),Z6007,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R Z6950 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩⟩,⟨⟨⟨Z146,Z3614,Z146,Z146⟩,⟨Z998,(R Z5166 u78 78),Z998,Z998⟩,⟨Z1869,(R Z6252 u16 16),Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R Z7526 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3830,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),Z5392,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,Z6434,Z2050,Z2050⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z485 u26 26),Z4242,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1418,(R (R Z5792 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6624,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z4845 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),(R Z6064 u92 92),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7059 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),Z4941,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6126,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),(R Z7258 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z186,Z3674,Z186,Z186⟩,⟨(R Z1036 u92 92),Z5255,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1931 109),Z6318,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2669,(R Z7655 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z363,Z3976,Z363,Z363⟩,⟨(R u87 Z1235 87),Z5682,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2093,(R Z6494 u92 92),Z2093,Z2093⟩,(R u126 (R u90 Z2985 90) 126)⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1474,(R (R Z5859 u56 56) u120 120),Z1474,Z1474⟩,⟨(R u107 Z2275 107),(R Z6809 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3222⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u22 22),Z5033,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1770,Z6182,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1127 86),(R (R Z5299 u56 56) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1976,(R Z6366 u94 94),Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z7774 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z388,Z4076,Z388,Z388⟩,⟨(R u90 Z1290 90),(R (R Z5721 u56 56) u120 120),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,(R Z6548 u92 92),Z2176,Z2176⟩,(R u107 Z3035 107)⟩,⟨⟨Z604,Z4676,Z604,Z604⟩,⟨Z1572,Z5980,Z1572,Z1572⟩,⟨(R u109 Z2317 109),(R Z6854 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z979 87),(R Z5083 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1828 107),Z6218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z7448 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3794,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u87 Z1181 87),Z5372,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2015,Z6406,Z2015,Z2015⟩,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,Z5756,Z1364,Z1364⟩,⟨(R u107 Z2226 107),(R Z6588 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3092⟩,⟨⟨(R u109 Z660 109),Z4748,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1604,Z6018,Z1604,Z1604⟩,⟨(R u45 Z2336 45),(R Z6973 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z1002,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z1877,(R Z6264 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7534 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3847,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1197 87),Z5400,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2056,Z6442,Z2056,Z2056⟩,(R u113 Z2924 113)⟩,⟨⟨(R u90 Z501 90),(R (R Z4300 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1422,(R (R Z5811 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u43 Z2243 43),Z6680,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z756,Z4856,Z756,Z756⟩,⟨Z1625,Z6072,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7098 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4879 u56 56) u120 120),Z776,Z776⟩,⟨(R u64 Z1632 64),Z6096,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2482 u128 128),(R Z7139 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z164,Z3639,Z164,Z164⟩,⟨Z1007,Z5196,Z1007,Z1007⟩,⟨Z1883,(R Z6288 u16 16),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z7590 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3861,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5412 u56 56) u120 120),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2067,(R Z6458 u94 94),Z2067,Z2067⟩,Z2960⟩,⟨⟨(R u43 Z519 43),(R (R Z4500 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1433,(R (R Z5828 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u43 Z2248 43),(R Z6739 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4991,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6138,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3684,Z191,Z191⟩,⟨Z1042,(R (R Z5264 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1956,Z6332,Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R (R Z7734 u92 92) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4026,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,Z5693,Z1254,Z1254⟩,⟨(R Z2100 u120 120),Z6504,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨Z573,Z4580,Z573,Z573⟩,⟨Z1503,Z5902,Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z6824,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 (R u86 Z927 86) 90),(R (R Z5047 u56 56) u120 120),(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨Z1779,Z6192,Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R (R Z7366 u16 16) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R u86 Z1137 86),Z5311,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1987,Z6376,Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z7782 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z397,(R (R Z4108 u56 56) u120 120),Z397,Z397⟩,⟨(R u90 Z1343 90),Z5737,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,(R Z6560 u92 92),Z2202,Z2202⟩,Z3047⟩,⟨⟨(R Z616 u92 92),(R (R Z4696 u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1579,(R Z5992 u92 92),Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z6871,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R Z5132 u78 78),Z991,Z991⟩,⟨Z1850,(R Z6238 u16 16),Z1850,Z1850⟩,⟨Z2575,(R Z7457 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z3811,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1186 87),Z5377,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,Z6418,Z2032,Z2032⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z466,Z4216,Z466,Z466⟩,⟨Z1397,(R (R Z5770 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u107 Z2232 107),Z6604,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4788,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u87 Z1609 87),Z6044,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),(R Z6996 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,(R (R Z4898 u56 56) u120 120),Z812,Z812⟩,⟨(R u64 Z1640 64),Z6110,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2486 u128 128),Z7160,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z174,Z3652,Z174,Z174⟩,⟨Z1019,(R (R Z5204 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1888,Z6300,Z1888,Z1888⟩,⟨(R Z2650 u56 56),(R Z7602 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨(R (R Z1226 u23 23) u56 56),Z5658,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2079,Z6468,Z2079,Z2079⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u43 Z530 43),Z4516,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1466,(R (R Z5839 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u43 Z2252 43),(R Z6784 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5008 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1746,Z6158,Z1746,Z1746⟩,⟨(R u113 Z2512 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1067 u22 22),Z5276,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨Z2681,(R (R Z7738 u92 92) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4034 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1276 u26 26),Z5701,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6522,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z588 u16 16),Z4628,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1516 u94 94),Z5962,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R Z6843 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u23 23),Z5055,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1784,(R Z6200 u94 94),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z7402 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z258,Z3763,Z258,Z258⟩,⟨(R (R u86 Z1145 86) u94 94),(R (R Z5359 u56 56) u120 120),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z1993,Z6386,Z1993,Z1993⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7787 u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z401,(R Z4143 u78 78),Z401,Z401⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5742,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2206,(R Z6572 u94 94),Z2206,Z2206⟩,Z3061⟩,⟨⟨(R u45 Z625 45),(R (R Z4711 u56 56) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1588,Z6000,Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z6911,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R Z5145 u78 78),Z995,Z995⟩,⟨Z1859,(R Z6246 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2586 49),(R Z7503 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z309,Z3817,Z309,Z309⟩,⟨(R u87 Z1190 87),Z5382,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,Z6426,Z2047,Z2047⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z480 u26 26),Z4236,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1409 u92 92),(R (R Z5779 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2236 107),Z6618,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z697 u16 16),Z4796,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1613 87),Z6056,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7005 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,(R (R (R Z4917 u56 56) u78 78) u120 120),Z822,Z822⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z6118,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2494 49),(R Z7229 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z183,Z3660,Z183,Z183⟩,⟨Z1027,Z5248,Z1027,Z1027⟩,⟨(R u109 Z1918 109),(R Z6312 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,(R Z7652 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z357,Z3885,Z357,Z357⟩,⟨(R u87 (R u86 Z1230 86) 87),(R (R Z5668 u56 56) u120 120),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨Z2086,Z6482,Z2086,Z2086⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨(R u107 Z545 107),(R (R Z4540 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1471,(R (R Z5853 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2272 107),(R Z6797 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3213 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R (R Z5025 u56 56) u120 120),Z883,Z883⟩,⟨Z1755,Z6174,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7338 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),(R (R Z5288 u56 56) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1970,Z6360,Z1970,Z1970⟩,⟨(R u49 Z2693 49),(R Z7770 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z384,Z4040,Z384,Z384⟩,⟨(R u90 Z1283 90),Z5710,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2155,(R Z6540 u92 92),Z2155,Z2155⟩,(R u107 Z3028 107)⟩,⟨⟨Z592,Z4648,Z592,Z592⟩,⟨(R (R Z1540 u22 22) u26 26),Z5974,(R (R Z1540 u22 22) u26 26),(R (R Z1540 u22 22) u26 26)⟩,⟨(R u109 Z2314 109),(R Z6851 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3559,Z88,Z88⟩,⟨(R u87 Z967 87),(R Z5077 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1818 107),Z6210,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z7425 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3769,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1177 87),Z5366,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,Z6396,Z2002,Z2002⟩,(R u126 Z2768 126)⟩,⟨⟨(R u1 Z414 1),(R Z4168 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R (R Z5747 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2216 43),(R Z6582 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u45 Z637 45),(R (R Z4719 u56 56) u120 120),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1601,Z6010,Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R Z6961 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩⟩,⟨⟨⟨Z148,Z3615,Z148,Z148⟩,⟨Z999,(R (R (R Z5168 u56 56) u78 78) u120 120),Z999,Z999⟩,⟨Z1873,(R (R Z6253 u16 16) u92 92),Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z7531 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z330,Z3842,Z330,Z330⟩,⟨(R u87 Z1194 87),(R (R Z5393 u56 56) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2051,Z6436,Z2051,Z2051⟩,Z2893⟩,⟨⟨(R u90 Z488 90),Z4244,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,(R (R Z5798 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z6640,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z748 u16 16),Z4846,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R Z6066 u94 94),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),Z4942,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z6130 u92 92),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2502 49),(R Z7259 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z187,Z3675,Z187,Z187⟩,⟨(R Z1037 u92 92),Z5257,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1939,Z6320,Z1939,Z1939⟩,⟨Z2670,(R Z7656 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z365,Z3984,Z365,Z365⟩,⟨(R u86 Z1238 86),(R (R Z5683 u56 56) u120 120),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2096 u120 120),(R Z6496 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2986⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1475,Z5861,Z1475,Z1475⟩,⟨(R u107 Z2276 107),Z6812,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z5037,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1772,Z6184,Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1128 86),(R (R Z5303 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1981,(R Z6368 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R Z7776 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z390,Z4092,Z390,Z390⟩,⟨Z1292,(R (R Z5728 u56 56) u120 120),Z1292,Z1292⟩,⟨Z2177,(R Z6550 u92 92),Z2177,Z2177⟩,(R u107 Z3037 107)⟩,⟨⟨Z609,(R (R Z4678 u56 56) u120 120),Z609,Z609⟩,⟨Z1573,Z5984,Z1573,Z1573⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z980 87),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1837,Z6220,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z7453 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z3795,Z277,Z277⟩,⟨(R u87 Z1182 87),Z5373,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2017,(R Z6410 u92 92),Z2017,Z2017⟩,(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨(R u65 Z440 65),(R Z4178 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,(R (R Z5757 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u107 Z2227 107),(R Z6590 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1605,Z6020,Z1605,Z1605⟩,⟨(R u45 Z2338 45),Z6977,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3376⟩⟩,⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z1003,(R Z5180 u78 78),Z1003,Z1003⟩,⟨Z1879,(R Z6272 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z7535 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z335,Z3848,Z335,Z335⟩,⟨(R u87 Z1198 87),(R (R Z5404 u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2058,Z6444,Z2058,Z2058⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 Z505 90),Z4496,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1423,(R (R Z5813 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u43 Z2244 43),Z6692,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z772,Z4863,Z772,Z772⟩,⟨Z1626,Z6076,Z1626,Z1626⟩,⟨Z2435,(R Z7109 u94 94),Z2435,Z2435⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z809,(R (R Z4885 u56 56) u120 120),Z809,Z809⟩,⟨(R u64 Z1634 64),Z6102,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2483,(R Z7140 u94 94),Z2483,Z2483⟩⟩,⟨⟨Z165,Z3641,Z165,Z165⟩,⟨Z1008,Z5197,Z1008,Z1008⟩,⟨Z1884,Z6294,Z1884,Z1884⟩,⟨Z2626,(R Z7598 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z344,Z3863,Z344,Z344⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R Z5414 u56 56) u120 120),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R Z2075 u56 56),(R Z6460 u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u43 Z521 43),Z4502,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1434 u26 26),Z5831,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2249 43),Z6742,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4997,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3688,Z192,Z192⟩,⟨(R (R Z1063 u22 22) u23 23),Z5265,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1959,Z6336,Z1959,Z1959⟩,⟨Z2678,(R (R Z7735 u92 92) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z375 u16 16),Z4028,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1266,(R (R Z5694 u56 56) u120 120),Z1266,Z1266⟩,⟨(R Z2101 u120 120),Z6510,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨Z579,Z4588,Z579,Z579⟩,⟨(R Z1513 u94 94),Z5956,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),Z6833,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z5050,Z936,Z936⟩,⟨Z1780,(R Z6194 u92 92),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u86 Z1140 86),Z5352,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1988,Z6378,Z1988,Z1988⟩,⟨Z2731,(R Z7783 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z398,Z4120,Z398,Z398⟩,⟨(R u90 Z1353 90),Z5738,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,(R Z6562 u92 92),Z2203,Z2203⟩,Z3052⟩,⟨⟨(R Z617 u92 92),Z4708,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1582,(R Z5994 u94 94),Z1582,Z1582⟩,⟨(R u109 Z2324 109),Z6872,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R (R (R Z5134 u56 56) u78 78) u120 120),Z992,Z992⟩,⟨Z1853,(R Z6240 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z7458 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R u87 Z1187 87),(R (R Z5378 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,Z6420,Z2043,Z2043⟩,Z2827⟩,⟨⟨Z470,Z4224,Z470,Z470⟩,⟨Z1401,Z5773,Z1401,Z1401⟩,⟨(R u107 Z2233 107),Z6610,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z693 u16 16),Z4789,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,Z6048,Z1610,Z1610⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7002 u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z813,(R (R Z4900 u56 56) u120 120),Z813,Z813⟩,⟨(R u64 Z1643 64),Z6112,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2490 49),(R Z7181 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3653,Z176,Z176⟩,⟨Z1021,Z5205,Z1021,Z1021⟩,⟨Z1890,Z6304,Z1890,Z1890⟩,⟨(R Z2651 u56 56),(R (R Z7643 u92 92) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5659 u56 56) u120 120),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2080,Z6470,Z2080,Z2080⟩,(R u126 Z2973 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z4537 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,(R (R Z5843 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2269 107),Z6787,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5009,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1748,Z6160,Z1748,Z1748⟩,⟨(R u113 Z2513 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R (R Z5281 u56 56) u120 120),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1966,Z6352,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z7742 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4035 u56 56) u120 120),Z380,Z380⟩,⟨(R Z1278 u26 26),(R (R Z5702 u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6534 u92 92) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z589,(R (R Z4636 u56 56) u120 120),Z589,Z589⟩,⟨(R Z1517 u94 94),(R Z5966 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),(R Z6846 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R Z5061 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1789 43),Z6202,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z7406,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R (R u86 Z1147 86) u94 94),Z5360,(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z1994,Z6388,Z1994,Z1994⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),(R Z7788 u94 94),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z402,(R Z4144 u78 78),Z402,Z402⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5743 u56 56) u120 120),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2212 43),(R Z6574 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u45 Z627 45),(R (R Z4712 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1591,Z6005,Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R (R Z6923 u16 16) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3345⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3604,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R (R (R Z5153 u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1862,(R Z6248 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z7507,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3823,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),Z5383,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,Z6430,Z2048,Z2048⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z483 u26 26),(R (R Z4238 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1410 u92 92),(R (R Z5783 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2237 107),Z6620,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3127 u62 62)⟩,⟨⟨Z724,Z4838,Z724,Z724⟩,⟨Z1614,Z6060,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7006 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z823,Z4932,Z823,Z823⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z6120,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2495 49),Z7233,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z184,Z3671,Z184,Z184⟩,⟨Z1031,Z5253,Z1031,Z1031⟩,⟨(R u109 Z1924 109),(R Z6314 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,(R Z7653 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z359,Z3886,Z359,Z359⟩,⟨(R u87 Z1232 87),Z5671,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2088,Z6484,Z2088,Z2088⟩,(R u126 Z2983 126)⟩,⟨⟨(R u107 Z547 107),Z4542,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1472,Z5856,Z1472,Z1472⟩,⟨(R u107 Z2273 107),Z6800,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z904 u22 22) u26 26),Z5031,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1756,Z6178,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1124 86),Z5289,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1972,(R Z6362 u92 92),Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z7772 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z385,Z4048,Z385,Z385⟩,⟨(R u90 Z1284 90),(R (R Z5713 u56 56) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2174,(R Z6542 u92 92),Z2174,Z2174⟩,(R u107 Z3031 107)⟩,⟨⟨Z596,Z4650,Z596,Z596⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),Z5976,(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨(R u109 Z2315 109),(R Z6852 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z968 87),(R Z5078 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1819 107),Z6214,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z7429,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3773,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1179 87),Z5368,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,Z6402,Z2006,Z2006⟩,(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨(R u1 Z423 1),(R Z4172 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1361,(R (R Z5749 u56 56) u120 120),Z1361,Z1361⟩,⟨(R u43 Z2223 43),(R Z6584 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3076⟩,⟨⟨(R u109 Z657 109),(R (R Z4720 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,Z6012,Z1602,Z1602⟩,⟨(R u45 Z2333 45),(R Z6962 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3372⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,⟨Z1000,(R Z5169 u78 78),Z1000,Z1000⟩,⟨Z1875,(R (R Z6256 u16 16) u92 92),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7532 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3843,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1195 87),Z5394,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2053,Z6438,Z2053,Z2053⟩,(R u49 Z2898 49)⟩,⟨⟨(R u90 Z495 90),Z4252,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1420,(R (R Z5803 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2241 107),Z6662,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z749 u16 16),Z4854,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),(R Z6068 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),Z4946,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6132 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2503 49),(R Z7261 u94 94),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z188,Z3680,Z188,Z188⟩,⟨Z1038,Z5258,Z1038,Z1038⟩,⟨Z1943,Z6324,Z1943,Z1943⟩,⟨Z2674,(R Z7657 u94 94),Z2674,Z2674⟩⟩,⟨⟨Z366,Z4010,Z366,Z366⟩,⟨(R u86 Z1239 86),Z5684,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2097,(R Z6498 u94 94),Z2097,Z2097⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z556 107),(R (R Z4574 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R (R Z5863 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2277 107),(R Z6819 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 (R u86 Z920 86) 90),(R (R Z5038 u56 56) u120 120),(R u90 (R u86 Z920 86) 90),(R u90 (R u86 Z920 86) 90)⟩,⟨Z1774,Z6186,Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3733,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1131 86),Z5306,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1982,Z6370,Z1982,Z1982⟩,⟨(R u113 Z2713 113),(R Z7777 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z4100,Z392,Z392⟩,⟨Z1306,Z5729,Z1306,Z1306⟩,⟨Z2178,(R Z6552 u92 92),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z612 u92 92),(R (R Z4680 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1575,Z5986,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z6863,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3322⟩⟩,⟨⟨⟨Z113,Z3583,Z113,Z113⟩,⟨Z986,(R Z5085 u78 78),Z986,Z986⟩,⟨Z1840,Z6222,Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R Z7454 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3799,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u87 Z1183 87),Z5374,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2018,(R Z6412 u92 92),Z2018,Z2018⟩,(R u126 (R u86 Z2780 86) 126)⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨Z1383,Z5763,Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z6592 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z4780 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1606 87),Z6032,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),(R (R Z6992 u92 92) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3378⟩⟩,⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨Z1004,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨Z1880,(R Z6280 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R Z7536 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3852,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1199 87),Z5407,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,Z6450,Z2060,Z2060⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4497 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,(R (R Z5819 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u43 Z2245 43),Z6696,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z773,(R (R Z4864 u56 56) u120 120),Z773,Z773⟩,⟨Z1627,Z6080,Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R (R Z7128 u92 92) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,(R (R Z4890 u56 56) u120 120),Z810,Z810⟩,⟨Z1636,(R Z6106 u16 16),Z1636,Z1636⟩,⟨(R Z2484 u128 128),(R Z7141 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z172,Z3644,Z172,Z172⟩,⟨Z1009,Z5198,Z1009,Z1009⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨Z2628,(R Z7599 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z3866,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z5416,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2076,Z6464,Z2076,Z2076⟩,(R Z2970 u26 26)⟩,⟨⟨(R u43 Z522 43),Z4504,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1435 u26 26),(R (R Z5832 u56 56) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2250 43),Z6758,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4998 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z6152,Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z7302 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z193,Z3690,Z193,Z193⟩,⟨(R (R Z1064 u22 22) u23 23),Z5267,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1962,Z6338,Z1962,Z1962⟩,⟨(R Z2679 u120 120),(R (R Z7736 u92 92) u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1267,Z5697,Z1267,Z1267⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6514,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999⟩,⟨⟨(R Z586 u16 16),(R (R Z4608 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1514 u94 94),Z5958,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z6839 u92 92) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,(R (R Z5051 u56 56) u120 120),Z944,Z944⟩,⟨Z1781,(R Z6196 u92 92),Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z7399,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3759,Z249,Z249⟩,⟨(R (R u86 Z1142 86) u94 94),Z5357,(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z1990,Z6382,Z1990,Z1990⟩,⟨Z2734,(R Z7784 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z399,(R Z4124 u78 78),Z399,Z399⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z5739 u56 56) u120 120),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2204,(R Z6564 u92 92),Z2204,Z2204⟩,Z3056⟩,⟨⟨Z618,(R (R Z4709 u56 56) u120 120),Z618,Z618⟩,⟨Z1584,(R Z5996 u94 94),Z1584,Z1584⟩,⟨(R u109 Z2325 109),(R Z6892 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3599,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,(R Z5137 u78 78),Z993,Z993⟩,⟨Z1856,(R Z6242 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7492 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z302,Z3814,Z302,Z302⟩,⟨(R u87 Z1188 87),Z5379,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,Z6422,Z2044,Z2044⟩,(R u87 Z2828 87)⟩,⟨⟨Z472,Z4230,Z472,Z472⟩,⟨(R Z1407 u92 92),Z5774,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),Z6612,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3105⟩,⟨⟨(R Z694 u16 16),Z4790,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1611,Z6050,Z1611,Z1611⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7003 u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z820,(R Z4905 u78 78),Z820,Z820⟩,⟨(R Z1646 u16 16),Z6114,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2491 49),(R Z7183 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3654,Z178,Z178⟩,⟨Z1022,Z5207,Z1022,Z1022⟩,⟨(R u45 Z1892 45),Z6306,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u56 56),(R Z7647 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨(R u87 (R u86 Z1228 86) 87),Z5660,(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨Z2082,Z6476,Z2082,Z2082⟩,(R u90 Z2976 90)⟩,⟨⟨(R u43 Z532 43),(R (R Z4538 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1468,(R (R Z5847 u56 56) u120 120),Z1468,Z1468⟩,⟨(R u107 Z2270 107),Z6794,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5011,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z6170 u16 16),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3712,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z5282,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1967,Z6356,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z7754 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z381,(R (R Z4036 u56 56) u120 120),Z381,Z381⟩,⟨(R Z1279 u26 26),(R (R Z5704 u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6536 u92 92) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z590 u16 16),Z4638,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1518,(R Z5968 u16 16),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R Z6849 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R (R (R Z5069 u56 56) u78 78) u120 120),Z960,Z960⟩,⟨Z1807,Z6204,Z1807,Z1807⟩,⟨(R u113 Z2550 113),(R Z7414 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3765,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1175 87),Z5362,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,Z6390,Z1995,Z1995⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7791 u94 94),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z403,(R Z4160 u78 78),Z403,Z403⟩,⟨(R (R u90 Z1358 90) u94 94),Z5744,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2213 43),(R Z6578 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u45 Z628 45),(R (R Z4717 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1599,Z6006,Z1599,Z1599⟩,⟨Z2329,(R Z6937 u94 94),Z2329,Z2329⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z997,(R (R (R Z5161 u56 56) u78 78) u120 120),Z997,Z997⟩,⟨Z1863,(R Z6250 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z7522 u92 92) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3825,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),Z5385,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,Z6432,Z2049,Z2049⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z484 u26 26),(R (R Z4240 u56 56) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1411 u92 92),(R (R Z5785 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2238 107),Z6622,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z746 u16 16),Z4844,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),(R Z6061 u92 92),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7025,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R (R Z4933 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6124,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2496 49),(R Z7257 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z185,Z3672,Z185,Z185⟩,⟨Z1034,(R (R Z5254 u56 56) u120 120),Z1034,Z1034⟩,⟨(R u109 Z1930 109),(R Z6316 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z7654 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z360,Z3892,Z360,Z360⟩,⟨(R u87 Z1233 87),(R (R Z5676 u56 56) u120 120),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2090,Z6488,Z2090,Z2090⟩,(R u126 Z2984 126)⟩,⟨⟨(R u107 Z548 107),Z4560,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1473,(R (R Z5857 u56 56) u120 120),Z1473,Z1473⟩,⟨(R u107 Z2274 107),Z6801,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R (R Z5032 u56 56) u120 120),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1768,Z6180,Z1768,Z1768⟩,⟨Z2522,(R (R Z7354 u16 16) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1125 86),Z5295,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1975,(R Z6364 u92 92),Z1975,Z1975⟩,⟨(R u49 Z2700 49),(R Z7773 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,⟨(R u90 Z1287 90),Z5716,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(R Z6544 u92 92),Z2175,Z2175⟩,(R u107 Z3033 107)⟩,⟨⟨Z602,(R (R Z4660 u56 56) u120 120),Z602,Z602⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),Z5978,(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨(R u109 Z2316 109),(R Z6853 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z969 87),(R Z5082 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1827 107),Z6216,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3774,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1180 87),(R (R Z5369 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2008,Z6404,Z2008,Z2008⟩,(R u86 Z2770 86)⟩,⟨⟨Z429,(R (R (R Z4174 u56 56) u78 78) u120 120),Z429,Z429⟩,⟨Z1362,Z5751,Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R Z6586 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3080⟩,⟨⟨(R u109 Z659 109),(R (R Z4747 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1603 87),Z6016,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),(R Z6972 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩⟩,⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨Z1001,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨Z1876,(R (R Z6260 u16 16) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7533 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3845,Z333,Z333⟩,⟨(R u87 Z1196 87),(R (R Z5399 u56 56) u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2054,Z6440,Z2054,Z2054⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 Z499 90),(R (R Z4298 u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1421,(R (R Z5807 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2242,Z6676,Z2242,Z2242⟩,(R u109 Z3143 109)⟩,⟨⟨Z750,(R (R Z4855 u56 56) u120 120),Z750,Z750⟩,⟨Z1621,Z6070,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7086 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z828,Z4947,Z828,Z828⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6134 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z7278,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3682,Z189,Z189⟩,⟨(R Z1040 u92 92),Z5262,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1950,Z6328,Z1950,Z1950⟩,⟨(R Z2675 u120 120),(R Z7658 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z369,Z4016,Z369,Z369⟩,⟨(R u86 Z1241 86),(R (R Z5689 u56 56) u120 120),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R Z2098 u120 120),(R Z6500 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z557 107),(R (R Z4576 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,(R (R Z5865 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2278 107),(R Z6820 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z923 90),Z5042,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1775,Z6188,Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1133 86),(R (R Z5307 u56 56) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1985,Z6372,Z1985,Z1985⟩,⟨(R u113 Z2714 113),(R Z7778 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z394,Z4104,Z394,Z394⟩,⟨(R u90 Z1341 90),(R (R Z5734 u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2195,(R Z6554 u92 92),Z2195,Z2195⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z614 u92 92),Z4692,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1576,Z5988,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z6869,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z5087 u78 78),Z989,Z989⟩,⟨Z1844,Z6226,Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R Z7455 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨(R u87 Z1184 87),Z5375,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2020,(R Z6414 u94 94),Z2020,Z2020⟩,Z2787⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨Z1384,(R (R Z5764 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u107 Z2229 107),(R Z6594 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z665 u78 78),Z4781,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1607 87),Z6036,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2357 109),(R Z6994 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3380⟩⟩,⟨⟨⟨Z162,Z3635,Z162,Z162⟩,⟨Z1005,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1005,Z1005⟩,⟨Z1881,(R Z6282 u16 16),Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z7569 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3854,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1201,(R (R Z5408 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2062,Z6452,Z2062,Z2062⟩,Z2942⟩,⟨⟨Z512,(R (R Z4498 u56 56) u120 120),Z512,Z512⟩,⟨Z1431,(R (R Z5824 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u43 Z2246 43),(R Z6722 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z774,Z4867,Z774,Z774⟩,⟨(R u64 Z1629 64),Z6084,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2476,(R Z7137 u94 94),Z2476,Z2476⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29426 ok29426)
