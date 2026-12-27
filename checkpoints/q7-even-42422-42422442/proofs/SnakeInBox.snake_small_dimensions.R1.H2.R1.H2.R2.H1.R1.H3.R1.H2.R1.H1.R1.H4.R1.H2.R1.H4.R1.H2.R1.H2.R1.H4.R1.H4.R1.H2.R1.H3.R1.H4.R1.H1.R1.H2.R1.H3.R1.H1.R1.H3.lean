import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841538044854318) (lf 57349) (lf 57349)) (node (lf 34637770743847) (lf 1080966175753977886) (lf 34637770743847) (lf 34637770743847)) (node (lf 1080978823360118984) (lf 1080976073640476736) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926621122617) (lf 936849882931986452) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1679493) (lf 113262784905294) (lf 1679493) (lf 1679493)) (node (lf 64325255864357) (lf 7527136365566029725736) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321741) (lf 139654083887224) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 9445525690541763067942) (lf 3547567) (lf 3547567))) (node (node (lf 6510092313) (lf 131953072652312) (lf 6510092313) (lf 6510092313)) (node (lf 1581229) (lf 1080976072298299436) (lf 1581229) (lf 1581229)) (node (lf 7449927719) (lf 1098994319501459506) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 9445615772429915291704) (lf 3293509) (lf 3293509))) (node (node (lf 97318121824393) (lf 116556554731544) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 16107110452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773452463) (lf 8781587002582412951560) (lf 140203773452463) (lf 140203773452463)) (lf 3391869))) (node (node (node (lf 1597575) (lf 123158389325876) (lf 1597575) (lf 1597575)) (node (lf 792729753094504590) (lf 900806794946347038) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 118761551708356) (lf 131954281250880) (lf 118761551708356) (lf 118761551708356)) (node (lf 16846315707) (lf 8707610890496253411364) (lf 16846315707) (lf 16846315707))) (node (node (lf 122889) (lf 16107724924) (lf 122889) (lf 122889)) (node (lf 135802102669479) (lf 131952670605352) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564909264) (lf 134148203995156) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309861) (lf 828755794085740586) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044026257412) (lf 864791188308672536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638307647519) (lf 1008901980485484590) (lf 34638307647519) (lf 34638307647519)) (node (lf 132506789159081) (lf 6493893499862860808200) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424597) (lf 9445831951809099235396) (lf 3424597) (lf 3424597))) (node (node (lf 8560118005452542083208) (lf 7822176178857304195102) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 918834387595395126) (lf 15772262603) (lf 15772262603)) (node (lf 141303419347153) (lf 9445534684546878291982) (lf 141303419347153) (lf 141303419347153)) (lf 107214597963800))) (node (node (node (lf 1613957) (lf 878307492936286266) (lf 1613957) (lf 1613957)) (node (lf 132503030849705) (lf 954849990743326750) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728663) (lf 1144024264971616328) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 9002803831672416895012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83418980840614172431630340) (lf 1008893184392282136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 9371729710346070769708) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 1098994318561935396) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 8707664940288851722288) (lf 3178801) (lf 3178801))) (node (node (lf 127005875314855) (lf 1144016568389681176) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248559281) (lf 131953073258542) (lf 17248559281) (lf 17248559281)) (node (lf 16040943819) (lf 9002749773083725561864) (lf 16040943819) (lf 16040943819)) (lf 3490145)) (node (node (lf 59926672416811) (lf 9371720695450234617886) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 100063880609846) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 90164114522132) (lf 16846332147) (lf 16846332147)) (lf 107212987334686))) (node (node (node (lf 109960357789828) (lf 107215269593152) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 8264916056523206393896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901657) (lf 1008922872817385556) (lf 8120901657) (lf 8120901657)) (node (lf 70926620958785) (lf 1062939679261179940) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 3959676955) (lf 837764092583575576) (lf 3959676955) (lf 3959676955)) (node (lf 12416630952) (lf 819749698503360556) (lf 12416630952) (lf 12416630952)) (node (lf 7852564517) (lf 1071972721200316458) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 9003074054247129382960) (lf 3211577) (lf 3211577))) (node (node (lf 57728185999399) (lf 1144024264971190296) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 105561438289972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1067481769849749676) (lf 9445525674049088651272) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162479)) (node (node (lf 15906250925) (lf 131951998959646) (lf 15906250925) (lf 15906250925)) (node (lf 5436465229) (lf 9371900854828492554298) (lf 5436465229) (lf 5436465229)) (node (lf 16443654356) (lf 801737494051029012) (lf 16443654356) (lf 16443654356)) (lf 92369915904040)))) (node (node (node (node (lf 548871) (lf 1008913530592428078) (lf 548871) (lf 548871)) (node (lf 61027123585063) (lf 7527136360068471586846) (lf 61027123585063) (lf 61027123585063)) (node (lf 696403) (lf 927847084408291392) (lf 696403) (lf 696403)) (node (lf 113643749955258445950943288) (lf 107756703432724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154370575) (lf 116561319755860) (lf 3154370575) (lf 3154370575)) (node (lf 11363716797751741530132) (lf 864783495485456424) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389369933) (lf 950373879711924232) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 9445561719338782097446) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 102258474123288) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 1080980470344876076) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257831) (lf 1062972119954849848) (lf 15638257831) (lf 15638257831)) (node (lf 3457353) (lf 9003074058645175894072) (lf 3457353) (lf 3457353))) (node (node (lf 128104447402121) (lf 123153624596504) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 139646433427508) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372022478413690945710) (lf 9003074032256896827400) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3506557))) (node (node (node (lf 1335443) (lf 13087244340) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 7822338308443889827870) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 1144019866925105216) (lf 974937) (lf 974937)) (node (lf 114852675792889672658419804) (lf 6789167521225479897124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 663567) (lf 139651063988348) (lf 663567) (lf 663567)) (node (lf 1107986675685179542) (lf 1144006672785539112) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1153045214564909264) (lf 950352990869733412) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 9002839863767970807850) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284316102818) (lf 100063611633688) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 96111964126363120197550110) (lf 8264979110216524578862) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1080992019110232232) (lf 8559928836122088685576) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359063) (lf 9445831973799331790956) (lf 3359063) (lf 3359063))) (node (node (lf 32438747504683) (lf 756691607138664478) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419314353) (lf 1098956382189109262) (lf 141303419314353) (lf 141303419314353)) (lf 113262784528408))) (node (node (node (lf 9597689991) (lf 1008913531397734458) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 1008893186271871006) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 954875279510765644) (lf 1630359) (lf 1630359)) (node (lf 1153061708850118878) (lf 7674647265562168016932) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3691192343) (lf 1144001175226662936) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 954857684640104492) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 7231952435987167510576) (lf 3227955) (lf 3227955))) (node (node (lf 8486285992611741450374) (lf 954868679756480536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1144009971320455214) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 7674593206973476683784) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228003)) (node (node (lf 1351139265060642852) (lf 7822203200455068467230) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 100949364644900102929432590) (lf 1080969476167958586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 1098968476816801812) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900827138461597726))) (node (node (node (lf 109962438189188) (lf 1144021520621748288) (lf 109962438189188) (lf 109962438189188)) (node (lf 837769598262853778) (lf 6715398561528040243240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778333) (lf 131955623428180) (lf 778333) (lf 778333)) (node (lf 141303419248833) (lf 9002947946860493013028) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 86441664369572064459407374) (lf 927836086473162776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576050203) (lf 837764097012875308) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638241477) (lf 1153044111562899498) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 7674674294856513683506) (lf 3440955) (lf 3440955))) (node (node (lf 57727649128485) (lf 112158239719448) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 1008918473160097844) (lf 5302198343) (lf 5302198343)) (node (lf 69826438291535) (lf 828737102388068360) (lf 69826438291535) (lf 69826438291535)) (lf 3482023)) (node (node (lf 15906218149) (lf 6863008537417445982238) (lf 15906218149) (lf 15906218149)) (node (lf 5436448841) (lf 9371954898024021098554) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 936845484885409812) (lf 2023543) (lf 2023543)) (lf 864783491928686632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519413788718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221931) (lf 1080969474288910366) (lf 131403519221931) (lf 131403519221931)) (node (lf 1728659) (lf 954868682172563520) (lf 1728659) (lf 1728659)) (node (lf 113643749955257345633878072) (lf 1099008059235991572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113810124955787) (lf 131956429316192) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 1080976072029863976) (lf 31339772796967) (lf 31339772796967)) (node (lf 778271) (lf 1152999578523033614) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 792726997066711082) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 113254932578328) (lf 1400995) (lf 1400995)) (node (lf 69823350956079) (lf 1008900882584829996) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076870068535266164902) (lf 140746078969918) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 1098986069003108414) (lf 3490125) (lf 3490125))) (node (node (lf 101716168319113) (lf 139654083887128) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 837769594302578742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192107185) (lf 7674584203072756809742) (lf 132507192107185) (lf 132507192107185)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 927848737836482614) (lf 2483101701) (lf 2483101701)) (node (lf 3288719401) (lf 9371864810638310735902) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038938879508502) (lf 9371873840927309676616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14020088513050675347548) (lf 9002776810074652622884) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 663601) (lf 86864908501016) (lf 663601) (lf 663601)) (node (lf 31339772813353) (lf 7379481350381815316524) (lf 31339772813353) (lf 31339772813353)) (node (lf 942187) (lf 950357388916310052) (lf 942187) (lf 942187)) (node (lf 3195179) (lf 8560226092389193351210) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 900822184887795736) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 864786794288775214) (lf 4362592313) (lf 4362592313)) (node (lf 7315742795) (lf 936823494652624904) (lf 7315742795) (lf 7315742795)) (lf 3539287)) (node (node (lf 90068884532267569981440010) (lf 7379472335485979164702) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285802504260) (lf 9371900852629469298742) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9445818464107210014896) (lf 9002947934765865107470) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 16107724824))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880040) (lf 1144046257351671838) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510288981) (lf 131955086557260) (lf 6510288981) (lf 6510288981)) (node (lf 70927023841377) (lf 828752495550857252) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671546503) (lf 954855485616750616) (lf 10671546503) (lf 10671546503)) (node (lf 66524279021593) (lf 94566321913900) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 950357389318963242) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 9445561724836340236336) (lf 3506485) (lf 3506485))) (node (node (lf 26940786663461) (lf 105561438289944) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 100063611633716) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429788191944845590604) (lf 765686707604766728) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3211625)) (node (node (lf 11611234469) (lf 819741997224329246) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 7822338323837052616762) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 801734195516096532) (lf 68727597867093) (lf 68727597867093)) (lf 1008913529518686238))) (node (node (node (lf 1400971) (lf 1008918477656555596) (lf 1400971) (lf 1400971)) (node (lf 8929061901273685835922) (lf 954855485616848936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1007643) (lf 1144030862041382996) (lf 1007643) (lf 1007643)) (node (lf 1157564758318907584) (lf 9003074047650059616292) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 122056462221454) (lf 94566053412888) (lf 122056462221454) (lf 122056462221454)) (node (lf 11585104751532957843482) (lf 7822284272944942678060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676901) (lf 1004410480854859824) (lf 15906676901) (lf 15906676901)) (node (lf 3211583) (lf 9445561725935851864114) (lf 3211583) (lf 3211583))) (node (node (lf 31339370061833) (lf 1008919572671741976) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 131955623100468) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090799) (lf 9002839845076273135624) (lf 132507192090799) (lf 132507192090799)) (lf 3408249)) (node (node (lf 34637904994347) (lf 1080963976730689566) (lf 34637904994347) (lf 34637904994347)) (node (lf 132505178595533) (lf 102262903865402) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 1153018270220419092) (lf 8523800631) (lf 8523800631)) (lf 92369916493864)))) (node (node (node (node (lf 1335429) (lf 105564055535668) (lf 1335429) (lf 1335429)) (node (lf 96218744414351) (lf 7600959365160463040542) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 1008911877701107776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833403) (lf 6494001601647080685604) (lf 8523833403) (lf 8523833403))) (node (node (lf 927828394254614662) (lf 123158389555296) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855638) (lf 1080987067146305576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826975) (lf 122607358050324) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 801734196321468458) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 8053489688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 1144046258291195948) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282128667113555558440) (lf 1099008066416705644) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 1153055653616320574) (lf 3457359) (lf 3457359))) (node (node (lf 128105521225897) (lf 6346436652957855711262) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443753096) (lf 864791192335286326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 141303419363505) (lf 8560036925811680657422) (lf 141303419363505) (lf 141303419363505)) (lf 107212987154456))) (node (node (node (lf 1122437) (lf 131954483052598) (lf 1122437) (lf 1122437)) (node (lf 11215908654132681343016) (lf 927828392979054622) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2023641) (lf 131954818089032) (lf 2023641) (lf 2023641)) (node (lf 69826975227967) (lf 792723698531827748) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 115460667523219) (lf 900806791724777496) (lf 115460667523219) (lf 115460667523219)) (node (lf 66524816023607) (lf 8264925065921484406828) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1004410480049553444) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 9445795908718429044778) (lf 3375405) (lf 3375405))) (node (node (lf 88859811084653856798556166) (lf 1008908577555300376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8657575999) (lf 1080987067548958766) (lf 8657575999) (lf 8657575999)) (node (lf 16846266603) (lf 6493992579054663139336) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 8633913990596238000266) (lf 8264916051025648255006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432133) (lf 9371954895824997842998) (lf 14027432133) (lf 14027432133)) (node (lf 9445818463007429755056) (lf 765702099425329172) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 13087211544))) (node (node (node (lf 4899282953) (lf 1008911880586788928) (lf 4899282953) (lf 4899282953)) (node (lf 63225610018867) (lf 774711498374479912) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120967257) (lf 1080987069696442446) (lf 8120967257) (lf 8120967257)) (node (lf 70927023611969) (lf 8707691955289546227748) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 3825410069) (lf 92367298560024) (lf 3825410069) (lf 3825410069)) (node (lf 94300641436780481642561560) (lf 7600878308063751618604) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7047258149) (lf 950373881993625642) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 8560172052492199690288) (lf 3424567) (lf 3424567))) (node (node (lf 31339370061863) (lf 954873077803057176) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 954868679756480564) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507057823949) (lf 792708305369038856) (lf 132507057823949) (lf 132507057823949)) (lf 3178861)) (node (node (lf 15906218155) (lf 918821190502875166) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092016033906830) (lf 8265096210403906191418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 1044928579017981972) (lf 68727329169461) (lf 68727329169461)) (lf 89620801880094))) (node (node (node (lf 13624500363) (lf 954876383787122766) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 9371765736944066543656) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 123153624793184) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 9445498668943998795814) (lf 3252619) (lf 3252619))) (node (node (lf 532511) (lf 819750793317302296) (lf 532511) (lf 532511)) (node (lf 138001260109995) (lf 864785694777147436) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003074085041038983332) (lf 1098975073887051824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 9445795913116475555890) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824421) (lf 1144027563506122776) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 131956428505140) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735759) (lf 7674728314962298044424) (lf 140203907735759) (lf 140203907735759)) (lf 3539321)) (node (node (lf 26941189316623) (lf 7084387480700872769566) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 900825486644019264) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 1062947375842476052) (lf 17114783975) (lf 17114783975)) (lf 131954482970668))))) (node (node (node (node (node (lf 155653) (lf 927848737299611694) (lf 155653) (lf 155653)) (node (lf 34637770743823) (lf 837756400163045406) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080987069898670284) (lf 918839885153534016) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 66528306077753) (lf 1062950674377408532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1679533) (lf 1144027568137027662) (lf 1679533) (lf 1679533)) (node (lf 64325255864341) (lf 7600923341861002149928) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 139654083887228) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 801731997298212902) (lf 3178761) (lf 3178761))) (node (node (lf 794689) (lf 95665565057048) (lf 794689) (lf 794689)) (node (lf 12886425772) (lf 918828890037256236) (lf 12886425772) (lf 12886425772)) (node (lf 16040927463) (lf 1153044112099770418) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 9002947957855609290808) (lf 3342661) (lf 3342661))) (node (node (lf 128104984289447) (lf 1144030862041055256) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 16107143220) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773255855) (lf 9002947931467330224136) (lf 140203773255855) (lf 140203773255855)) (lf 3416479))) (node (node (node (lf 1204363) (lf 10939727924) (lf 1204363) (lf 1204363)) (node (lf 1071953480082866342) (lf 900806795214782494) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 134154915848402) (lf 1144046259633373248) (lf 134154915848402) (lf 134154915848402)) (node (lf 16846250171) (lf 9445480653445977653284) (lf 16846250171) (lf 16846250171))) (node (node (lf 3288457225) (lf 139654084452478) (lf 3288457225) (lf 3288457225)) (node (lf 828762948696850582) (lf 131952670638120) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709958062288) (lf 134155384815636) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326245) (lf 7231952432688632627242) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 954863182198259736) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 95665833541678) (lf 69823216672815) (lf 69823216672815)) (node (lf 1080992019110461640) (lf 6789041405042750504968) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473749) (lf 8707908152260916215888) (lf 3473749) (lf 3473749))) (node (node (lf 8560118009301034123400) (lf 8264898036627138740254) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634004080183119200394) (lf 9371864823832450269238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303419347121) (lf 7674674275065304383502) (lf 141303419347121) (lf 141303419347121)) (lf 107214866432024))) (node (node (node (lf 13221798021) (lf 927848738104918074) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 9371900839435329765406) (lf 132504104607919) (lf 132504104607919)) (node (lf 2023647) (lf 1080977173957427276) (lf 2023647) (lf 2023647)) (node (lf 9445881521099734106334) (lf 9445525689442251440164) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10182981059645083369476) (lf 131951998779416) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 819749693805723692) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 1099000915631702052) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 9002812845468741419056) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298439) (lf 900825483422728216) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695665) (lf 131953073291310) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943787) (lf 9445471630853560107016) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 59926403964965) (lf 7084333437505344225310) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1144014369366933558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 882795691481792532) (lf 16443662515) (lf 16443662515)) (lf 878304192522305566))) (node (node (node (lf 900812293645844612) (lf 105564056027200) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031319406406267060242) (lf 774711502937882664) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15101272277) (lf 1008922873085821012) (lf 15101272277) (lf 15101272277)) (node (lf 141304358904033) (lf 1098968476817014820) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3959644171) (lf 864785690750451736) (lf 3959644171) (lf 3959644171)) (node (lf 12886417576) (lf 8264979109117012951084) (lf 12886417576) (lf 12886417576)) (node (lf 6778560549) (lf 1098994318964588586) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 9445795912016963928112) (lf 3277113) (lf 3277113))) (node (node (lf 57727112241161) (lf 927853678659469336) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1144019866924613684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080994217999302828) (lf 7674647250169005228040) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3211631)) (node (node (lf 15906250925) (lf 86869472083998) (lf 15906250925) (lf 15906250925)) (node (lf 5436465225) (lf 1080987068354265146) (lf 5436465225) (lf 5436465225)) (node (lf 134706416615636) (lf 828759092217905172) (lf 134706416615636) (lf 134706416615636)) (lf 819747502097350696)))) (node (node (node (node (lf 155659) (lf 131954482987054) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169870) (lf 7600923336363444011038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1745107) (lf 927847084676726848) (lf 1745107) (lf 1745107)) (node (lf 113643749955258445950812216) (lf 134148203724820) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301854223) (lf 116561319788628) (lf 5301854223) (lf 5301854223)) (node (lf 11363716797751741415444) (lf 864783495753891880) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 794719) (lf 1004417075240370184) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 8560226090190170095654) (lf 3375385) (lf 3375385))) (node (node (lf 417827) (lf 105557411659800) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 954857687056285740) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911015) (lf 1098994319904112696) (lf 16040911015) (lf 16040911015)) (node (lf 3375437) (lf 9445795916415010439224) (lf 3375437) (lf 3375437))) (node (node (lf 101716705222821) (lf 1144037459110920216) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668906181) (lf 139646433460276) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192107241) (lf 9445831918823750402056) (lf 132507192107241) (lf 132507192107241)) (lf 3539325))) (node (node (node (lf 1597587) (lf 878304194132918326) (lf 1597587) (lf 1597587)) (node (lf 26941189365801) (lf 1080976071358775326) (lf 26941189365801) (lf 26941189365801)) (node (lf 729111) (lf 7822338331533634011208) (lf 729111) (lf 729111)) (node (lf 14020102025499227619436) (lf 765702100767555620) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 401417) (lf 756691601501437976) (lf 401417) (lf 401417)) (node (lf 1107986125593821334) (lf 1144006672785571880) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 9445561721537805353002) (lf 3260711) (lf 3260711))) (node (node (lf 8412490009117514285188) (lf 100063880069144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96114251522628260181950494) (lf 837765196256067630) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1080992018976014504) (lf 8781289765007005958152) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424599)) (node (node (lf 90067113590792198824411146) (lf 6420241643651337650206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 1080980471015964726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789224625) (lf 7674728318260832927758) (lf 132506789224625) (lf 132506789224625)) (lf 116561319460888))) (node (node (node (lf 10134560903) (lf 131954483085370) (lf 10134560903) (lf 10134560903)) (node (lf 864788446912544936) (lf 9371954882630858309662) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 2023575) (lf 9371900864724097204300) (lf 2023575) (lf 2023575)) (node (lf 1148555360443678942) (lf 8707664933691781955620) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3691241495) (lf 774711497837576216) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 1008900880973856812) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990851) (lf 1044957720237375526) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 8560118009296671146032) (lf 3277107) (lf 3277107))) (node (node (lf 8486322021408760414342) (lf 1008911876090232856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 864791188308672564) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 11879686315) (lf 8264925058224903012382) (lf 11879686315) (lf 11879686315)) (node (lf 114912858300559) (lf 864793391090106426) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 1153011673150554132) (lf 2007157) (lf 2007157)) (lf 918841536971112478))) (node (node (node (lf 2885804043) (lf 927851487487967304) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376620322978) (lf 6862972514117985091624) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007709) (lf 1144046260975550548) (lf 1007709) (lf 1007709)) (node (lf 141304291786976) (lf 9445669804630327558180) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 14899470486) (lf 954857684640038936) (lf 14899470486) (lf 14899470486)) (node (lf 11584834533905444192282) (lf 7379562415175108132908) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15638241445) (lf 950357389721616432) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 8560118010396182773810) (lf 3506491) (lf 3506491))) (node (node (lf 31338833158153) (lf 112158508154904) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 112158239719476) (lf 13893181639) (lf 13893181639)) (node (lf 69826438094895) (lf 7674674271766769500168) (lf 69826438094895) (lf 69826438094895)) (lf 3277173)) (node (node (lf 1941677) (lf 7084369466302363254814) (lf 1941677) (lf 1941677)) (node (lf 6510223437) (lf 131953878564922) (lf 6510223437) (lf 6510223437)) (node (lf 8523817079) (lf 1044931877552914452) (lf 8523817079) (lf 8523817079)) (lf 927848736896958504)))) (node (node (node (node (lf 1106053) (lf 100066497314868) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 864777997927317534) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 954868682440998976) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1153051255569743892) (lf 2056315) (lf 2056315))) (node (node (lf 113810124955783) (lf 123156242038880) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930791) (lf 927833890268758056) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843423) (lf 116009482878996) (lf 1843423) (lf 1843423)) (node (lf 3440927) (lf 9002803834970951778346) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 116553870114840) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 1008900882853265452) (lf 69823350956063) (lf 69823350956063)) (node (lf 1908841) (lf 1099008059235991635) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 1153029265336860734) (lf 3359055) (lf 3359055))) (node (node (lf 128105521160357) (lf 8322482200) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 7822284278442500816950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 1008906383028650038) (lf 2483200005) (lf 2483200005)) (node (lf 4362477615) (lf 7822347315643144585246) (lf 4362477615) (lf 4362477615)) (node (lf 1777875) (lf 954873080487510088) (lf 1777875) (lf 1777875)) (node (lf 14020102025498824900700) (lf 9445498667844487168036) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1204243) (lf 819741997224149016) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 7527055302971760164908) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 1004400584444756004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 9002947950159027896362) (lf 3244331) (lf 3244331))) (node (node (lf 30239724216359) (lf 918836583665713176) (lf 30239724216359) (lf 30239724216359)) (node (lf 70922862583865) (lf 8265042160611307880494) (lf 70922862583865) (lf 70922862583865)) (node (lf 7315742763) (lf 1062924286098046984) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 6862972516324592599178) (lf 7527046288075924013086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432139) (lf 1080987068085829686) (lf 14027432139) (lf 14027432139)) (node (lf 8892402629997261095088) (lf 8707908115977032499214) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 8053350424))) (node (node (node (lf 1122313) (lf 918841539252813888) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 86869741076510) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5973385289) (lf 112158508515404) (lf 5973385289) (lf 5973385289)) (node (lf 70927023841345) (lf 7231952429390097743908) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12282224791) (lf 1008898681950502936) (lf 12282224791) (lf 12282224791)) (node (lf 94298575369917379513745432) (lf 1144008871808237612) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1876069) (lf 950360687853895722) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 1062946276330946608) (lf 3522869) (lf 3522869))) (node (node (lf 31338833174565) (lf 1144019866924613656) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1144014369366392884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429788191944845590572) (lf 7674611221371986198536) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260777)) (node (node (lf 11611234469) (lf 837756396002246686) (lf 11611234469) (lf 11611234469)) (node (lf 8191291231262545068174) (lf 1080976073237823546) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 828755793682972692) (lf 68727597867061) (lf 68727597867061)) (lf 131954482855966))) (node (node (node (lf 1663115) (lf 1008918479804039244) (lf 1663115) (lf 1663115)) (node (lf 31339638579237) (lf 92367030222888) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608356753915930) (lf 131956428701792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303352131776) (lf 9445795905419894161444) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 253977) (lf 94566321848344) (lf 253977) (lf 253977)) (node (lf 12550824107) (lf 8265006130714777223212) (lf 12550824107) (lf 12550824107)) (node (lf 16443547845) (lf 1044957720908464176) (lf 16443547845) (lf 16443547845)) (node (lf 3244351) (lf 1098976173398409266) (lf 3244351) (lf 3244351))) (node (node (lf 57728186064937) (lf 131955220398104) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 116556286296116) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 9445561702846107680776) (lf 140203907735783) (lf 140203907735783)) (lf 3424633)) (node (node (lf 26941189349391) (lf 819742001653530654) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573321) (lf 1144016568390189114) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 828760191729549332) (lf 7986798647) (lf 7986798647)) (lf 927848737165393964)))) (node (node (node (node (lf 1597573) (lf 113262784528436) (lf 1597573) (lf 1597573)) (node (lf 131403384971431) (lf 7822320294045380313118) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632852) (lf 1008911877969543232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816755) (lf 6789149506826970382372) (lf 17114816755) (lf 17114816755))) (node (node (lf 927837190347636870) (lf 1144037461594194016) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107957927) (lf 1008898683561574440) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 122607894986772) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 8560090984400371990570) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044227608610) (lf 8321925144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576082975) (lf 94566322470956) (lf 34638576082975) (lf 34638576082975)) (node (lf 108807751456828358694338600) (lf 1153055653616320595) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539279) (lf 8707800059272789360708) (lf 3539279) (lf 3539279))) (node (node (lf 128105521160329) (lf 6862945487022662680606) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 9371810780636921724982) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 7674611224670521081870) (lf 132507191877809) (lf 132507191877809)) (lf 107214061027352))) (node (node (node (lf 11074084997) (lf 100066497855542) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 8265096195010743402526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777815) (lf 131954818121800) (lf 1777815) (lf 1777815)) (node (lf 115457138711704186634747998) (lf 7231916400593078714404) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 46732801122323) (lf 918821190502694936) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279136297) (lf 1080959579623637036) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 9445831937515448074282) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120682653817520134) (lf 131953878056984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806492703664705568816) (lf 1008901982096457774) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906726091) (lf 6789140484234552836104) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 8633913991695749628042) (lf 1080958479172468766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906513101) (lf 131953610129462) (lf 15906513101) (lf 15906513101)) (node (lf 1990771) (lf 792723697592205332) (lf 1990771) (lf 1990771)) (lf 10939760664))) (node (node (node (lf 79791760605869319544422404) (lf 1008913531800387648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92484965266054652776169490) (lf 6715389554328785485864) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510288921) (lf 131955220774990) (lf 6510288921) (lf 6510288921)) (node (lf 70926889590881) (lf 8781478931584518651940) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 31337759285257) (lf 783720896249823256) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 7822239236948668891180) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693637) (lf 1044951123436044330) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 9002893910262034235440) (lf 3506487) (lf 3506487))) (node (node (lf 26940786663433) (lf 131954817695768) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1008911876090232884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080994218402152652) (lf 7674638242969750470664) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3195245)) (node (node (lf 11879686309) (lf 927828389891833886) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 1080980471284400186) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 1062942977795899412) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107212987924510))) (node (node (node (lf 1417355) (lf 1008919579315667022) (lf 1417355) (lf 1417355)) (node (lf 64324987412517) (lf 837761897721184296) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 1144037459111116896) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 6567833615037838524454) (lf 3285391) (lf 3285391))) (node (node (lf 794655) (lf 864786790262095896) (lf 794655) (lf 794655)) (node (lf 137451504287914) (lf 9371810775139363586092) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892455) (lf 1099000916437008432) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 9445831941913494585394) (lf 3178821) (lf 3178821))) (node (node (lf 101716168335525) (lf 1008922871206674456) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 123153356161076) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735727) (lf 9002893888271801679880) (lf 140203907735727) (lf 140203907735727)) (lf 3187075)) (node (node (lf 61026184060967) (lf 7379535385880762466334) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178579145) (lf 900825486912454720) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783927) (lf 1098976173398310932) (lf 17114783927) (lf 17114783927)) (lf 95668450787374))))) (node (node (node (node (node (lf 90119) (lf 954870335063883822) (lf 90119) (lf 90119)) (node (lf 61027123585067) (lf 837756400431480862) (lf 61027123585067) (lf 61027123585067)) (node (lf 1080987069898670280) (lf 918839885421969472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926621024313) (lf 1098979471933243412) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 112161729888388) (lf 1008922877850550356) (lf 112161729888388) (lf 112161729888388)) (node (lf 64324987297813) (lf 7822284270745919422504) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820749) (lf 139646433460344) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 9002812839971183280166) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 95665833492504) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 927836089292013612) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577798375) (lf 101160640299064) (lf 16577798375) (lf 16577798375)) (node (lf 3408201) (lf 9445669815625443835960) (lf 3408201) (lf 3408201))) (node (node (lf 101716168335497) (lf 131956428505112) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 139654083887156) (lf 128106595147973) (lf 128106595147973)) (node (lf 9372026984762366017710) (lf 9445669789237164769288) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3441021))) (node (node (node (lf 1335435) (lf 13087211572) (lf 1335435) (lf 1335435)) (node (lf 1071953480082866318) (lf 9371846796239801221150) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134154714497220) (lf 105561438748736) (lf 134154714497220) (lf 134154714497220)) (node (lf 1144052310303654074) (lf 6494019616045590200356) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 5435940873) (lf 13087244408) (lf 5435940873) (lf 5435940873)) (node (lf 1107986675685277862) (lf 1144046258022760488) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140752589668568) (lf 140752454680596) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 7674674290458467172394) (lf 3162407) (lf 3162407))) (node (node (lf 125905424130181) (lf 1008906378532012056) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823216672799) (lf 8264961095818015064110) (lf 69823216672799) (lf 69823216672799)) (node (lf 1080992019110461608) (lf 639585918038163464) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490133) (lf 9445831958406169002064) (lf 3490133) (lf 3490133))) (node (node (lf 8560118009301034107016) (lf 1080956280149180446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 1080977172481032246) (lf 1679437) (lf 1679437)) (node (lf 132507057660081) (lf 8707691943194918322190) (lf 132507057660081) (lf 132507057660081)) (lf 105564055535640))) (node (node (node (lf 2617319431) (lf 954870335869190202) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833321) (lf 1080987066475216926) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826967) (lf 8265096220299510841420) (lf 1826967) (lf 1826967)) (node (lf 1153061709118619870) (lf 6789203550022498926628) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10182981059645284720644) (lf 86869471903768) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638497305) (lf 837764092583641132) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990891) (lf 1153044111160246308) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 9445534703238575964208) (lf 3162419) (lf 3162419))) (node (node (lf 6715398561535624495238) (lf 918839882200645656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441873584) (lf 95665834098734) (lf 140750441873584) (lf 140750441873584)) (node (lf 16846250155) (lf 6494001586253917896712) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 59926672416805) (lf 7379481342685233922078) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 7527136375461634375738) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 936838887815544852) (lf 16577880243) (lf 16577880243)) (lf 864780749256523806))) (node (node (node (lf 900812293645844612) (lf 107215269625920) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133603213631667) (lf 774711503206318120) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564368585) (lf 9371954912317672259668) (lf 14564368585) (lf 14564368585)) (node (lf 141304358904001) (lf 9002893903664964468772) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1302559) (lf 900814488306286616) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 1080966176693501996) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 1099000916034355242) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 9445831940813982957616) (lf 3359035) (lf 3359035))) (node (node (lf 31339370061861) (lf 954875276826345496) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 1144024264971190324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999)) (lf 3244399)) (node (node (lf 1417381) (lf 86869740519454) (lf 1417381) (lf 1417381)) (node (lf 6510223439) (lf 1008908579166224442) (lf 6510223439) (lf 6510223439)) (node (lf 134706416615636) (lf 96761184387092) (lf 134706416615636) (lf 134706416615636)) (lf 837761900606865448)))) (node (node (node (node (lf 548875) (lf 107214061633582) (lf 548875) (lf 548875)) (node (lf 97318524510375) (lf 7822284265248361283614) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728707) (lf 9371873836529263165504) (lf 1728707) (lf 1728707)) (node (lf 113643491687329514818043960) (lf 1098992666072973332) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5301985295) (lf 1144030866671910996) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 9371810772940340330536) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 950352989393338382) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 6567833617236861780010) (lf 3408153) (lf 3408153))) (node (node (lf 1351843) (lf 109955995041816) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 9371900847131911159852) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 9445831945212029468728) (lf 3391821) (lf 3391821))) (node (node (lf 97318121808009) (lf 16107110424) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 8264979114614571089974) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363565) (lf 1098956382188765198) (lf 141303419363565) (lf 141303419363565)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 864791194952532022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 918821193455861790) (lf 35737416622125) (lf 35737416622125)) (node (lf 974919) (lf 1080976074177347656) (lf 974919) (lf 974919)) (node (lf 14020102025499227619420) (lf 8560054952304818077732) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 663561) (lf 774706000279355416) (lf 663561) (lf 663561)) (node (lf 1515577) (lf 783720896652492844) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 950356289404665892) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 1062942977796063274) (lf 3326247) (lf 3326247))) (node (node (lf 1026913085091496068) (lf 1144014369366392856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1581121) (lf 7600923345159537033262) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 9002650693891923230728) (lf 1925227) (lf 1925227)) (lf 3473751)) (node (node (lf 90068884532267570048622626) (lf 6715389548831227346974) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12249052440094493458500) (lf 954863184614424630) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 141303419117745) (lf 8707800029585975410702) (lf 141303419117745) (lf 141303419117745)) (lf 123158389325848))) (node (node (node (lf 11208302727) (lf 107214866939962) (lf 11208302727) (lf 11208302727)) (node (lf 1080961229026328744) (lf 131951999516702) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002143725928598) (lf 1080987069562224716) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2105473) (lf 9002812838871671652388) (lf 2105473) (lf 2105473))) (node (node (lf 10671546515) (lf 92362466721816) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023593) (lf 131952938483756) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 950356289807319082) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 8707691961886615994416) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707295297670) (lf 131954280759320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1008906378532012084) (lf 1663171) (lf 1663171)) (node (lf 59930564993069) (lf 9445480638052814864392) (lf 59930564993069) (lf 59930564993069)) (lf 3342691)) (node (node (lf 11879686315) (lf 783713204634501150) (lf 11879686315) (lf 11879686315)) (node (lf 131405666967695) (lf 864793391358541882) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867123) (lf 1098969576328445972) (lf 68727597867123) (lf 68727597867123)) (lf 954870333990141982))) (node (node (node (lf 5033287691) (lf 1008916280780783688) (lf 5033287691) (lf 5033287691)) (node (lf 1089971177395601554) (lf 9371729708147047514152) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761883) (lf 116556555026516) (lf 761883) (lf 761883)) (node (lf 141304291786944) (lf 8707908128071660404772) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 14899470478) (lf 1008900880973791256) (lf 14899470478) (lf 14899470478)) (node (lf 11585104751532957909034) (lf 7527136367765052981292) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443613413) (lf 1004403883784994864) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 8707691962986127622194) (lf 3522875) (lf 3522875))) (node (node (lf 57728185999397) (lf 1144026463994478616) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 1144026463994478644) (lf 15503843527) (lf 15503843527)) (node (lf 13503584176538450182190) (lf 8560117987306438590472) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3252619)) (node (node (lf 1433647) (lf 7822239229252087496734) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 131953878597690) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 1062946276330831892) (lf 8121147447) (lf 8121147447)) (lf 1008898686447255592)))) (node (node (node (node (lf 1138821) (lf 107214597963828) (lf 1138821) (lf 1138821)) (node (lf 131403519221927) (lf 864777998195752990) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 9371900858127027437632) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849851) (lf 1153055653616320532) (lf 8523849851) (lf 8523849851))) (node (node (lf 113811198828687) (lf 123158389522528) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680295) (lf 1080980470076440616) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827023) (lf 122606552645652) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 9445525692740786323498) (lf 3473695) (lf 3473695))) (node (node (lf 1351717) (lf 123151745187864) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 9371954890327439704108) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500509225) (lf 1099008065611399276) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 1099005860212703294) (lf 3408207) (lf 3408207))) (node (node (lf 128104447385737) (lf 139646433427480) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 1080969475899523126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192074449) (lf 9445471634152094990350) (lf 132507192074449) (lf 132507192074449)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 1008913531129298998) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 8265069173412979130398) (lf 3288703017) (lf 3288703017)) (node (lf 1827033) (lf 9371900862525073948744) (lf 1827033) (lf 1827033)) (node (lf 2089087) (lf 6567833613938326896676) (lf 2089087) (lf 2089087))) (node (node (lf 3422724115) (lf 837756396002066456) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 7600842279266732589100) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 950360687451242532) (lf 1892581) (lf 1892581)) (node (lf 3260715) (lf 9003056036550084984874) (lf 3260715) (lf 3260715))) (node (node (lf 88858040197222780681601030) (lf 927843783054671896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592305) (lf 9371846805035894243374) (lf 4362592305) (lf 4362592305)) (node (lf 7449960491) (lf 1152996279987634184) (lf 7449960491) (lf 7449960491)) (lf 3391835)) (node (node (lf 8633913991695816810658) (lf 7600833264370896437278) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13758980293) (lf 1008906380142968886) (lf 13758980293) (lf 13758980293)) (node (lf 9445818464107209818288) (lf 9003056021156922195982) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 10939727896))) (node (node (node (lf 2751668233) (lf 927848738507571264) (lf 2751668233) (lf 2751668233)) (node (lf 1466419) (lf 1144001175227400222) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1144026463994871884) (lf 8120901717) (lf 8120901717)) (node (lf 70927023808609) (lf 7674674287159932289060) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12282159239) (lf 131952669949976) (lf 12282159239) (lf 12282159239)) (node (lf 94300641436780481776877608) (lf 7379517379178834346028) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7315726437) (lf 116009885745194) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1098975073886781488) (lf 3359031) (lf 3359031))) (node (node (lf 22542605918217) (lf 918844280247222296) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1008908577555300404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429720636300764741676) (lf 9002776794681489833992) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309929)) (node (node (lf 1417387) (lf 864777994169122846) (lf 1417387) (lf 1417387)) (node (lf 8781650092566125297806) (lf 918836586618650682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 882798990016725012) (lf 66528305913909) (lf 66528305913909)) (lf 89620801847326))) (node (node (node (lf 11476787339) (lf 131955087138892) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 6863008542915004121128) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827019) (lf 131956428734560) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 9445831934216913190948) (lf 3187075) (lf 3187075))) (node (node (lf 4362330137) (lf 1144008871808172056) (lf 4362330137) (lf 4362330137)) (node (lf 16845856947) (lf 1080969475228434476) (lf 16845856947) (lf 16845856947)) (node (lf 16443547813) (lf 1062972119417978928) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 9002947954557074407474) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 113257751363608) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259986953) (lf 116556554731572) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058063) (lf 882780298319216648) (lf 132507192058063) (lf 132507192058063)) (lf 3449251)) (node (node (lf 61026184060971) (lf 819742001921966110) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178595529) (lf 1144016568390221882) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783987) (lf 97860696031252) (lf 17114783987) (lf 17114783987)) (lf 1008900885470511148)))) (node (node (node (node (lf 1138823) (lf 116561319460916) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 8265042151815214858270) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 9371954901322555981888) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114816747) (lf 7674593222366639472676) (lf 17114816747) (lf 17114816747))) (node (node (lf 927837191354310794) (lf 1144037463741677664) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101717107957911) (lf 1008898683830009896) (lf 101717107957911) (lf 101717107957911)) (node (lf 8657838161) (lf 129756532932628) (lf 8657838161) (lf 8657838161)) (node (lf 3227941) (lf 8707664936990316838954) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 139646432870424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 1144008871808794668) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404841) (lf 1153055659991761012) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375445) (lf 9002947964452679057476) (lf 3375445) (lf 3375445))) (node (node (lf 6789194545579406164104) (lf 7084306415907579953182) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302231115) (lf 900819989085880374) (lf 5302231115) (lf 5302231115)) (node (lf 141303419347177) (lf 8560054940210190172174) (lf 141303419347177) (lf 141303419347177)) (lf 10939170840))) (node (node (node (lf 13221568645) (lf 100066497888310) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 1080980469405351966) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728711) (lf 1144046260170244168) (lf 1728711) (lf 1728711)) (node (lf 115457138711704186634616894) (lf 8560081973902582349860) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 46732801155093) (lf 927828389891653656) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 783720901215895596) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1062965521542905892) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 6789203556619568693296) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952352403462) (lf 102262634922008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 1008901982364893230) (lf 12953526449) (lf 12953526449)) (node (lf 15906726059) (lf 7674584199774221926408) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 1417261) (lf 774706005379743774) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 131953610162230) (lf 15906480325) (lf 15906480325)) (node (lf 7852679219) (lf 801730896981164052) (lf 7852679219) (lf 7852679219)) (lf 13087244312))) (node (node (node (lf 110512261111943) (lf 131954483134528) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031319406406334308386) (lf 6862963506918730334248) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120901705) (lf 113258020143182) (lf 8120901705) (lf 8120901705)) (node (lf 70926889590849) (lf 9002839860469435924516) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 3825410057) (lf 94561490010136) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897448) (lf 8264961094718503436332) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315693605) (lf 1062965521945559082) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 9002947953457562779696) (lf 3522871) (lf 3522871))) (node (node (lf 57727649128487) (lf 109959216431128) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 131954280759348) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080994218402152620) (lf 8560081958509419560968) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3244397)) (node (node (lf 11879686309) (lf 954849988058710046) (lf 11879686309) (lf 11879686309)) (node (lf 44535523156041) (lf 954865383637680186) (lf 44535523156041) (lf 44535523156041)) (node (lf 134706416615636) (lf 1098971775351734292) (lf 134706416615636) (lf 134706416615636)) (lf 1144021518340046878))) (node (node (node (lf 1679499) (lf 131955221356622) (lf 1679499) (lf 1679499)) (node (lf 64324987412501) (lf 9371783751342576058408) (lf 64324987412501) (lf 64324987412501)) (node (lf 137453853360330) (lf 1144037459111149664) (lf 137453853360330) (lf 137453853360330)) (node (lf 3293443) (lf 6789194543922755797030) (lf 3293443) (lf 3293443))) (node (node (lf 532505) (lf 918829986595848216) (lf 532505) (lf 532505)) (node (lf 1581243) (lf 1080973873275011116) (lf 1581243) (lf 1581243)) (node (lf 7449944167) (lf 950360688390766642) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 1098979471933292600) (lf 3195205) (lf 3195205))) (node (node (lf 128104447402149) (lf 131955623100440) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 123153624596532) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507191861423) (lf 8560226073697495678984) (lf 132507191861423) (lf 132507191861423)) (lf 3219847)) (node (node (lf 34637904994319) (lf 7822257243650597011486) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781943) (lf 1153019369732063252) (lf 16577781943) (lf 16577781943)) (lf 837765199141748782))))) (node (node (node (node (node (lf 155655) (lf 1008901984982138926) (lf 155655) (lf 155655)) (node (lf 34637770711055) (lf 7379562407478526738462) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080987069898653896) (lf 9371864829330008408128) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 113643749955258445950943320) (lf 1153022668266995732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1171471) (lf 131955624009812) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530148) (lf 8265006128515753967656) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8389369941) (lf 950352988990685192) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 8560118003799113007142) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 100059182432280) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 8265096202707324796972) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638257863) (lf 1044957721445335096) (lf 15638257863) (lf 15638257863)) (node (lf 3424585) (lf 9445777902016500924472) (lf 3424585) (lf 3424585))) (node (node (lf 128105521160359) (lf 123153356161048) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 8322482228) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855513644349823500462) (lf 9445777875628221857800) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473789))) (node (node (node (lf 1597579) (lf 10939760692) (lf 1597579) (lf 1597579)) (node (lf 1071953480082833550) (lf 7600977379558972555294) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 778329) (lf 1144019866925072448) (lf 778329) (lf 778329)) (node (lf 70926889558125) (lf 6567806592340562624548) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 401423) (lf 139651063988344) (lf 401423) (lf 401423)) (node (lf 1107986675685277846) (lf 92367299215400) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 140752589668560) (lf 1004393987374891044) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211559) (lf 8707691958588081111082) (lf 3211559) (lf 3211559))) (node (node (lf 774711505958748292) (lf 131953609588760) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216607263) (lf 819750798014988334) (lf 69823216607263) (lf 69823216607263)) (node (lf 1049465172316979368) (lf 7674485120582419595272) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539285) (lf 9445831971600308535400) (lf 3539285) (lf 3539285))) (node (node (lf 1400875) (lf 756691606870229022) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 927841586850152502) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419314385) (lf 9002839848374808018958) (lf 141303419314385) (lf 141303419314385)) (lf 107215269134360))) (node (node (node (lf 2617368583) (lf 1008908582051905594) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607917) (lf 1008893186003435550) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023623) (lf 954875279242330188) (lf 2023623) (lf 2023623)) (node (lf 1153061709118554334) (lf 801730897786585124) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 2080579607) (lf 86869740339224) (lf 2080579607) (lf 2080579607)) (node (lf 66524279119913) (lf 864785690750517292) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925315) (lf 950352991003951142) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 828759092620623920) (lf 3195187) (lf 3195187))) (node (node (lf 8486322024707362447522) (lf 927847081589604376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 1144009971320422446) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 6789149491433807593480) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 1351139265060642858) (lf 7527055295275178770462) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 100949364644900102929465358) (lf 7822284280641524072506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 1062939679260966932) (lf 16846315699) (lf 16846315699)) (lf 878307491057238046))) (node (node (node (lf 109962438189190) (lf 1144019869408149568) (lf 109962438189190) (lf 109962438189190)) (node (lf 133603213598867) (lf 9371720700947792756776) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101272265) (lf 131955623395412) (lf 15101272265) (lf 15101272265)) (node (lf 141304358772929) (lf 8560226089090658467876) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 4228112399) (lf 918828887084204056) (lf 4228112399) (lf 4228112399)) (node (lf 34638576115755) (lf 837764096744439852) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443580645) (lf 1153037514493132842) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 828760192132251698) (lf 3391803) (lf 3391803))) (node (node (lf 26940786647049) (lf 131955086163992) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 954875276826345524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324303) (lf 9445534681248343408648) (lf 69826438324303) (lf 69826438324303)) (lf 3285391)) (node (node (lf 15906218149) (lf 1144001175226843166) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395977) (lf 1008908579434659898) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443539668) (lf 882802288551657492) (lf 16443539668) (lf 16443539668)) (lf 864783491727163427)))) (node (node (node (node (lf 548883) (lf 107214061666350) (lf 548883) (lf 548883)) (node (lf 97318524510351) (lf 8265006123018195828766) (lf 97318524510351) (lf 97318524510351)) (node (lf 1990867) (lf 8265096213702441074752) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445145505848) (lf 1153035862406725652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 43433863667727) (lf 131956429054048) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930803) (lf 900812292504485928) (lf 34638441930803) (lf 34638441930803)) (node (lf 1040479) (lf 1098956382189281294) (lf 1040479) (lf 1040479)) (node (lf 3522841) (lf 6789194546121779052586) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 112155286732824) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 1080987067414741036) (lf 35738356146207) (lf 35738356146207)) (node (lf 15503777959) (lf 1153044112502423608) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 1044942872669356094) (lf 3457357) (lf 3457357))) (node (node (lf 128104984289445) (lf 16107143192) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 1080966177364590646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192107217) (lf 1152999578522517518) (lf 132507192107217) (lf 132507192107217)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 878307492667850806) (lf 1409359877) (lf 1409359877)) (node (lf 3288719405) (lf 918821193724297246) (lf 3288719405) (lf 3288719405)) (node (lf 974871) (lf 1080977173688991816) (lf 974871) (lf 974871)) (node (lf 14020102025499227553884) (lf 8707628904894762926116) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5436219401) (lf 783713199668314136) (lf 5436219401) (lf 5436219401)) (node (lf 35737953558581) (lf 6715398563727063498796) (lf 35737953558581) (lf 35737953558581)) (node (lf 942183) (lf 1004399484933111844) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 1153014971685650474) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 864793387331960856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356228145) (lf 864786794020339758) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449976939) (lf 738665108095533064) (lf 7449976939) (lf 7449976939)) (lf 3490135)) (node (node (lf 90068884478223274941366282) (lf 7084324430306089467934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802504266) (lf 954863184882860086) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9445818464107210014928) (lf 8781587005880947834894) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 16107462680))) (node (node (node (lf 11208351879) (lf 107214866972730) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564880044) (lf 131951999549470) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777753) (lf 131955086524492) (lf 1777753) (lf 1777753)) (node (lf 70927023841401) (lf 9445534696641506197540) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12282159251) (lf 864783491727163416) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 94566053478444) (lf 66524816023577) (lf 66524816023577)) (node (lf 1597603) (lf 1004399485335765034) (lf 1597603) (lf 1597603)) (node (lf 3424565) (lf 9002839867066505691184) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 105561169854488) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 131953609588788) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 6494019600652427411464) (lf 68726792233005) (lf 68726792233005)) (lf 3178857)) (node (node (lf 130304007577771) (lf 783713204902936606) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717199) (lf 900822188109135930) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415221) (lf 792726996127137812) (lf 68727329415221) (lf 68727329415221)) (lf 1008895937332641822))) (node (node (node (lf 1171595) (lf 1144024269602144328) (lf 1171595) (lf 1171595)) (node (lf 1089973376418857106) (lf 864783491727261736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680011) (lf 1144030862041350228) (lf 680011) (lf 680011)) (node (lf 141304291655872) (lf 9445777891021384646692) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 122056462221454) (lf 131952938418200) (lf 122056462221454) (lf 122056462221454)) (node (lf 11585104751532957909018) (lf 7600923344060025405484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676933) (lf 116010288398384) (lf 15906676933) (lf 15906676933)) (node (lf 3162431) (lf 9002839868166017318962) (lf 3162431) (lf 3162431))) (node (node (lf 57727112224777) (lf 954876376337989656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1008922871206674484) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 8707691939896383438856) (lf 140203907735787) (lf 140203907735787)) (lf 3375481)) (node (node (lf 26941189349415) (lf 8264961087021922041886) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573325) (lf 1144046259230720058) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986896951) (lf 1098975073886666772) (lf 7986896951) (lf 7986896951)) (lf 92369916461096)))) (node (node (node (node (lf 1204357) (lf 102265520603188) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 9371810767442782191646) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632900) (lf 1080987068756918336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389615675) (lf 6272640672762163413028) (lf 8389615675) (lf 8389615675))) (node (node (lf 783713206178758790) (lf 123156242071648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 954855488033030184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2089183) (lf 116009885581332) (lf 2089183) (lf 2089183)) (node (lf 3490079) (lf 6789203553321033809962) (lf 3490079) (lf 3490079))) (node (node (lf 29140078370853) (lf 16106553368) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 131952939040812) (lf 34638576148511) (lf 34638576148511)) (node (lf 13282196222757368004648) (lf 1099008059235991647) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440975) (lf 1099008059235991614) (lf 3440975) (lf 3440975))) (node (node (lf 101716705222793) (lf 139646433460248) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769480) (lf 864791192066850870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192074417) (lf 7674593210272011567118) (lf 132507192074417) (lf 132507192074417)) (lf 3539327))) (node (node (node (lf 4630814725) (lf 131953610481718) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 1080977170870419486) (lf 4362477613) (lf 4362477613)) (node (lf 1777863) (lf 1080987069293789256) (lf 1777863) (lf 1777863)) (node (lf 70927023726655) (lf 6789194542823244169252) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 12013723795) (lf 864777994168942616) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 7822203208151649861676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 1004403882979688484) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 9003074050948594499626) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120685952419553314) (lf 954865381221548056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 70922862583857) (lf 8265096203806836424750) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235)) (lf 3490139)) (node (node (lf 8633859947400709554314) (lf 7822194193255813709854) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906480331) (lf 1008906380411404342) (lf 15906480331) (lf 15906480331)) (node (lf 9445818464106941382832) (lf 9445831922122285285390) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8053612568))) (node (node (node (lf 4899151881) (lf 954870336271843392) (lf 4899151881) (lf 4899151881)) (node (lf 32439284441139) (lf 1144001175227432990) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385241) (lf 9371900865823608832078) (lf 5973385241) (lf 5973385241)) (node (lf 70927023808577) (lf 8560118002699601379364) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1677893641) (lf 92367030124568) (lf 1677893641) (lf 1677893641)) (node (lf 94300641405253634983526424) (lf 7527091331768779194412) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852597349) (lf 950367284923760682) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 1153018270220533808) (lf 3408183) (lf 3408183))) (node (node (lf 57727112241189) (lf 927851479636181016) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 918839882200645684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057873101) (lf 6789194527430081380360) (lf 132507057873101) (lf 132507057873101)) (lf 3342697)) (node (node (lf 15906218155) (lf 900806791724957726) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125265038) (lf 9371864826031473524794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329300533) (lf 936842186350477332) (lf 68727329300533) (lf 68727329300533)) (lf 107212987891742))) (node (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 819747499211669544) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728715) (lf 1144046261780856928) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 6567806593440074252326) (lf 3219847) (lf 3219847))) (node (node (lf 6509813785) (lf 95661001654296) (lf 6509813785) (lf 6509813785)) (node (lf 16845856939) (lf 864785694508711980) (lf 16845856939) (lf 16845856939)) (node (lf 15369543845) (lf 1098975073886953520) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 9003074055346641010738) (lf 3522881) (lf 3522881))) (node (node (lf 57728185999369) (lf 113258019799064) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 1144030862041055284) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058031) (lf 936823494652968968) (lf 132507192058031) (lf 132507192058031)) (lf 3506553)) (node (node (lf 34637904994343) (lf 9371765731446508404766) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353743) (lf 7822320312737077985344) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880247) (lf 936846584397053972) (lf 16577880247) (lf 16577880247)) (lf 1008913530458210348)))) (node (node (node (node (lf 1204359) (lf 123156241842228) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1080973872335487006) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070630109380) (lf 131954281218112) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114816699) (lf 8560036937906308562980) (lf 17114816699) (lf 17114816699))) (node (node (lf 927837191354310790) (lf 16107724920) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101717107859607) (lf 9371954888128416448552) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537232) (lf 129757338238996) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260709) (lf 9002812842170206535722) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 837769590141796376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 1144008871808827436) (lf 69823216705567) (lf 69823216705567)) (node (lf 132506789388457) (lf 6272532570977943535624) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391829) (lf 9003074065242245660740) (lf 3391829) (lf 3391829))) (node (node (lf 8560118009301034123428) (lf 7379454321087469649950) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 7822338321638029361206) (lf 13893214411) (lf 13893214411)) (node (lf 132507057856689) (lf 9002803819577788989454) (lf 132507057856689) (lf 132507057856689)) (lf 13086654488))) (node (node (node (lf 1351813) (lf 864793393975787578) (lf 1351813) (lf 1351813)) (node (lf 106114751783081) (lf 954849990474891294) (lf 106114751783081) (lf 106114751783081)) (node (lf 2023635) (lf 109959485259848) (lf 2023635) (lf 2023635)) (node (lf 115457138711704186097745982) (lf 8707655926492527198244) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 46732801122309) (lf 954849988058529816) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953542185) (lf 783720901484331052) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 1062972118612672548) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 801737494856351792) (lf 3522863) (lf 3522863))) (node (node (lf 100617059377319) (lf 102262903357464) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559289) (lf 9371954891426951331886) (lf 17248559289) (lf 17248559289)) (node (lf 16846282987) (lf 8560027915313891016712) (lf 16846282987) (lf 16846282987)) (lf 3440993)) (node (node (lf 26941055131685) (lf 774706005648179230) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 1144046258962284598) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577896691) (lf 828752495148040212) (lf 16577896691) (lf 16577896691)) (lf 89620801290270))) (node (node (node (lf 92368171745412) (lf 105564055994432) (lf 92368171745412) (lf 92368171745412)) (node (lf 92487031301390908245950482) (lf 7084324435803647606824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973286937) (lf 1080987070099095636) (lf 5973286937) (lf 5973286937)) (node (lf 70926889394241) (lf 9445561718239270469668) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 84628054252196339615170568) (lf 819749693805658136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12886417590) (lf 819749698234925100) (lf 12886417590) (lf 12886417590)) (node (lf 7852564549) (lf 1062972119015325738) (lf 7852564549) (lf 7852564549)) (node (lf 3178809) (lf 9003056039848619868208) (lf 3178809) (lf 3178809))) (node (node (lf 31338833174537) (lf 109959484866584) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 105561169854516) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080994218401956012) (lf 9002803816279254106120) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3342701)) (node (node (lf 1450157) (lf 1008893184392462366) (lf 1450157) (lf 1450157)) (node (lf 53331750412365) (lf 954865383906115642) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443654372) (lf 1153014971685486612) (lf 16443654372) (lf 16443654372)) (lf 783718705078321192))) (node (node (node (lf 1417349) (lf 113262784872526) (lf 1417349) (lf 1417349)) (node (lf 31339638464533) (lf 7379562412976084877352) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321749) (lf 16107143288) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8560081975002093977638) (lf 3350935) (lf 3350935))) (node (node (lf 794649) (lf 1008901980485435416) (lf 794649) (lf 794649)) (node (lf 1532077) (lf 900814491527741484) (lf 1532077) (lf 1532077)) (node (lf 7047274535) (lf 1062965522482430002) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 1153022668267044920) (lf 3260741) (lf 3260741))) (node (node (lf 101716705222823) (lf 116556286296088) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135164195684672269221896) (lf 1144037459110920244) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773485231) (lf 8707800026287440527368) (lf 140203773485231) (lf 140203773485231)) (lf 3375485)) (node (node (lf 61027123601455) (lf 8264979101420431556638) (lf 61027123601455) (lf 61027123601455)) (node (lf 132506252353737) (lf 7822338327135587500096) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926621122665) (lf 101159230963732) (lf 70926621122665) (lf 70926621122665)) (lf 900827139535339566))))))
set_option maxRecDepth 524288 in
private def p22728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc278853d025e00540dc46778cee358c7b3800903a60bcc5624f539ece00240608d5b021a3d4c5564677824605ec6a48677052a35da7c1c5b3159919de33b812302f6352408380091ef73dec69846778246064c6be817b1a9213fc083814f0182356c36386770d4e35dc0fb8295026d3db619682de9ecf048c0a780090182356c08681bd1f0e12dc27584f109ea35f46bf8d830382354c03881b7037207b41728f831ac635dc08585bd1eda35ac0bd8d4909fe0a547b34f6d8182356c7c384f11afe07046a984b7037a043403881b91aee3e0c6b182e509ea360c2758d7d0246053c00486031f120cbc1478f6c9f13042c2de825d051e35da7c3c1bd1ee13d660538d269e6f104c20a8d791e670d241de836686af0d1c26f841506ad1a3e3bd86c48d031a04347412d821a13ac096475f89e21d3e086812c8e9b0d241b346fb809e052233fcd811a4e158e03a8f36834f13d4094c10d025100260f28f7f034e002417281e50ac635ac7c38d630cf2360c1418d308cf304347ac456383ca3dd46c186790ac6358a2fec2e5021a01c40dc456383ca069c00482e50a2e07940d3800905ca0b6c1814517821a158a16bc67f0ebd09663bd86a4834f04246a981d10216358c08482d71aa5049e08681bd024d0026004812383ca3dfa004c1231ac63e2c37d81d30df6069c0c98d7d02f6352427f8f890246358c0a78d530bfa3ccc12c86b10cee1a9c09c80090e9a35fc26a85168e9b07a437dc03f0246358c086812f09ea360c33cc27d1a61153633c86a88a2f3d7429986b704c712cc33f874c834f03046ad810d037a098c0d38d5284c706f40c98d7d02f6352427f8f890246358c0a7810d04c6360401f812f09a613c427b84f51afe35e46c1852f068e16f425987471aee19dc14a86a7026d098e03881bd02f635247c481231ac6053c0868543036e08746938d77008e0a5409a86a50d4e19d433b86fb0e9e1b1c3a38f6f032635f40bd8d4909fe048c6b1814f09a613c427b84f51afe35e46c183470b7a145c25982630baa153400183569f13048c6b180c11f12188c0bd8f8b9f0e35aa7c4c1ed0182356c0868f871ad605ec6a481fb03f23604693854300ea074c0db4f8784ea34c2091c1231a613e0e0e08f6985e6354a7aec53303593d3e2ef8d828a7714e429d847c9e6706f47c345fd9aa606f40a780c11f11050e268802d0286134401685fd01aa0aa2091c1231aa61d660e882d7821a3dc425b84b905e609bc01181b8824b0bcc16b41238182356c0868123024a069e0e08d7f007e3da2092cf5d051a048c0f38d83050635ac0d380c102f6188c0868f71097204947a7826d074a008c04241e7821a13d42e1812f002e09b2091c1a7029e03040de81231f0635ac0bd81931a92188c6be84ff03ce35fc29984d5035a1abc33a874f0eb2145c79985d31ef93d760d3814f01823d740de8f831ad63e260bd81931a92188c6be84ff026e1a9c33b86b11f0f06b47c2c53303d235fa7c1c12305063df66c18f778b86177a7aecf5d1ad60a0c7bb4f5d834e053c0608d5b021a05ec0c98d490c4635f427f81370d4e19dc358803f025e13c46bf8533038206b2060c10d03ba3d746b58d3101820a0c7be40c181823e060bc81dd1eff0434093c03f024d3df66c184f51edd3dee05a825a9ea308047a88d529ef3043400a812e9ea307b410482071ea13dde6c18f7589ea3dc27b9c10d025d03060608d8309ea07747b8c10d1edf00fc0974f6d85aa1b143bd86de8183352406081dd1eba35ac1498d768ea70d2402184f706c519ee1a4804309ee0d9216bc53d037103066a480c1031e35f427f81dd1eba35ac30184d7029e0b5c371867b0ea6145a16bc2d71ad5030669881dd1eba35ac0958d7909be00d420a8f6d1afa180c27f816101821a1e35286750e9e145a060cd6b02c213fc0838d310732001c28b87510cee1a1c79780c09edb07747b5c10d09d604a216bcf2f05ad3da6278812e9ecf04dc12e8f658d4e1df43634f6388760aa27b0c46508453d7e2e1826e9ebb00fc0c58f5b821a049a095c10d008613dc095454789ba00cc09040798a8e01e40dc4f5989ea170c1378017025d3d5e6988d3d04f209fc6b18d6b05e63d5619e83029ea707e40fd8f519a4e360403a8543036d3d3e26984f11afe14cc0d685550d5e1dec3ac456384d209ac00b84b9025d157e23184a2813f157c25b8562813b027400e809e985f3d3c61683e1185d3d3e1f483e3188535462ff8d509ab3011427f81389aa3189c63f4d2589ce177268fcd591a3e35440f98d249a3f07f40f88d1e9ab3356469082031a9d14ae2958a1e8e131da438446239a92356c0f78d528a57269428a8a4c8a5314ac25a852887a705740a88d3e8717124c1f7839f07a50e161c5838508991886311862109a10e6627f813a87270e6421b83929e9b043427b812e8a83150429f847c9e9722bc04688bc9e931cf47a3c7830e3d3d163c1873c875b0e741d64f4389260fcc1b583d69e83187c3234f3f89260fe42504f3d873e0efa79dc61f0b8e09ba79ccd451aae05846ae4f378a8606ea79ac54708f93cce29985529e63095c14c4b97819202f406f4b5188c20af430544278812109c234841a856f2d4415b8b9705662d7a5a8c94f12520abc48c42b785820adc5a84f2f9a6203646b54f2d80e611f2795c1050239) (q (ReplayFast.packedGroup 6 0x740a44f7d801234f40e18d53041a01c40d94f6f865a0c0a3aec00d1ad6002469e827f1a611d16109850903061bea2b1c11304d10b4e0068d6b1e5e0b4a08dc10509b2181408d82d504cf1a6c3be86e084cb12b409e41f58abe1782092c071010903060738328801b049414d8d491aee07d413282e5001a002469e810501820bcc19e8d530402099c2b18d7f1eba1acc3b6869d001234f40828d31006604740ab87451af9158e0048d3d1a62279c0198d83050a1d72133c12503ea0bcc6a9800d067a0bd4132829d001234f46448c8b037a070c6bf8f5513ce3cb40428d311b0601046bc8415001234f41428c891916109407589dd01f22d62092c1f5001234f47b78d7f024a070c7b44125801234f41b382671f0a360c0048d3d024a002469e82671f0a360c27081f5020a04847b486990ef61abc7b78d7f001234f40fa82e5001a044c0828f5d0ac635da7b7cf7d1edd3e1608985c304d9158e10182010ac6349c0278d489efb099c08985c704d93dbe6448c8b1eaa3dba380c7390e013dbe00681e304ce044c1368f67897213142b0426783ea002469e8c891916008c00b8267037a0bcc17a8d53038635fc0428f55876e11f2133c0091a7a34c401981f504ce007c172800d0226041406082f3067a354c6bb85630eba0a146c189e71afe3d74359876d0d3a04740a782dc93cf13b42ef475d801234f408281210d321dec3578f5d035a06ac6bf853500d607846c08d27042e2ab22b1c1ed040235240bf814483eb003419e81f48413139c2ef41f583ea044c0048d3d020a0b7c146829b1aee3524311875d1afa136427f8157023a1a643bd86a5027604dc02381ed040208246938d530ac636023aec00d0e8b066417143b5876a11f2184c6370ad907d6006817d837a3d52059c347082a0d52006cd5b001234f400681511a92053c14d82e0801b356c059800d05ca05f41848d530182002469e81bf03da04140fa8d311b0200cc10f811d1a4e1a64035877b0d5e06aa184c2f3001905f6172829b0226002469e817d061205140a681870a1635f46c084d91ed207d60048d3d020a06fc0fa8535035a1acc3b6869d0eb90c2614d81f38226007c136417d85ca0a6c08984c10b8605346c1804f1a4e3da40048d3d09c204140f981bf00d606ac359876d0d3a046c092c2851a610036059829b0226003409284c102fa0532092c113053609aa006c0b30536044c092817d00190496059829b02261304135400d9ab602cc14d81250226002469e81051916052c0c38d7d09b2279c6a981bf04d609a42dd85c3016e360c6988033050a046434c869b0ef61df435787450d8600346c0821f1aee03c4693806b0d8208e4184830513a1003629a84fd0019279e05989e70536044c13584c5158707540dc49e78536044c0118268824b044c0f68125003a008c0a684c104e104960f68113024a053400f804f04e2349c26281f313cd04960f684bf0a1606ec6c081f51aa502ce6ad8d49016607dc6bb40b39ab6002469e810501661dec34c812501821d761b3811c824b044c0048d3d037a06fc0e28d531afe01c40924623801234f41b3c0331a6102ce6a48d5b06ce02ca2a9c52f0aa50d9e35786a50226002469e8105051a188c09a84ad0a0200140238d811a4e0d9c0d78d530a86087403a82f303750d9e08980091a7a06f40df8d5300e20bcc10e81b2816735246ad8113001234f405982691ece002469e82e5020a0d9c7b446758236155634d877d0d8608e21b3c6af0d4a06b40d584ad000a04e2059c6af1a92356c08980091a7a04140118017005602cc69880330cea2b0c13584b9098a170c6c184e1050a047c34e869f0eda1d9c3ae86891ede3df40dc81d71afe030c0048d3d09c2104c20a8d7906ce0e942aa4f7d801234f408286af0d4a356c6a981ad035e001409a80091a7a00cc082828509c2047c34d877d0d8608e41828d769edf002469e81bd037e06e46a94ac3801234f45618f67837e3da2561c2e5001234f408281ad1ed119d60048d3d0d5e1a946a48d5b020a12b409b8139000a011c693867505ca3da4360c105037e06aa33acd31016e008c6ad811304d6171c2e285c31b0619d43608d7e8ceb14b4299867513cf06ec6a946c1801234f414280091a7a04142968c8b03b2354c0df81ab1aee0c1418b83190d820cfc32280eb13cd1b0607589d483b307640dc46758a6614bc6a9821d1b01188e0048d3d020a0a3414d8d4902a204da0bec01f04d104be2738f768183002469e84d309c23df2004c1e5024604bc0bd8d6b0182356c6bb832f02fa354c0f88f6700122ab4563813f15860a3c6b182fd0a2d00360d7800d096504be091814f1ece05f46a98d490182188c09781931afa13fc7b78f890cea1b046ad82390182356c19a8d768b1b16342ae4f6f82fa354c2998d7f09e204347b7817d1f0a354a7c5c4eb1ee13e2608486a50d5e04e400281ae825f079401f812e9f0703cc169412f8182048c08681a309d604ba7a9c78f0edd17f629a8d8083a707fc11c417d83a604340be84eb1edd05f60be81d30bfa35ac7b38123001203046be81a3027e35dc561828f1ac6079c6c18603159d05f60e98f6702460024060810d1ea635240be8071036e14f42a18f828cef041c148825c8bfb074c7c485430bfa19da7c4c1230326030433b82e51ece002408681d3159a) (ReplayFast.packedGroup 6 0x52c31b81eb0542192456941ab8296013c7ac417d801a358c00481fd1a7904f60018d5b001234f40a8800d1ac635dc14a806b03da041408c86990ef61a943628135000e096a08dc509001a358c0048d3d020a3224645828d053e0a8412d80c10d9635e43b384e301df1a7c09040c189d20e14293406b9aee00346b182e71aa601ac10d811105ca000c6ad81ed001234f40ec81d51afe0714077869b0efa1b0c0608f6f047103066ad80091a7a04440ec8d7f038a001426284b703aa05940608d6b159a0c0c19f85b481df000c6ad80091a7a35dc0068d6305ce354c08882e503b235fc0e28005098a12dc08285470183002469e800d1ac609ec7a7406b9aee00346b182e71aa6044417280031ab607b40048d3d020a352414a815100d6349c10e8d810a0204dc352877b0d3207646bf81c503fd01ae001800d1ac635dc1738d5305ca021c113800f8a86001608880711585000e6bb81ed001a358c0048d3d020a03046c1827b09c216f400282e505ce354c107820d0422349c6a48d81008e0a54280813d0d4a1a9c3bd877d0d321b1c12f80030242047c0a9817d1ad500160068d630182360c2de80091a7a138413d81ed020a046c6a980051a92085410980ef1b02349c03581b10d661db434e86c90e920984001800f024212cc0e184fd1afe3e246be40058236354c0068d630182360c2de80091a7a09ec6bb81ed020a0a5412e86cb0ece1aac35a81ab1a4e085c6c085350a0200120d5c06b008e09940d8411b801a358c0608d830b7a002469e827b1aee07b4082820f041a08446938d491b020a54023850104ba3d9409e40c1801234f408d80c109b235f426e82031afd046e6bb81ed001a358c0048d3d020a14b425680ef1a920a5408d8d810422085c0fa8d531a4e35fc173804700d613b42c8813d0d4e1df435881ab037a157208dc52d0a6a14bc6a98d7f039e13b40e582e50aba090c08d41cb83da002469e810501de3524256800d1ac635dc14a85351aa6083c6938047027a1a9c3be86c70a5e35fc0e784b106560972077c20d042a17f46a940c19aee00346b181cb09f603041468295051e35246b5821502fe360427e8d7d09ce149412182dc818313ec6bb81ed001a358c0048d3d020a03046c08211042a085c6a98d491a4e0b9c27f804700d635f40d884e70b2e1acc3b686a9026a053c29240c1895e13ec6bb81ed001a358c0048d3d020a322c28084fd1a9235f410682130306139c6a98d2705ce01ac0d886b30d621db43be86c90de2097406082731ad6077c16e8f890a4a0a7c6bf85a90386361407780e7067226ba0e5c1e11afe07d40e58d8083eb35dc0f6800d1ac6002469e81050422085410b8d531a92349c1998295008e1acc2a6813c839707846bf8d7703da00346b180091a7a041416a877d0d620ccc6a9820f041a349c6a48047052a04f4354876d0de61d941848d8503ea0b941a081cb06050cae0048f5683eb00346b18d77041a352414a820f1a4e07b464581f50c6a039c1954333820a0b9c0e18f5c85ab35dc0f6876305aa0e62198c4c10bbd0b563b181ed191615b431a81f5868219bc16a84b903e90b562af85e683c335dc0f6800d1ac6002469e810509da0cc46be81e10666354c17383671a9208541098d811a4e01ac0d886b10efa1d8c16a8d7703da168c1ccc56d0c6e36121b3cd77001a358c1988d7d0c4607b40048d3d020a0a540ab81370d4a1dec34c81fd023d0cce6bb81ed001a358c0048d3d020a083c10682110a7a349c6a48d810aba011c14a81570b460e646c286a90c6e1db43b2856c8663167c27681e105ab1574169c4c50bbd080e0f0859f09da157429c809f1912322c7aa4005827a00140d841ff801a358c0048d3d023207f613c8d308237075c181400d9aee00346b5811b1ab60cbc16a875d001234f40b28113020a07f40f682d31aa607646bf84dd038a19d20ecc53d00e207620fec00d1ad6046c6ad832f0eba002469e816503fa354c0df81f1040507f60068d6b0236356c19781fd00e20b543ae800d1ad6002469e811b1ab6059408981b3037a080a0fec2d50236356c08981ff03fa19fa16acf691aee0b4e08d8d5b03e2002469e81bf001a35ac19781650eba080e2aa820284d313b42b04203801a35ac0048d3d0236356c0b281188237046c6bb800d1ad6002469e8f2f1a620cc413f890a81830cb4060411b85fa046a08cc0091a7a04143118118823709a43ae82031aee0b4c6be800d03be35ac0a780091a7a1b8c5628d850666046c5638315047e2ab2134c1df0dc6002408981df040600346bb82d303423df46bf8d77001a35ac6c283330eba080c1698d7d0c0a053c0048d3d09b20d9c34d877d0dc20b54146869f0ece1dac3ae811304d609a425c85bb0b86005c6c18d311e6e176a1b3c0091a7a04141b3811e85a7053c3ae81df001a35ac08980091a7a060c6a482931ea21b7c7c68d8506660b4a7c6c1df0dc5080e6bb8f8d001a35ac0048d3d02da35f40ef8c891916080c6bf859f1f23139429d855c9f1f13142ae4f8d8eba003479788cc9f13167c272850903061492371c34106051b7e08286df0dc61dec3b386a50d3e04dc09a84ab0002047a101c0091a7a1d740ef800d1ad6044c082814f02a6352428487451a4e3df47c48d530a6601ac10181af0d661db434e85478a8e34c27c4c20d0366))) (q (ReplayFast.packedGroup 6 0x41c09b4109821206ba1a3c34706a50d561a38354883b102420e4121820a04821e2c48d0789106e204841a882f102420b448b8916127a31ec48f0c7903a624880e88c7f123c31f463b891e18ea320c48f0c810f2624683c8878712341e143c7891a0f1a08fc105023d1bb637c86ec8da71be436944738e8611ca397c7430e5d1cd63be87348dfb1df437e469b8efa1a6a39cc77d0eb51c3e3b4870e8d771da435d472b8eea1caa39bc7750ee51b3e3ba86ce8e5b1e0c39647338f1e1cca372c78f0dc91af63c786bc8deb1bd43ab47038dea1c0a342c7390d091a263b3868889671d2c25947358e8e12ca239c73708e51cce39984728e5b1cd423944318e5a10c2398c73108611cae39584308e5f1cbc218474989fe04ee083813a8e8b008c137429d8b8602dc14e826c86cf11941b347418bda2d42035c40b00d50d5e01a83568df7043c37d472982263d7a392c4971e811c860898f3a86cb0d241b240b9882202e20a5c10f02950536087814c836704440d944a78926129a251c493094505260878148828f043c0a34145821e0512212c40b08491086205842087470d341d1436186920d821b1c34906c512a624984a8837704440dd41b5822206d20dcc111037106de08881b687ab12541ea43d1892a0f421ebc49507ad0f6624a83d88c97125c3254643892e190a323c4970c8d09be089826e84e3044c138426d822609b2135c11304d5191624b86448c93125c32443f988ce0fe220fc5f5083d076608881d88e3f043c3a24079822201e238cc4671e7d1296249846709491c4e249846707fe128a388c0d301e31264078470d86d20d441bf40ed893203b2383c5bd0c15072e24b81ca8e0b00e402f46f7890618542f586de8de7174c56343f989260fe2378c7890ddf1d0c38846e78d821e220f0c369075a0dfc0f0870c87f30fe425146df88b2196c36f46e3854a18b2370c3ef077d1b7e355862c8dbb1dc430346d98eea1c1a36ac56504451b2e3c7848f0f1a18f2364c619091e0c642f8863c8833102420c46c78926129233ec51515f90e061b483808023004439c867c8013125c00446c582ee350a258c36b09611b063a187248d7f1e3c38946b580aa0164472436788160d9a006c40b00191ace28a845d00b20da41f183808d6339fc0bb8f388d5f1be435f46ab8c160a9615287808d3b1a7430546a9873e11f2152c7830ee10a8e151844b05491a9630b85fd8ba618b22a6c54d0bf91a767a387708a9b12640e5854c8d2f1754305468d88163d8233fc2990ceb0bbc31bc6d70c471e0c373454d8a9a17f64cc80f31195176e2048351082d087630a821c8adb1e3c36a454d8a9a12642b68a67095a10ec2ed8a610cce12922e4c2571dcd15b6532856d0a9a298c52d85ed1196032417e8a5914ba174c18c85270b922d422edc0ff119515fe2bf85808b933d4c36a45bd84ba1dba2dac78f0e5210c22c0c5f50bf213422b6c64d14c615b45308493094a10ec4658a650c9e299c25680f3133115b6531865b14c9157e24b84ad08961912250c49307fe119c25045558df21bda2a6ca5f01fa232a2a3c7950a6b1da438c452d8ba6182a293c5ed056a3cc2075c49901d5110e221844b01d5143e14c850d8eea1b62258c57907a112b624b80ea8847187430d84d0883f103c30d85c88733125c30f864a870b102c211436786b2107a199c4e50ab90cbe205841e86571d0c3a04069892e15ec324406780ce004c03443298afe160426843098c2e18b216ac56f0ae61342150c2b305310a7e24c81ca84cb1be436e42618e7609763c7878c84b7123c2f8830d0c79087624785f1064a18f210dc5f1061a06c210cc36b072d080e3c1878083ff1c8431687750f0907f612b828883eb1c7c0f0c7830e09073e3ba87208397034c07541b1891e1854329811b0c7a06b63c087830f2106ae38f87830d1905f67a28780827b1d0c34b411d8e821d0c3bb411b8ca6046630a862c81df124c2af40c1806e0472035c465084100361ac84208017143c286844c8013187c2fd8644800700346b180091a7a04146448c8b0006356c035800b037a06fc0e28d531afe044429e81d905ee3d54698803304f202d406080ef023e1a643bd86c504c216f41348d8281df322c64480031ab6002469e800b038a35fc0df8d53037a044429e81d905ee3d5426985608183000c6ad80091a7a002c0e28d7f02d235f40de8c8b191206fc6a981110a7a076417b8f5509ca1582005c06b0006356c0f6800d1ac6002469e810502fa04f46a480c11afa05a408c86990ef61abc362811b04c2002c36080ee823705f40018d5b001234f40608d7d02d2046434d877d0d861a643bd87610d8a1abc09e8d4900d635dc0f6800d1ac6041425884af035a354c10d8d810ada08e41868f7a81df354c10c8f58818305f403580031ab635dc0f6800d1ac6002469e80c11ad60a3c0b2832f02321a6434d877b0efa1bbc3708f83065103060068d630236360c2de80091a7a13840be813d1a92061c284810f00d6000c6ad81ab030e14240068d63001234f40828c8919160a3414f82a104ba03043658d790ece00dc077411b82fa04f46a481870a1201ac0068d63001234f46448c8b09ce14940d882dd053e0a840608d79006e046c05a8d30836305f409e8d49021e000c6ad8d7719160cfc6c280a71a4e087c0278d810b6a) (q (ReplayFast.packedGroup 6 0x11cc3bf81fd050e0a5c14c80e90c6202fc05d85ef0be601b402384dd002122ce16d88b313a227ca287c64d1722143a459c2db13a222cc4f682db1ea1274619f8d8091670bf416d88b313a203cc48348f9890a0d4457748b385b6178445988f901e624aa47cc2db11f203cc48f48f9890e175422a82db01e623e4124892691f30b6c47c830111bd23e6156833f094e1b1c21c8ba50c9e27a449689271daa19242bd831b11f12e961ed86a517ba3c643bf842d1e920c6c07386bf0c9223e46db8565079a15ec1e48ba493d3193c49689270c9215ec11788f89167175415689f513d222cc30b80bd067a0c047d48dee9e9f3d3c5d44fa781ee24da7b4c5ed055a3e9c787865b1ed20ab42f685d1090e106c39386d31e1e196c0fe8f7a9f4f3ed45be8be70baa3e9a7dacfb501ee246a7dac47f0196175420d871d0ada03dc49f8fb3862e149a7d8ca4113ba28ec4fe8faf8cb6120c5ee4fad8bda121c2e88f0f0836196c39389ff13be1b4c0fe4fab88e61e227d4c28b13593e9e12b83171de53e964f080f3122d3e8e1738eba9f430c540d48eae9787106c5e182889f3f2f6412b8ba89f3b153c3174f99978607f25facb7b03fa2f925eec5d317b91de62e985d116dd18363068bf50caa2f9a383ca05127e03dc5f3460d8c9e196c5f444f586321c1a213c4f51ee510764c580f314950dd622c8f9886e310241b8871d0e4e3d1c2da86810ee2037c1ba860c86e717c449443718812109c20e837301be1a2c34085b50ef20dc21b9c37306f216d43b7860c84c309842454f9b819603244624f9988aa11844bd4507890a106a282c5070a0a11327cbc9d901e6243a7cac90d01e6275a7c9c98501e629127c6c0f314591c3e24283af0e1e106a4f9c9f301e624a27c4c9bd01ee23c25d8cbb104ae2f827c1c0ff12393df607f89188d971b2c24541e989e207a27bdc9ff01e624e20f4c1e91ee53dbe4ef8f6981e624527b2c0c90a4d3d8607989129ebf175424286f288330d4420c4f5d8dce04627acca3d01e625f279bcf3713013d5e2438489188d3d4e5d6897e9ea303cc491470793ba290c2e986150e0e18f27a7c92301ee27b208ec11d09153d362ea891a9e9317ac2f6892c9e8b3d1446280fb130d3d1607f80f3148d3d0648d80f313c9360e6c189188517174c22a848708361c9c0e786d30f0a0a2c0e286309e7f262479ec0f314913cee0798a4e9e730fdc2534f3781e62902798c99301e6294a5d6c0f3147d2e465d684870bb2296438e81cf04ba1e141848bf3172208745014f2f867e1b1a132c2650f2d2ebe5d78b749e1f11545e7c5d1090e1bca5e1c6c10da12e9e1fe84a6973b0c64293470d88ae193452c87230e4e1c2436986810e1a127c0fe8bf30ca22fac5f284a100ae2f3a386c4570c9a2f0c3288bbb176a12842538b9d07b60ff41fb805717421c345d34d858baa174c4c04d759aea066c7874d8381e6278a6c0ca610d8d35fe3a085bd0d9131be19f8efb1e320b9c0028eba978324ac4c98997127e17b422a85d51afd143e5e08c850a1e2fc25eec6ab0d492eb65ee8bad18de143e36483190192095c2f8850e97bf362c0558ee4975f26045d78c7118da2f7c06485ed0d920c6412b850f8a1e1e4a6bfc7070d910d761ae806a9a9335241c746cb8d961cea6bcc5d10c1535de04a83d89ad716942544d638c320c7431e41b780e206da1eac3f107a9356602687049aa7008c00b80849a9300f43a64d3d869a11f2471c5d311c52c763288b1c9a6315ec392437186e21832645c369011a0f22644c57907a12e5e21b83d096a315e43244afd8bb20c2257dc4230c852be611f813f033d2bde29b84d095eb108c32247038e061a8a579c64d0d8d2bc60428ad31e592bbe20b870f07610eb624283ad0e1e105a576c6170e652bae39587928f170bbc376878a95a717042ef4ac7856a182a562c36b07a12b0e0208360955b0da43a14a6787e23cf2532c4f70e992976026819e935f111c1ec48e38592182a379c69d083514c647180ff01e62bcc4d7853107b6298a298c8e301fe2bcc298844f08be128c57583ff15e914c647180f3135e03fc5798af915ea1c4c5758af70a622bc4077846307fa0fdc36386f315da2bbc326866306d20e7457d85eb158e0b24305876f0d7e29741e2453191c6015c07f8af315ee03cc4d784870ba214c4531c4a314c310ec0754a5f80820d8a52ec08701d90f0e1e185470c75296e03780848a630ff41fb8aed15de0d441b4875b082d0046298801094b3121c05e85d908351d862fd864a88b7116c05e8760933310bc30548cb9e5a02123c7c46309511e3630a85eb0c751e0e0fa84168f0300e4042801d00c10f3e2a083cf07451df6276855c8ef73d2420b47758a8e0f0a387c70f0e451dce2b685268ec311fc2ea87608edb0f242a3863e8ed7033401647698bd6185431e4767887603c23b2c4f306c5179e1cf83d08bc3179c25c85e08ec717b422b84090ba2121c3a0876f0ee216d47a38373082d1d862458f4908351d7606680b88eb707d41bf44b38b6a1c72008c01109651d5e30c863c8e9717ec322474789d20d8a3a1c39d07851be609f82a28dbf00f4210455389061b7a258c03f1e99127e22b8b9687a70fd425840c189c603021a9c4d50aa5097e0ad83d2835f058c6ac4135820e04d2085c10b04bd04e60838138826f) (ReplayFast.packedGroup 6 0x241c48d837508fe17b432d85d10c161dbc3bb825d0656122c48b82490d9e199448e83478d920bf4484428b87b60f7c1f38911121a15e429085b6850f186436540bb887611241ca4087838a38aa008c28b010e0d1c008806d06ea0b6c15682fd0176193423f85d506e217b4305877104060a1c49f893b0cca04644a0428788fe19342f68bdd050e19944c743718c9a247c49586cd17b9033607d88b481770bf404383470022175416d85e10da2195432d898f132e24ac49f85ef0db603347798371118e09ac36b80e10b8a188c05d46db862a0c5c48288c70da703ac22580688da30b6c043801100da0dd41a382fd0bc2175478c86d10bd217b47a48649123e191429f861b04d600147d18efa8da311fc2ea82ad0c161ddc195848b067a1b3e0588ee48d9b3d2433289268d0b195432d8996850f3d2414346758d9209945ce455f8bda2f721a3c087068e120c008865b00da0dd416d82ad05fa157c7a785ed17ba3e9c7d8455f85fa178400883470ba6021c32d833f1c2a0ab437b82db0bfe158c77d8279176239d42af81910c3a362c63780d7126d0d1e04380ff13010046008828b12fd004617e8010851703fc0434011810e0b6c14585e101fe17641568929068e00422f9c65113290d1e49e892904ae03ac066844b06320c544ca8903067e01a44c6428b810e03fc4c9408780da0b6c04382ad176a261c6308457017a31e42ec8a590e4e1b4c17e8bf4810f01b416d80870516178417e8c630ba60cfc7cf8bd9175203340758319062a112c6328b3700d2317a145c06d010e25ec0798a3a85131c0c1a340878be6021c03682db05160a2417e8be6851317842ea8087017a0b6c03685f305160dd41568a590e4e1b4c144825505fa27fc7b48b8c8c6f03cc4dc428b8bc202f41ba82e50baa0ab419e8def1c160a2c18b8fad14910a2e5db83010c2e0a2a2f9c087017a175403682db055a17cc2f08bb705fa2e3430b833d060237bc145c28b15b917ce2f98087017a01b42f0833d0baa0ab46f7833f1c2a0bf45f3860d0602157c5718613051517ce04380bd0baa0b6c17282570bc237ec2b180b701d511ce4c4829981c2185c14c408780da175417e893905b6249404380ed11820c5c09e8089014e23fc11f85e11da9021e2f082db0baa0bf403689251272021c09e88c106ea17b4075844b0be60ab40668319062a262c47f8989090e2f743268069130903360758ef3019a158a09ec317019611cc07086db027a03a22ffc0cd01d517ce4928257127117be4958257127d15b634287548a4f187c2af450f879a100a1e3c39d078d13d632a88c8896711ec323446981a21daa1b8c4b3127d0a6612b83170cea11ca14bc45508ba256210ec6670d8e07f621d84ac839f15ec2d840bf8b62152c3174095812a03b2036c2ad13a222cc03685ed017e11540fe81cf052e2744459806d017e07f40e7821d0bc212941d28ac31f2a11541a882990ba2279448d83171e2638242ff80d71ae90a661a884a707b60eb4788831713c23ce44ed421d83fa11542f689d1055a087414bc64d0cce19a47a085d10c161dbc12e86c9170908764e8821d01e6243c5d38916843b27645d389e0839f0b6c459806d017e07f422a85ed13a20ab42ea8257039e02f406485e119420a241b886cd0da215b4360852714b20cfc18b84a51445073e2ea81fd08aa17b44e882fd055a0a5c36384390532121410e8351082e1c747a381cf0ada1b943b887850c1611a4259c8c708e7032c7d9446984ae185c32786310602153c45688f501c20c5c05d42998d8e10e4253825708aa10242f689d1055a0a64234847317ba193c25988bb12da032c0708317017618dc29344b38d8e10e42538ba707de230c4b989910922032c070831706d202ec376873088e717b4463896b092211ca234c455081217b42348487118e25ac239c0cb062e0fbc29389770db60da439742978c9a199c14b848717810a662528955174e256a10ec5d50bda0bf42428297094a257c10e854f0602239214bc4550c9a199c143cbdd1781087612b895f1172185c07083170f1618c20fec9d105fa0ab42f081fd13a603cc48441fd88aa10242f685d5050e0a5c45a849101960a64305876f0ee209742da8f47043a250433384a7094a24c40fe836907de24d214cc5d508aa102432684a5127624c479c8ba7126a07f41b484b2852f175422a85ed017a03246508f0f06e2193425280f313f50a1e50280f3127d07f62438a59082e24c41a88932817f01b445989d105fa0b6c15680bf13ba27f445f825703fa12943638a1b0872015c1438a430bc229042e983010c8a186c1358a3d1aca2e9c3c0428793a202fc45f82fd116601b406489fd13ba2e7428687930d92193c52041fd917e11844fe85ed0c9a199c5d784f5148502fe19f8f6105fa02fc0798936817f22cc065806d0bda0ab412b80e1062e0a6436d813d01d203cc045896f1e7225f205dc2ef0c261912036c9d11ea60b6c459806d13a2360a036c9d105fa0ab42f0801108ae01b405d85d91e6102ee3638439055a0bf44e88011017a385405d86451c16192430d861d04d6001419e8dfb1bba37bc12b829503e2280c6e68b2b01ce087c6c640bb802202f43868f3080db199c287401188123e6c3db87b3127a23144c9825701c20c5c24884870bb2185c17786e90dd61b94367850d027a)))) (q (q (ReplayFast.packedGroup 6 0x1d4c21241a38a26068a704ce09057a0b245a74e09922e0ad44934df381f63e4a6e6c013002a025a10cc46707e608626c6c54f17d935d628e851f084535964a180f3140d35662f685eb1735353e6a785d30ba22d626a7cb610baa304a6a2ca151a6f03cc4a84d07929a33d60798a108da31b44679ccf3038a06fc75b4cf39dc2070c7494ccf9e1a381c20a8f008f07040c51d469788aa1a5a308c7910c460bba304c409090a1cb21bec78306f910a630484290c2106c62f584890ba606c2576c0e115d90f3e22e848506a217541e74ccb861617ac24285d10361332624483510d3932ee23080bd1ebd329e07c88c6994310dc2514c8b81f222b220cc485083131f607c81031181127e159849e88e311fc23842ed8c2a0bb252cc1811ab1063601d818c852f118414b43d388ae2962082c49707a5030608280c098df118c2104c658bd618f234ec5d1079f1a7420b407780ee0f3a355c5eb0d5604625dbc349099612ec5db488b9116197c32d88609117219433088a490eb1fe4450481d90ea20742e8882890eb17542e9888a83ff17640ff841a8ff321d42a787f897eb132c25d85e48dc30d241a686e097cf03cc3d84bd988c60cba5e0c349099612ec2318bb78bbe0cba5dac62508f9156e25d84c70aba020c2ad486f86e238141398dc887f703ec07987ac84bf0fec437825f1c3e059c6a54bb1911a3a9c0e28e8e911b06fc0e18ecc90ef0d341a58c8890df0fec6ae8e3d02aa39fa319c18f1ed518ae429835110ad14fe43b886f06a22232238c45109150bb6329825a85d70bb423882ea8a07140c29f84d088d718ac2358632970f022c0448ab493a3125c24989d1170e2aa432d8a9e975f004c00e8084975301042778f328aef03cc4a545718aee15c42684ba595122a142e88a8a973b03fc4614b91984e15ac6044b8981ee233a5c3c49709262aae4e88aaa966f31cc63f8651190115262a484d0965b32bc67a81c3199d06be08381ae965704044554aef95de2cac65d815319952cae0b0816d194d2bbe6648d0702ae32da502c0710365280e284814a93fb01ec0164533941a0d4450341098a6604224e7cb3d139e03dc48249fb983603ec50a49f381162cb24f6c64f167527a6026814893a714240a449d193a219443278a9a93a32a9c32a8a9c934b2a6c3288aa892f701142804955808a04ea49ac6610cba31f248fc37b0a3123e627e85188a03140409c48b38caa31d2356c5190dea1ab23bac775134603fc455477581f603cc469476f8ede341c6768169196d1dbe3b78cf302da32ba3b7c16502e632ea31fc56b0c7d1da63b48e011caa09e4774476b84fe09d471a47698ed237dc13f8e488ed309cc13a8dc48eaf1d5c13f82751c951d5e72c82791dd91d567078e6b04fe3c1239fc64f0ed10e361c684e9007a0d9239dc45311f11cc63988e571c3e057c69f47318e62054c0b58d4a8e6335b40aa8e8683df0444087811303de3a6473b81f71d190fee1fd816902ba05d469b43fb87f605bc0ab8d4487f70fec69c467d8a9a19f458b472f91aa03dc4d240cd9ef603fc066470d80220b82381c0bf05c11bae75e8ec705ce3a3a1e3c1a9078d1b467188e7103823902307c27b1c2917e610885f8823b04743074693964206a45aa45f98a8606d2223c1c11c2d0fee0b18e18878f08ac712418d831a3d6a1b9cec51c9e071477c41f183e20dcc76081bf1c950dce0e081c31c6907c674e8e8d038a389a0f7c1ef03e2080473d41ef9d7e07bc741437186e20dcc72682831b790dce140827f1bf50dc67778df3050a39121a3c4630d8d0a2e31a8f4906e502fe19f86930dd622c405f891d0da20dc448d84831232196c16d89070bda11643cf879d00220ab448b82490ade147c145848b0e761cfc35f87370c16172c2fc85b10b7215942bc857b122223dc1a3890f07f6322c4864347811a0f1a145c447051502fe37589170dd60b6c48389190bda1b441b8891b0cb618541a3873b04ba18f419188f7047e0ab422c873f0e6e183c289863b0aca1cf41018483017d0d1e375891b0c2a1b441b884831232196c16d89070bda1164156848b122e0f6c12483470f221e4c10187370c5e183c2a585130b711bb65c38651171117e627786ec8adf15bc32386490bf2108a2b7c56f0ae6160457a46ed895a10ec19746eb8da203fc1b846e58bd61d5a36dc48109151b5e25e84cd0bbd154e25d84cb0bbd024e30b85528123024c048802c8d2b130c263858685170a2c48744478f3a1e7c22383e51221111e1f884468d271b4407d837088df1a5429a86930922022c1b4872b08de0f12368c01108c61b1c334891713a203cc4f046cf8b86279a2e2c26b0b8e171432246cd8bbe13cc210400d88ca0032320c041084115fe2b58369073a1dd432044499a9e035c6e74431878a14d421843758b0219221b8c9150022208440f857f03d303ac2ff843b01a203b4210806f008200b2036c03f03d10046036801106e20dd4224857f81e6277a224c01100da0dd41b88b7b16de0b6c5a68b7d08922dfc24385d10afe12b4068844b01da19343248b790bdf15e42bd85b780de026a2bfc4ad08961d043b882030c5a184c322866516f1112624385d10c9e1d043b882030231111e2bc839f0b6e0f4428e851f088e2bea1efc6450afe191a1bac0ff06e31784008806d05b60ab448c89151226) (q (ReplayFast.packedGroup 6 0x3a2e16182cf121d1a9624186a49a7b103469e41198906046237fc6890dfd14b6161852c871f11941c745218a420e3a1eac39f07a91aa624a86a88ea3019c294825e8dfb1bf43a8420b8636082a5a8c5fb16a1082e11781a9041532261cf83f1191135f66be8e6702aa3a2a178c2f10f21067609f819c85e3188c1784a6f94de233c163890a94df0b241688a6e9e630b0c16682cf11993cbe0ad897a9e4f05f4602437f86d20f741bf46098ba6182216ac5fb05aa0e6278ac4bf0ab907fe24381fe9d3b16a43394e0f809200b26bcc4551af1332622e8cc89a930ee45614c918ba20c221afc35f0849318e1fe84a288e70d442398aad87ba2ab2616c13f0bf60aa2548cc2d0a2a2a424ccc3ef1942179a3bcc3ef09451c560c881228c7b020c18145db88fa15041d143a788560e9a2bfc2b905860b3c48344739d3a11ca2bbc35108e711542428416869f0d3c3bc8b7c886317ec1cc43c589123e721a7c7790baa318a0bec17d069e15da1d8c5fb1e210d3e07c834e874f1cdc4cc434f81e6253438980f312a20f141d3892f05fe03cc4a183e90a62153c1a78e9912910d3e698895312860fa4298854f0c2a242c2e983b1069e31ba1e2c0f312860fa422e83a7125e124407288fb01120f144a986631e1e00244a3809d12420e741b48c910bda032c21843c581e6250c1f4845d091217ac30a83270afe18f44a3879107ee3d1c07785db12910e9e38980f312860fa423989530cc63c3c4a3839d01160da41e28715074e0d1c4a4447381e611cc4854d318cc634c2681cd031c1e2e0a5bbc5d316ed1d9616482bd1695190623186410ec90fce24486aa86d70fcc1b584671a920862789c5fb00d13c4633180689e1f198c79c45db8ba2176a396c5fb0c851a46396869083ff02f40ff4f058bda0ae4305452389ca148a722c4891c893c062e8862c80e711f403983a29d3b14d43914331896a0cc22bbc17d0aee039407a8c7c9a07383c2ea8c68976b132c263834d17693296282852296ef17445bb46f388aa1bca532c0130109025e0378096874f12440708617074d025e02480968ea7331465282791a0505f60be8e9d1e021d4a021c04314c93c06079898f130219a43898f3908aa1214253895f12ee0f6c1a8839d01160da41e287151e8e3d3420b4ef384623482774c46307093a9e25b84b90c49017652e805d03493a760be8753068e19a474e405195a611f2005c145028e0144005476588c60e143b28c6e9d3b03cc4c74db581e623ca3a9c17d0ea534ce23080c701bd2fa603c847c81cf3c540738db497730c0404f4a3b94760c7c18b8bb894772fa41928b8c8e8f34cc51d4387870e1d1a584c54f161136262a78b18959b10e421d82a685a712dc16945c18b82189425b8ad28e87012402f467d9c22035c6c4417d9d4e05f474e8acd0e8619f2713c6670e9519f600883a506023cbc19f8e0f013e119c79485290a9e19f47934acd9d4e05f474e82fd0e860e941808e0f013e2b343338f291c2a3c342a780d911dd2b361d2809f1c1e12247138acd1d9b384406c8f08958f17b45634d3381b203746994ec181e623ba067c2a30552033c1374ea78bc23a760be83470cce0bf474e43b189120ec4378862897df185c30a8bee9d3b1d0c24480f31c4f24ec48b8e2713212b362a78acd163211cc5724e778eae380c6e38d6f84e637e20bec0e502f9346e2fd86489a2310d423e4aed827e0882277c4ed09de109251dce0301ae35ba51acd8b01ae38524b8ce0701ae35ca3a1c0e502fa19a41a385e10e263ce417e84a707b625c41808743067a004477280670156362a4b8c5d30ba23d823a1c5e1052e122468d8e151e1a03643a1877f0f121bbc3608971073a28745d588e0943b1244576497192de176c4ab453d8a7a06d2492c2c917b91d4e07989888e871d0c4848e4511b91d0e2e986a51c2e238235fc665068911ce2448e26885b10b418f8327165110b65f4831b167d05f60be842d08e6230417e8a4913fe0af423085ed09122f744ef4473885a05f417e84728bef1a343a945e989da1772239c0f3127211cc48a442d82fa1b6c49289ef118210b417e89fe885b29244ef82c908c212242e986a517ba1aac3bf87890bd210b452586bf0d8219941e98649147615942bc85f7146a28741ee8742924b05f407989251312122424886db122a3a744c586650bf639dc324864500d224e42bc861311fe0384352897106361dfc1ce8d110e653a7648a84891c4e0bf449c4cbb859232ea366c6cd070917de232868d00d60d6c5db85f69d33174439d4e8d834a00e452eca5d034905f607d80ff118e22c422c85d309020bf41f588b5091605f418445f78bee177a73dcd851235389e2e98e270611141e05e85d50a0d17de2fb84cd0982199457a4e778cca0022722c6171f3937ce21c8f6294bb297403046e5863e1b925d5c54f075d1b2e30c83eb0d951b6e36d8b9c958f17ac5df46db8db626145638c5f111e22440f44ac7853e2ecc2f682bd19762de236dc6db158e03fc4c74ac78ba61dee07f89168eef07a45d546db853e382422c87770bda1b6a3bbc0ff124d1b6e305877706560fac36d46098bda2b1a1d3c2031e8e122422a85d1082e0e9c30443e787ce0d443bd848a973b37cc522cb9d1489389e3bf831f04ba1cfa70bc54f08d5383e2e885d316e10e9e1d386288ea7) (ReplayFast.packedGroup 6 0x22b2005c00b172a002c58941ab8bea09aa005c1ab17561ab4298874d177e092458c864d0c6e03cc4dc81fd15c6153446d8497159612b414f844115ba002c2e283c08c6f149c31b4bbf8d5a14c45ddc0f50c9a0d122b9cd1b0ae62bd25d5c0ff03552d462ec80bd07a60acc7cc4b1d9d0e05a473e4b1981ea2c6432f865b0a621afc58b4b19961e03d435685310d7f090c35f4ac5811a26d24e0c35103c10f0609983c08e9b2c5c32d8b0e8783095c18a8e8284630fd456241ab91da23cc32d88f08197237c06588ac81eb06ac07a82e083571d342988b1d093606ac46d823107822eea35ac21d17550f063a68531163a126c0d588db04620f0414f8f888783193c1e08b19043a03cc4dd43c18c9e385c14f8bbe846323c4479864f11de385c47a41ab963a1d3429880f50a9a19340f681ab11e223cc32788ef11ea087468d88ad0af2128404e8b8700ce0cf435a8ef283572eec118829f01e619344df89b50c9e26ec5a889c081bf06ac06f4231963a1d34298829f011a0f040f680f50a9a193404e80f31376015411884a100ce0cf46904f8981e626fa5dfc0f313812ef64e0864f137d2eee079829f13792eae07989bc963b2eac58e8bb391da03cc14f89b897572c4c479829f17551d3607a832d05c503d63a682db0a6203d414f8bb281eb1d3416d853101ea03f447840f58cba03d44794bb3937a19744df474d8e9a19341a3870c8e9b2ecc58887f70fea2c4c32e8531002207a45d98b111626197429882db017e0bf43a64bb3963a2e525d5c0f7137d2e5607f88f2963b196c07f88f0962b2c745ca8b150c9e2c4a5cac65b0caa2c7a58ecb11163a2c6a3a6c74d1f122c423a6c74d15ba26e4571829916251d3632d89bf01ee23ca356c65f0cba2c42343c34700210e1e1dc8386842b346c2fd8215019d0ed602083b51195136e0b184ff06f2136c35681ae816700d405940c5882a03121b1c04106c61a343a6456d89fe1a1a28dc51b0ada016a37fc2d30ac1031637f80c4971f171c1374b7581fa25b25a7c03900c12b1e07e8914889b11a422643c986d20f8c1e4476d8ad61db24f8c39d175526be23f848316e9249e0248704896712cc4d7483990722e5407e892690731ddc4f880f3124d20de7a986670e1a0d123bbc9270eee03fc5d94777907220dc17e8b8f124e2eec230821d158e2efc5de8b4f1c12193c5ee84870eed3e6e089810f0545387632a8a989afb3e6c70e81631af93e6e08a816f1af91a1e343813886b30d641df4e178cca3c4a6a7cc1f0cb63082379c5d505921bca3b9ca3f1a9d19fe4eb835113b910ae207826e874f385c3788baa85df185c2e982c304ae17b4177846d0bfa2f743bf842b0ee50bbe2f682ef0cfe0e9c3744f15947e278a6a7cd4f13c9209640e8824947f3c5452985d9147d3c562e985d51481353e2e889dc98cf12d478a48899a9e309460885d916bd209644488250bb2229255ec5d10ba6277255cc0f913c526ae6818c7f1702176463346978bd61a5a46dcab90eb7236c55e80fd01e614c43ad89aa9407061c5014355805e135c1bc841506aa1bf428d4f3f83b6063277fc2f304dd2bee3348ba68c23095c30886c895532aa477f833d1dad2aa619f83411d8d2a5e2f68f508f17185c3c5862c9527187c1814a5f89de10941c283bd08ca297a2a4c40d081e11dc23c85488a0b14a4273829d0b86149428284650bc5222e4458a8f90b6226432e8894823b198408e4a47948e29243278a4a9317262c4c4864f130d1076547841d0c9e3cfa547c0fb09eb03fc27a4a7b803a005402f4a7789c20a14019811e934f136408f472b82a6047a2c0c5790b022bea24fc8d71f362a6c07e8a89093e2a4c550868b8cd23ce224fc49f1f3a2a3a24fc8d701fa2a247cd8a9b01e6269c10e8aa9053e29dc2f880c9091e117c02b83691f3e16d4395868b0f2629ec54b849f14e529ee46b80fd151203cc4d3829f14ee3e6c54d821d15520bf41a38a7b0c9a1b227cfc8d701fa2a247cd8a9b08122a5c1a3866915413e767cd8a9b0e262a827cdc0ff11ad0ebe38583ae991703f46454e819d0209fc13c8ef09d03381c1398dfc98fb05540b38e80929731f445b80fb12953e56013801b01093dee00f802301351a46070861701d20e743484aa39542196c5514a5594aa1944529411d88b2047263bc65b0c9e31da5a9c5eb0bda2d4a7b4c789065611c2096c03b02593d8e03a81b29583195432d8b8a9577170c13540e981c2032c18b80e889ab135427f891e8eb708745608abb0cd22e9c3ad4f618a8a06e27afc4991a793d4e333834683f3011c0fc81389e9f38dc72b815d1c3538566df827d1cb92afe196857f056d2ade2a281b4956b3854786827f1ce91796205840f0bc91c0e38182de9567005c00a82f303a206e4558c4c504dd1d6e559875b156e0d1c3348aaf81fa14c23adcabf08c2174455785310cd2128479c84a715622ad41ed83510aee015c1b4875a955f2afc32785d108aa03e44d5829f1e9e2aba7a8c4591f5d3d3e78285bd8b7a0bb27a4c0d5054d32167a4865f1909082e044820a8e1b1c3416f441988a610623b1c0c90ec511be1f1846e95eb17ec57a41e187ba07824d7c9af0c913216612865919090d7e213835f1ee518be30a862e9e9b1044207826c9e93309c3288c249e672644328898e8ecb1d9448582b51241))) (q (ReplayFast.packedGroup 6 0x177440e8f0c8a43197432b88a889870b3c15c87a088b703ac08d444388860bf401580ff0f45110e08184528733110c1cc411b80d2046c0a587d107ca154c3e887db0cb61e641a484250f9a116c3e0411b8fb62f0403484c30f8e00ac3e187cd0ba2121c32e81950c3e1f742f585211af21dc4101811a8a430b0c3e044c380560bf43e14429890e10a2113c099044d0b9640083510ffd02ee30f84971a7901a6015884d05fa1ee407e8860805700ac034889501fe1ee2034c02b0f7200ac05d85f080bf1744442402b80d20b94206852100be124c5da82e50cd21b1c21c8f110876129c265802b09860084324859b106e0d14343826f02920aaa02fc3fb00bd14865f3805e8137221c2e888a080bf026c02f80690fb61e6407f87d115f61f2c3cc83490036132c25d802107222f043e480610f9a17741a880570ba235ea138c0ff0fa1026e02f8069004e00841388243013603b2138c49905ca10345da829f095a199421d8345176e1c3205dc06909320b94049c40d0125017e03482e5081a017c24987d3012708745da405f8fa601a414f8a61176e017c00884cb09761774172802b04e2006c1808f73104a06ec40a88210f3e20a42f682bd0125017e0348521095a112c14f805f0c921a5406582e10689017e25d84c30a4a01a4290855b095a0d2400d80210c9a017c05d8405065630bc3028f23060221d2302c6db15211806041855c8b6f3874552452189320b942c7438f871e32421ffc5d10b0d0e461a4801b06960084233852107fe0e421c7c2a51af101a6034838f01fa1ec2034c38f0296009c01085b70c0201a404c8663099612ec5e085dd01fa1ef43dc87ab0f3219742e8808b1b6d01a63318027004201a2300c4cb05ca131c3128f5f01fa03e43cc45f181e61f5a2dbc38f02060e3c2dac0fd0f590e4602f8390871f0e3c42e45878c5a080c36e438f85ca0e3c2c384930b1f10345da458788a6216a290c349069614821c7c453071e216a290c46707fe14821c7c6630f4e009c01080f30f8e01a63638439087601a41c7448b843e026a229c0ff0f4d114614f877687cf11441f3437181fe1ef20ddc1bb06e209dc13d8e1487571224204835108a62874385871d0756189c20b44298bb2086a209c56b011a34aa1c7c09b01e10cae1a4834d077d08ee30f8195892634f20a5c14b10aa03f43d4414b85fa206c421814b10f2132c25d81951062177c43f834917b221ec22c88810ba6196c35284830f121e14195873709160f6c11d838f05921ea21c7c87f0cb61bdc78688830cca21f211dc87f06920d2c15682db08521fac2898515071e21aa0cac55310fe0ad42f6834917b221ec7a88880829700ac265826f108621fc00d84c30976008420985d517ea065441882b504ae3bbc00887eb02961d3c7428e4d0266054408b88031d8608ec3f941bb86e221bc13a82791cb90656421802b099609bc440861708262fd443f85d508aa131c01387a9017a07fc6fd864f1c1621f444182e71c2e06ec6ee412d832a04b22c1c583190a31ea2c1c9351852196c60e41db83b6069a2a6c2130df514d626b8379016512462418f6915f90ebe246839d0e660eba20cc36915d5037e22980df083111ce0378a650b6d11be23786550cb62d22237cb470ca22d121bec7571c0503d618c85f101ea1b2215dc7950a6a2ab2150c23f068909960a98eca82832c5c0be8b0081cf11f41d988ca819303245708db501cd032647980c91f1103d613280f481932b444798aaf172a2c4c58d88f30192002c10e8b1f0cea0bf457440f58192095c15040e9820614c2073c29f137d032e10b80ec8017039c00580cb11ea193c47940cb81e6039c00580cb1779039e24880cb94c20502005c00b0a6203f4005853111e21974479400b86fa039c005821d0936193425085830a9a032c2bd88db013a03a42c3858306fa032c2bd800b043a039c32684a10a9a126c46d809d01d22e1c2b280f507c6368c07983fd0b1e0d1c47584731b4903a600580f5136a22b41f1808d00ae368c69183fd0f01032e2c1854d05760df4005821d0c9a346c06589bf136a26b4456848d06d217b4064845d001619341a38afb136e26cc20485d10b6a1c742bb40cb8c9a346c39282bb0b06153422e800b043a161c04580f311be238406585ed08de03a22c3c0f311d1160e3a6837c8a9b002c10e864d06fa12844d880f311c9124635689bc86fb002c10e8ec11375039e07382bb80161ad4478414195e6002a073c00b0c9a1b1c07384910576002c07a8439087623bc15e82d1107215347138c2d055218740a0858681cf1244005821d057626ec30086050c9a0d1c5dd80f50b060df441c85fb0d8e129c126843b079a0aa40c185e101cd0df615d837c89230aec3268d1b10720df615e88ee85772eec005864d049215341a384a115f61244302860105761a4468d8f0f15c22b6c56a8ad706fa2b62348cbbb001619342cd84a68923002c57d864d0942126c12188db0492153410e89bd15fe2c0c02c808907d212442cd8579013a019c6934491801619341a38b0b081208744de849116362bec7ab8b030e4a346c7878ae715be1a44582474d9e1e002a1bec48906f911ce47988f111ca239c474862708e51ab607988f086fb114c1a883dd06d20df231bc20f1ec50f0679a82fa8017002c58a42a784de0a9a0fec0fb01fe) (q (ReplayFast.packedGroup 6 0x25c0de800119a611e42058ce1030606246638ce7030e14240278a030292169c54a81ed0ec22a645528aa108fe335411c86390239030604b81bd0181074e0b380310216028c64686a30dea136447c8ce10916331c0d7c4ff0a3105a60b481af190d03061d283b90182335a0d7c0ab19990626018816702161a6c3618097037a074c66a418383f63cba0b4cc870002334c0b481890306053c0cc817f19b6331c27f803102161a8c37a84d9022a14620c4c43306861b1a0b4c0310312337426e81af19b605bc08586a305ae1bd40b485990b5a338466c84fd123d05a60d78cdb0312337404b81bd081610cc67384a90b3633841a9862702d106be21985a90b5612a20c1cc8704a2060c0b7815519b6331c38f81f6830700c4085869904b204d40fb410b812e06f40858f2a826b07b410b821319c225ec6634097812e053c19a8307044a04d4219843f04a5025e04b8307044a060c09a800119a6105c66d844104a6093c0cb817f03da321c66381af0d4e1a6c14989a688830cd41838135086610fe2d684a2882f06642d48252822b102c08a4335826a08941838479087e19cc33785990c950c1e1128ce7060e0cd41c3c583082e321460c433588f210fc322430788661b1a112c13500020cf466941898866168c6b5418399c6102c2f04135881604d40b4c5e119c504d66668183038a33740c4814f02d205440b38cdb198e321c087850913d218a409a822483130a4c2058ba919ae000466981890022102c5388415192d0a4e1428c968313102c5d48cd7192e10545ac833519a9060e064840b026f04dc2ec85d3161504de56785d1159104d6207840d09ca2bda08ac36f06f20dec66b8d4919b1000664b80d90002331c08a8c87192e04d42058913026e0604466816d19b60e3466b84150262338a09bc1350002331c08a8c87009a043c2068411199a05944668189026e17f466e81c5007227f446e4115992e04d40008cc7081605ac06d88cd12260454671841519ae04dc0c18ccd00820e1c057413799c6336c3018918822b04d41568c9701b605ac4668001198e045409b81f78142323209bc053021e1034208843d0866013c037802d0082335c09b871f19b60e541bc890c826f103c2058d25034904d613f8c968263139c2f240af815e3362085c4d309c2179467140018816000427184dd19ae2ea466e400180021a9c34d843f055a110409882a902161cac04bc033192d000621f82ad088204c4154810b19aa0a4c0a9840b012e1a3c34c80010e9204ec66d84ab0e5600dc0188cd7071a321a000c15308160004022872b134e321c2718cdb071a335a085c2731e9a334204bccd50526054c23c8477021604dc4aa81ed040e321c646811b012d042e66a8293087e0ab422081310552054c23c8477095e18ac668810b0cee001c09a81f7063a0c1c18d8ccd0c760d04322811b13ed18ee22080eb13d518ae21f82ad088204c41548f4c8c5300e4206841100de383a309c4331a21181e5ba8c068c0b16b420345fd89da1792165c2cb14e5160e2c184170caa193c60d4577990214b63298c7e882f160c32c86570ca631e2172c2e50bf90986241845904c216f21b5c5d10aed0b96010834b069a202c1fb83d10aca3c3c40884bb01de203440788050bd6193c30a85bd08aa174424387910f263d1c1018737082e18a4303854b0a2614b41b582e48bfb202407f879a891701bc1e6804f09150bbe32e82ee8a43121c29040c1806e03020a5c489029517c633286d289bf0ad454b43e789020f9a059c4df016516f6327878c8ab716fc104407788ee01da2a9c1dd0c65151e43b80208a5b1b840104143846608bc298405d9f36050a009c01300b9148622a869c89871184471448d8cba14b2221c65d0bf9046632881188723121c57e43379e6229ba132c63b0a8e0f220e9c33703a5016e06d805a8183138c14480c082c7395c0b18e1a82c309e413e8e7482b305640b086b102e605c46a5416182b2351c73e81751d0d05660ac816102b605746b6416182b2355c0b18eca82b305640b0815f1ab904a613281291e9e05640b08e3c84cb099458e816502da39fa132ce1b1c3205cc70f412982a2055c132401582523d6c25b8015037108ee7b180ec832b035c702414b87c227c203ac30101da01d47b0807902371264075844108f9024e13c828504fe3af455d8ece80bf017c32d86551151017e44c864f113900ae02f8898804300ac010406982fa21ca015c2fd00550086015809301ca01a40a584cb004e12ec01084430236219442d81951782187c2ee885710d21744327817d0132214c0458db70cda0ff46d8839107c6214208dc0f9012500ae049802b01e61e8a049c069005608ec3d184431092046c7af861301262104167829f109e2f04415865d108a17b4243845b8ba21b8c6bc4093823600ac221823b10921264049423b85fa08ec221811b113201a43d6846110b62a3c167845b106a17b42468885179e02f4410448d91320d242128f5f0b96187c78285bd1139116e14f811a8477046c14f845b087608ec36381950c3e0bf4336423b8476052c034845b087612346318349099612ec01086c707222edc326866910a2177442b87a710ca20bc3158b4f0ba21d8c6bd423b9eda01a411d845b0876130c290832d0ab619b42a9455b98c6006c01382ff0109154e26584bb068e) (ReplayFast.packedGroup 6 0x821e6c67f13b10f161f785e687733d7420d43978bb231e20ebc1d70a790e561d9847c871b2c24634437d8c32185c638437583863b8a1b7c3d900410d961b28c4501fe25921b2c36506ea199c5ff80fd12c90d961ba864d06de28a4625836517fe0a7c17e8965173e0df45e84365988e31246258365173e0bb43c98737065a0dd4326866d0e2630ac22e860916cd0df607a8b6686eb0dbc6c08a2886df03cc4b2436581f20a7c51443558ad609921a9c14b0de20f120abc1571a8d023e193808f0ed9056636b8ee88253132425e858c807704a40ac803b0ebd0afe15f82ca855f0c3415783359bfe394413c8ee68653378c767827d1d790afe19b82c1057e235a165c33712320b2c5af412d825a3bc472782811df50c8e1428ec28623324c658827d19810c3e6598c9504fa330a096c12d1cbe09ec786430786960d341e8802085e328ec4f789ff0632292a16bc07103710a9e2be80210ae10a36146842d13960c7452541fb83f636ea149c1bf1d9d0a4674a81c51d71081e71982131c85061e1038186851b10b44ff4187830e38da0e9c03f0375021e04381d284b318640d4831d05e2358a128c2511ba63aa413e8e9684a309446ee82751d3d094614182771ba108e61418ed4844b06d40d984b71ef1085e0c98ab31ee5084e0df81c11ce5074e0e98e38840f2ec471481c11cb107ee0c281c11b8d07e66b7837c812f3a0404b8dca83ef071470941e79ec211f20f1c1e303ce378c13c8ebc83cf09fc1398de083c738dc3b58dba83a73b4c0e18e90835f09dc65841a7850a378c0df8dd283372ad40cd82810506372a0cdce07050a397a0c9c4b709721d140dc41919dfa37fc1428e50831f063c7634087810e39840df8eac810f070404340438322010c6fa419184e609d46e0418f9daa09dc75f418d84d6158c2628023037106260e18dec830f223474741859bb6373c0e28db88307015c4cf417b8c3616fc32541798b6e127a0a4c147029217ec7a44171856a1722061c0c30e9505a60b48a6914d60c64536416982d20c7418a8a7882d329d41918a7c82cf2a8c54c413b827605ac0b88e3c82773b2c0b38e56826b17ac22d412d84e609dc73a41219296048407f80f3141d048607e894a823b19cc3924115822a0c4418989c4822b2cd41878a24821711ec5cb84a281b7137c47840d58c36187419483748187186c30f85fb019e346c2858149003e035415340c1862a272a05ac65b16f102ce08781110445028e32d88fe812f397c13a8e4e80c70b6c57c405b9e320cfc77e404f85b630b2023c4e909ce0cba021c27f1c8d00f6167891a80631044215402f984630843278c1e800f195c2964001800232a4003812d000232a4003803b03ca109c671802f19ae336c20581230322325c66984150506180c5b9402f800232a427b8030800f0004654802f19a6001c0c98122800f336c0038ccd190e05d40008ca9005e334c01f81e5022a048c7b98427096205ec64b84d319c6335c663853509fe1bf428c402f990e00046548c9701b600f466d803f03ca00bc08a8427121a0a0c671403d800232a42758031807e07947b9402f881610f42198395072e0ee40214007800232a40ee8001195200c40d38007190e00046548031192e00bc0a781790316063c6638cd319b6011427f803d19ae0de402d868304b204ec146829103ce334201ec001096232a2018cce3000232a40188cd3031600f47b58cda807b325c0008ca90062334c0c5812b19ae105421e8433000e144c1ca8c8719ae0de420580d712b100c60038c87192e00bc0008ca90816036c018814f02f2063c6638cdb008a13fc26b860306aa335c33d836f0a3500c60038c8701b60004654810d081604ac66b841511a2057c0bb8cc719b613ac284804f12f9001e0008ca9031a00040ee8ca88003325c0008c8d000e029c666400783be025a000c00119c600c4207840b00c6178a000c097037a00cc0518cdb09b20a1409086a30dea1a6412c80310002334c0038cd7016a331c01e8197008d00f60518cdb09fe055c018803d0d461bd434c8259081633340fc8c8d00c602cc1b24063897a18a2023c0a319b613fc0ab8063191a011c09c820719a9018e018803d0146336c024806301670dbc05940b5881a1044018803d021e0134016807b012d02ce26c8157035d001e04b81bd0066028c66d84d9050a048435087010d3e1a2434c825900620004669840f08221054059836f00ce053c0c28cc70186001c05a874919a20a3413640a38062025c0de800119a6102c0cd838d19ae00dc2718c970262338c14281210d421c0405180b2815f1a84380835681470dbc033404f8b3e165c2a44031806233640568c868063013c666800119a6028c0cc8c87006216ac057871f198e0554085869904b204d419e8250815f32340508c868147321c66d811519b6321c018816f02161a8c37a84d9015e336405188f919c102be643803102de042c35186f509b2013c66680970002334c0528c8d03c6337426a8519198e13ec0bf854c8147321c0fb804f199a166c66d8c8702de05a4060850e809f321c0578c87009e028c646404f990e047408a8cdb009e16541b78169079a1012027cc87023a0454051804f191904766438167014632340b481d319b6030402785950a1d013e66d83db190e00c40b3810b0d361b0c34c825902d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14a182c48906c90b3e07c86150bd61c4c16780ef07fa0fdc26e830505fe03f4458841b11690c1607c84dd19160d4c07e88bc859f0b3c14b8abd0c161dc410180a101fa22fa168c4550ba2121c1dc40558c2a1a5c15280a0808b198c334864d0b5a01540228c2501de30446138615129e08660ff8b5e808b16b4531804483b730a42438b63060a0a7c6ac41ad80ae35c2085c5eb0e7e18543c8879304061cdc05084c316b101664a989511292185439f81ad014101162d68055008a16a42cc86690c9a124c24d8059013a373410c899904ca03bc251810b03b610cc12288ca859b285c0be8c0683b711040ed426589f622da02cc5ad00aa1664334824100b21c4c220800301e6281c1f183e91412266450541db85c60cdc44485e11ae1016612085ad00aa198c334864d12a6254446785eb0c2a03bc3898059129212a414b84870b0d01562d6805503b507b607e899483b7298c08a40558b5a298c02a413981fa265a02ac0550b5a01142d485a30b3204e4122809d1b9a086464580f901fa014c0778999030622ec27b83610a9e3c6a09cc0550cd2077c12540558b5a198c326824114c6014c02a812b81f203f44644055827203e407e80ef0e260a5c45f88b9090e14540c4405381fa329a022c5ad0b32198c334864d008a090402a80528143121c78040538142014c056ca1301e6253a029c0a100a6254c054c0f3142d014e05085eb0e2604ac27f80a901e6285450380531416185413240a992a223ec4a189470c2a0d52050c7670945015602282410b5a166433180550256128c21d80f1015a028407e80f91b5e22f4457856b119101562d6804504821664331812b094610ec07880fd01f222f44578413119101162d685a90cc619a402280550e26128c21d80f1022a02a409cc0fd01f222aa08ac0fd01f22312054c115000602a407e80f91a52145445c4115859a0b8c6b68d690a2a0452095cca107ad015633485ad00aa233c251843b01e203cc4ce40558b5a193433486630b3216a4022871301de128c21b843b07ae03c402a800303b60164095813883b702a4694405589fe34ac694805900a904e65fc83e9180504ae1ea805917f20f8c60440598a2a041c168894280ab2e4459740539416285c2b589c2808b01142d68713094610ec07880f900a901160ef85ad0b52198c334864d008a076c0958ee9072604e40298a8b15122a345428a7f08ba121c0c440538a0201645fb8bfd00a62fe209cc139174a29fc1bd83791e3904e602c8177020f2fdc5fe8bf917f6029624385d108aa1aaa029c48708aa0622022c1df0cd216b42d485a3008a14b4298824b020e02947918e6700a6070c1068eb0820f364c6d98155038636641068d9c808b19a42cc85a30b5a077c29885bb049607b427e85c90fd21f9c54585b709b215cc2df8dad0a5e070c2a78d9b041a365c022813909b6041c3538dab1b621cd427985428b7f0dec53f8f4315060f841fc8a808a5b1c4c29645b78b5a16fc33485ad03be16da2e4c16f0b6e16fe0568d908b77077c2d685990b7602b46d745bb8cd216b42dbc573049516ae05b85628b3f1cbc54c4597987230ec32d8c368b2b2dec15e89148b1b2aac4d2865b0c9e2a7a280c05917f5126628084988b0703ec46144998e4a1262123c249048e3dfa2bbc337057e0b144a74573814202a4001457183ba00fc1208f5a8adb1c9455b864689333d8432341a185be06821c6c38d06c906d60de81b4889b1264226455188d203c220ec41d1e89153629381208a9311541d6454580120b7a2a1c5bb0bbd10ae2a1842b18e6197c63f451b8a362a1c28d8a8b0cb62a22215c661085500be11b885c800f00bc00385770cba320a299c533132514f629e8b428a87353c60b453d9672196c5a0446f88de2cfc4f68b3c8a6b2cdc63b88b31905146e28d8a9b0cbe2a9a299c5f3130d14b622088ce8a3719743308a9c8a0308442a1851a820f041c27e852f0a0215b435387390e6a17342a8451b839a06da28cc1bd1f15144e0de84b085830b3c1604443854a110a287c1bd0109094e0de82528a1303f44c2405580aa22e402c88aa830722ec1f488b880ab01540c144ff89fe02244f944ff941602344e144fb928a05f44a744f7917622fc1a888b889c303e407e88c289bb03f445d44d781e6251226ac4890c5d134618f892e891731d42458b0e895f25a445d86e512650ffe25c8f8e83f7151431241898bd618541ff418583f606140df8188895714cc50444a9929217444a741358c2a2f1c09a8bca8917153c626447f8c2a07fa0adc15b1c4511ee4c7854f12cd11de373836a88eb17646c2899288b7153c39d444180ae015453f443f85920ada21ec6150c2e2fca216cec504f2390a215c65d18e9068e09f81a2884f11542e883b8871f17b41c7441b861606c21c7c487071d103630c840c882f1dcc78a42bf865a0afa1a1c3431d39098632d8260854f0d2c153440f8c3e0bea03bc47500ed08560048214874f12241d3438f8cba0e3a206c3190c21101627686fe87bf19942b9405380a635f20ffc45703fd0c1605e86f285df0c1417742cf85860b3c458403d858600f2023c04719490f662588c6e854f12ec26582a686df0d2c1a6836e81ab03541ef43c18c420f0426843d184ea1e2a15dc56b057618fa160c9e3058223121e2c57d07890a9e153834d1aee) (q (ReplayFast.packedGroup 6 0x1934030804701de2e1463581ff132103be077829f08a2382405283d7079e03d45ed40ef9eb23e945f780a503fe0e2a030c6690cce06544c6829f058d011e249846301de0f6402383890841012e075804b169d011e36f840b00ce018452e804b008d023e6038b5708fe0d92022c0451849016e07989d480070864047805b0006052e0a5894c86d303cc50a42bd916205f4487419d961607fc567408f80b6000c326849b011e0674704829f07a20af20cec08f0602199c17e80030c9a126c58b8c7f19022fac6278e450efe09743648451149a03cc15e408f8602199c1a082fd00b6000c326808f033a0a7c1b483d185923e921b4c19d053e1934001805b05fa0d043338301011e0b1e0798a4c833b000c02d8e0900060bf43338195832a20e2047c3f90716118c3bc82bb053e263c4c682bb01de0f6c1ec82ad1f4a230c4c8897312b62fbc1638369011e23540ce890087170aec14f898d131e0b467d28d031186264449d897d05a20c7c070848707a1087e2498779133210cc21b843908760e2c15485410a16087c2c242bb9c12263215bc765056d076e50982c913a9052e60f82c916b9016e1ea814b0396016c10c81db05be0c0c1d982bb07aa016c0a581db0c790ece44485e103be0eca1eac05b0432000c68343c388d203aa166c2cd184d0626601818914110c964ea847f14190c2e45b83251241056626b8a088297052c02dc00309260bf41a0833f0cce016c2c781590bc226ac1d941958c9a32045f5898d01ea2e0202dc64d00060d0419f866706020bf4249805b08160f640ca8fa506162944079899086170c2c2e983b305a617043be8be9030e2b941e189ba8617293c1e18bec832b1934001833f0cce0bf41ea830a80b71934001833f0cce0bf42f089ab00b60f3c1ea8195190631ac4c88bef03fd06566b8819507af263c052897c87ab32045f5831f14990f3e5c08b85170602945b843c58dae07a21e1c31f06150ee60798e7a876735c40558ece8707080c050430b955202ac6b442198006086419342bb8c820d7407784631782102c77486cd18de01ec36b85f5070611320edc61f03b60ad210cc30b04320aec001829f107203f4477898d05fe0bbc49d439381fa24ec177898c857b0af44c64141828226ea10cc32d037a0c0c1c9800306160ee410c83b287730ad41d9c0fd13210e4e19680030c6a19b21b0c5d90e750d4e07c80fd11610c9e07e89168617000c27042ed88c2141a15ec8c302fa259a15dc00305150ad630f8399023601dc076428b81fa263a10dca4f02fa314210cc61f03b7298c1d9811a8297000c3364135826a2ff2095c3fd01dd000e07186690006253c07180030cd21934331814b0e262fe422f812b07ee302402b8641035b300c5fc8143182104ae334800301c630943268663184e1854077812a8297309c612861507fa03bc4a7812b84323042001c0e30cc619a4326800312a630a424d812b059a301c3898bfd026a190460a41358ba20dac7a387710e820a7c5cd412b87fa03cc50b80ef03b63052022cf271429000e07186690c9a04ac389821b04c6000c17f80450c82042e444829f02160af46bf8135178a12145e3404596c22f3407a829f1731000e326866901c604ac331821b04c6118438980030c820112083c6f10295011644485e1053e0b7c08582bd035a041a001c0e30cd201145fd8c0500ae0fa400183f71816050c3208c12828712144e040038006356c0a18b3084c71c4c2f589511286251422e848904c614c417f890b125e2f7415a829f1241098e2a784d50f121bbc0a5894707ee298a10dc3fd14c504ae2f580e30cd2193424d812b05fe086c13284610312285450489d513f21224492421b81c619a432683fd0436285445b89d50c2a07fc0778a0c8257038c334864d0a6204ac1318a151412153c26a87890dde1b040a58a0b07ee1c4c0778a0706d62832131c49b031305f426b412b81c619a42f580450c9a0ff4095821b142a22dc4e1846102861c4c0778a07141a015c24382d11ab6062406c83770a41086e09583fd01c6198c334864d01de03cc02cc8fb064e0162095c3fd01c619a409588b70e26318c503843700ae0f1400183e3141504ae1fe80e3008a198c334864d18c603bc69b844f02120c94079812a83db0b2402a41a389a20162095c90b1292248402a8487055a0cdc0d1818882172d2c21f805517250426085805881c7198c09581ed07260d84095864d01fa1c4c30a87b70f6625741dc83db07fa0fdc4b4897509120d4c1b4839d11e20bfc48c893d06160aec14f892905160bb412b840d04360f0c3c880e30b9e175c2b485670c46080c13182eb09aa1adc08443b981de25fc48c8429053e24a21c9c12b02290d8609580fd132504e630a85eb08861232095c361027204ac33186690c9a298c1ed83fd07ee181c1c982ff01fa0e9e48e88f512f2174c1ce83a6872703f44a0891d05de0a7c496437b9282258448e898308ee0e421b0c13902561c4c3268a6307fa0a7c55f864101fa17ac1b0848906f2174c02a821b12450de64898cc912190b0e1bd82c306f23a2a1bdc5eb06c212241bc805517ba24da1bcc913199624221b0c90f00aa0d9209cc663027204ac389864d14c60ff41fb802106c205660ac81e886c300f42f580fd06ab246c4af8981079e25aa095c3550cc604aa1aac64d059e) (ReplayFast.packedGroup 6 0xf4003800308aa01542e884a50602129c00583db0a9e1cec4b08b65187a02f479c870f073a30c202ac03d008e000c4cb8b8b094a1b1c16480bd05da310421d872700ae03ac3408d3314ad012e023803d0006126c02a898318e212940be8b77186a178452180570096362a02ac047007a001c02280030bc201542e884a505fa0c041bd8781146901564cb8b8b094a32ec16480bd188210bc02b80de808f001c0228003008e193c02a898118d21294363868b186610ec02b80eb01e6018202ac0470c9e00f4003800308aa129425383db00aa03cc071895f1cf61a2c1a883ad12ed0156327805501de231a02ac03d000e000c363843b094a1154075812b14461a2c02b81431471011e2f5803d000e000c24d80470d8e0c040be843b00aa01643c2873701d622fc26189dc80b3122430a862f0c5a153c09b405580061b1c21d80eb1e6d011e01e849b02fa00f424285eb0006015430a80a50ba2011c31687890d820dac25286c70876036407588b880ab000c363843b01d6231c65d89e4807b011401e805501e625b202ac03d008a001c17e80590c9e015202cc0e506ca015430a81db0ba218b43bf80f304ba12ba02ac0f312d500f60228365000e00f45188c5512da0a7c17e8ba316da2d445eb403d808a0d9407788bb1f2e0154517400780060d1c01e8045000e304400184a517f2253c22b8057035a302479c8c1e800f00f40038953008a126c4a8864f04ca098c4a6400780b200f40018347008a023c001800709421184084864f182a2ff41b5805706a21c8c384837f1e723032084c045011e000c00384a108c2042402b8c130006050c79c8c0a811f181c3278c0480b3000c1a3803d011e0114001849b094a01641668c29026a305202cc059007a03cc02281391826042c50641398bd6016401e808f01e6011465d8b6102162752047c0450006126c6c08188807b00f407e80450006068c48c89690d8e118c2338ac30bc225fc4ae835108ea3c8201ec05901fa011400181a3068e129401e8b7506f6265a01ec003068e129414b81a3008a0b0c0018347094a068c022803c80b301140018139068e016460182ff094e1294612853107b62fe42a7813c80b3000c1a38139008a0bfc25384a50a6222241ed8059128a25444a4845b1285016600186c70876129c1ed8139068e22242f082ff0a6201142528ac301e6052c047854f01d60162047c6070c9e023a0a5cc0518262fec50a805706a2012c6bd413d91121cec6084139800603f41a38139022a26544bf829f1326246421489288273068c0018347008a0bfc25384a50bc20a5c01e81db027a0fdc04f89170ba604e47948d8916e904f60228003068e129401e84a707b60bfc200813d074e2dd209ec003068e01140ed84a5052e17ac1678139053e243c55f8378807b00f44cb85eb06a90156327847e808b000c02284a707de0f6c363843b06020bf457d871900aa08740a58194809f08744af88c712ee264c064891b127e022c09e892b1a3615941e487170e361b6435786b3041623640278904832b263c4c68973122e256c49d88ef1186022c14c88391a3615941e487170e361b6435786b30416235402789008297000c17e821d0d8e113c1a389ab1e760b1c0798a1f13c228f451b8a0100ae0b2424380bd16a20f4c5e188390e4609543848acd07021a1c2954055800601141a382fd15f6052c4c7898d1322245c4be80e300aa0b4414f82ba8297000c0228afb01e60d1c0778a4d13c228f45278a5103da04ae5268a4f0c9e2942022c003008a04ac5d3894c825704ac0228003174e263c32e898c8257052c0228003025603e400181948257129c363829f0a4e0ff42318839131e263449d897d0bda0ae4095414b808a052c0d1c1a3132a19744cb41a38cae194c4c94195974e230a0a5c04501f2000c6c088c5118e232446183fd0f1e22fc16080a4827f1c3415b8f0c825717442438d79054a0c22022c0ef008a03f467a410997f6310432b8c3e81df000c6c040e3931e193c4c840a980060d1a023c64f084d01165d38003808a038c02380030cc6253202cca0913aa281c50683611429000e02c804501c6011c001864d0936099407a80ee80b301140718047129a0114071804700061934331894f12a2254c10c80a9025604240d18059129204fc18540a9843222da022c0f3032a02a402280e3008e193410d8c1f1422052c5ae8c0108c2072c15a84891072157c5e4421b815203ba0edc487060906560798003043202a40718047142102a602280e3008e000c326849b0cc603d405482cd01e6284c0ed89d5141211842e983f28153000c07a8663008a038c023864d025602a40798324827f185405280a1055a0cdc3bf8241027e1be412e82f30daa16f2022c0e3008e086c60281950006193424d8c250cda01140e5804b1732119c2f684a307122d8465d84211825086e001821901c6011c1b4421987f2012a0cac04701c6000c07a836881c7038c270819503960864001804b07f20ad407188390726038c145421981c60c9a0cac0e301dd03d6389804a81df011c33640c78a9e28aa030ca41144628bc51c84550285011e326849b067e199c33482fd008e31fc5c18c8317da123c2f5898f08c20b2407a84511072086c52783f9043e0c7c06386e51876316c6828418808f199c33482fd17de0c0419f83410006))) (q (ReplayFast.packedGroup 6 0xb94116811880b3009c4458885112a00ac42d84cb097617740108349069a01a4439889100b20b9411981190176053c33781050a8e21b430283511db5053e01083491e420ea41a88f2507ea21b208cc0271116132c25d85dd0232054c77241198cde16842a340bb804e222c26584bb0bba3ca4770866f0b5a151a013c0270306026e4488021069632240a740278602131c25d80270aba05640b580bb0cd6026c3fc817c8137131c25d855d06560f6c451889f110e026c238873d0406046205dc301098e12ec013855d02b205ac0c1832b01760f6c44f8887109611c430b83830e7905f626584bb0bba209479440278602008400d834b004e05f40a7415982b2053e0108495029d05660ac88a083070c047ca41598c6a0c0400d802702b105ae18080c90036009c0b58183114a228432a815982b202120c1c3010042006c1a580270cb6194444f88a702fb3224042416b80420d341a58895110a2264015889100be0414644854710da21cc1ed845a80d3225403487d082b706140f8827d0da10566010834b191222a20a9c5a50b220c1a0a8c3fb04e21e620a7c2fd0b1d050e01083f10afa0c1a0a0ce351c8209f46dd40e9874214ec1df40db828203a4064c143053e053c0a080c905fa03fc46f80db11c1053e0a080ff11b9052e01f8f7506be17da0a2c095004207a20a1c1fd0283000c0a18ae30fea1fdc47680c917662b745888acb16a20a640a081e91371050e47682fd155d05060a08003160d050607f88ea827f03e43e7413d83aa06da09cc22b1c7238941008e18826f0844107836e81bf037c4c641019d1235340b58e22816b04045be409d813a02d209ac0fb082d04ce1a78b7b072e3182060c0c113fe03045948321171904ae0a98d42822b39bc783816b1b0d042e4d48a9d01ee2362070c0e101fe3cf2070c0e11311042630b81fe816b2df405a8b7a818303044f7831b1649030618b80c0820f0c6c18b8b2682032dec3278b7e81eb18345f240f39e662612077c0f301de31f40ad40f381de350c0a88d4c81df358463e8e4281c7051c0a284c103e5038607d88c681bf1b6c4b340ad949e194452840a989ea2952052cbeb0cb62fb204fc49b0c1a2fc43288bf2813b2e0c32d8b80811f10e42fa86cc811b2b04376408b89361a142994089829e15da030cabf056d001e0e6800680b7000c3394059899e0a9a02bc281034d01562fe853a8077053c01d405384763a82027c26705b1011e0898111081e20fa022c133035239e201ec101118d002e0018120800f01c424c4003800e011424d803d06020874027800300160502001c03d06020114027809f0006129c1ed80071ea608742528053008e153c02a80f300ae01644be873b12b501662ec8d8512fd01562f0841715861e0433e84f71e3d011e0298003007a001c0278045094a129c1ed8f53043a011c52783b901e611ec4af873b1301014e027804500a603cc4b34053808a00f4003821d1456013e01e80071ea6178400186c7087208741808f0f1e22027402780c900161d6c09b8db701122b12027c0071e1e00f410e80030d8e10e4788809d094e0f6c7a985e108760c0417e84a5008a016c029804f00aa076c2a7805700b224dc4bf896f0c2e03846c2808b191e0eba02cc003007a12940038f53094e0f6c18082fd0d8e10ec027854f00ae01140ed821d00aa102404785d50e7624c44ab861701c20eba02bc919121a3a64489405380b6001c787803d043a000c36384391e22129c1ed8f53089e0c04252804501e602742f0841700b2014c2a78061143628cc4e48057011a1e046964061817a1cec387839d1431016e0038f0f007a087400186c708723c4404e8f530bc20bf402283651f2e016c45d893312c623f423a808b063636a202dc0450006001c01e821d1e1e3e5c7a986c708723c4404e80f30bc2105c5168a27138e0b24117808d1b4e0cf46cf4055918a22f445f818309ee22c42ea854880a7278c4ee89db13ae0f34230848500ae0782025cd8f1b4209e46ca403d815203bc01e84e11a0d00f6077803d022a02b201ec0ef000612840038f0f0bc2011402582df00a6222415b81591a8a04fc02a8d310079015604e84ff1b4d014e001849b00aa02940294055808a016a025c0ef00aa000c25080071e1e1784022800907620274030888909fe36dc0ac8d45007b3594025803d116d012e079805700950186787809d0bc2126c02d80530ba619740be8db701fa3d2a02dc0f909b9015600180450936016c16f806100aa360c7cb8f41014b2afc32e85e102fa105c7864061808a001c02d82b501ea0c0c052806101fa2462052c2df056e0eca030c57f01fa246c4838909071e244a02dc49b053e015455c805b1236197415e405b81e60d4c4ea403d925e251c01e894880b3231c5118a5300ae018202ac05b1215012e22f89d50956282c506837f03ea0f4a01ec39d07ba0eaa003c003068e012c01e8007008a0bf4180843d00aa0164047897f01de2eb2047c54f0006129c1ed84a5011e03bc0798d83144228fc39d408f923211d439d895c80b323c4005819c80ab25a41b28b6b17aa2d445d0829f1f19012e01e8047808a314c001899318da129422b84a7187e015c0a18c5d07ee31fa01ec03d000e000c023804b18e20bf4180848916ee2f845868c6b06fa153c79c8631020e315a025c04b008e) (q (ReplayFast.packedGroup 6 0xc040648083022e01ec02e8bb90006061413f8285176233cc19f87290b862aec00f801705b6059c2f086cd08ca019405d81c3038a112423d408380f601740188bb900060c0406480bf021a06140c3833f010e081c05e8cbf01060a7c14d82db015a14a4282868d135639c2041c0030ac617142ff8082817b000c180848b0036006418080c908f602f407b81e9018d043605f805d1772000c180833d068232dc72c8dbf1cbe122c24e8e55080e02141ae80bc817f01745dc8301017e371c1418e711aa61ca2082c2830da1021601880851196008c5c740bf8602000c064847b01ba03641648d2f0072296c0768f4480f701741808005098a3bfc00b812480d32bd429a405d803601745dc801900060c04064806900f60cf40f88087030a09e405f81e901de38bc17380a5814a2f8a077c3010192122c06ac47b01ee031e0638a4e817f0cf418080c9177209f42f086d0817b0c04064847b017a0e32056ce3f1cda38840ae859e8107020c178409b995632fc0e08cae80f72ee402e806900060c0406481bb013601ec05f8757015a122c205849d0ed2101c1ae806b06b62bc205fcdb91b7a37046e382e7016736345e940ad8bc206ea04dc09b04f209fc3ab81c31d2d026e0fc81c31ba609cc6e84069813601a41a0809680d30c0406481f100d2061a04dc30101920cf419f81f1040e09e40fb8df0810702b407b8f3280f732dc65982751929017602e82d300090176180805d061e0c4402a405d80360c040648bb900ba06ec19f80190006045c5028005096e0d8c06a8425002205e41b981610c1d01760018301067a0d0431b85f9025a14d418080c91a3615b4259823f1072059c20180470562045c72a4015844a08fc00a405580f201c40f34047808e0f841f28c4c808f31641f58c428057000c0b3402580aa09a200cc0190056217c00c802b10321e94164802510c6174c07b87c5008e1bdc43340478396011c26f882c808b020c06d402b820600960888113004a00ac001881f112e03e43e7840f008a211c41982ef112501162fd810f0226034c155402b8032000c42c402580320094156800310b2226c44b86530c2a0174022802b10660a7c09f402b80ba096c3cb85550676020c0154045912e006442c8045103d0176189830d0f9e0a7c419404590e206c4449402982c2183c6e54025800600947cd8832804b00640128003103d0096086811300062164157889a803301ec00d84c90052011419f8019004a12f4266805d06820c040648111021a044c332855d0bbe061c0f880870da20a3c13b881280f7006c2648029008a0cfc00c8025097a133402e834106020444086810f02260bf403d855d0b3a04a40cf803b04461fbc3f087e502d205c43f1407b803613240148045067e006401284bd099a01741a08301019204440868113030e07c4043828f102601a613a8184808b000c034881f104e01ec00d8069099200a4022833d0032009425e84cd00ba204c18080c902220bf440b8fa10ff6090c02c404580d2026c05982fd0006207c18080c9102e0114409829f0f3a03dc3df4045821e04343f080ef022201143fd8927044102ce413800300f6207a04dc069017e0d1203dc65b104501a6034809b099a12f403d80110bbe297c082407b81360d12034c07b00d2026c00180b30fe21fb417e87e509be1fba059c3010192045c089810d0006044417e80b3108e095c09c81f0816702cc087811104420c0406484c9021a006425e8119026e0444086810f010e0a5471084471c3104e6059810f02220884264810d003212f409bc55d0b161d0c12f4119860203242648111021a12f4089811880f701a404d8003060203242648111021a043c25e811300f6045c09c880705fa1ff412b811983e2393c2b083bb093a392203dc06901361f7c0f7825705fa1f92034c09b00060c040648069106620f426684bd0bbe046441d40698136000c18080c9099a044408684bd02263e6c16d85df05fa0a7c034807b1e8a174c7618e9f037e393203dc89701fe1eea034c07b00d2225a03dc07b02321ed407b87d48233044408685d30cb63b9475d81bf1ce901ee088810d108e1fb444981170ba601ec731410586020324088810d0226056a05dceb9037e3b8a04dc6d7021a0cf408981ba80f70b9c71840698f7603dc3ec405f80f6036a02cc77b00062de2017cfa50ef62de410e832716b900ae11b80da804f3b4475581c11e15008617f80da8037008400d8bc1004e16d442d40278206114c010c02b0042006c5e08027013601a2015c49b02a2009e00d8bb70876131c26582fd095a18947af40218c9a00841a3801a804300841b88898804300841a580270cb600ac445889100be0c04017402b9782006a013c89f00560c0432680210696009c44a8651114e00be6448f948057006c5e0888a804f3ce4010401b800600841a68027111600ac00d802f10ca218442b88530ba20f9c42880bb020a08c4337856500b102ee013802f10b9016600d802b004e222c26584bb0bba00841a48f2100b23c9413083f50a7d01661f5802a805f040c015401b8036050c172808301b608bc010801b07e20cac41281188037131c25d8601104a009c339888b099612ec2ee8f29003612ec04180db005e3b9412781371d76070c7b98e74805722440138059112a00ac42d80210692020c0a18a6701b6) (ReplayFast.packedGroup 6 0x512050c29f08b206f40dc81b70d921e4410183190c320a1c1ed80ff07ca0fb448d8911121a0284317839f1226152c1ac41b9890206e20dec0ff120d06e618c86ca836f03fc48741b3820603fc4854145828a2c8a0d8c003017906be27585b2835b37c4762827d1dc9069e001866e81bf149c1c3402f931e04ac46180df1322000c064802f034e253422882fd1276137c4c641a78006040c064412b81f604aa06fc98f02561ebc06f80370b05037e09586510936037a0d1c1bd05ad01560de8054833f06f410b419d837a3d9a0a5c1bd029502160de8084804b06f401240db8602036a029c1bd00a506560de8a5a832706f45d7418f837a0ffa0c6c1bd032506260de8f74830706f40c64181837a2fa20bec1bd140905e60de847281cf06f40734171837a10120b6c1bd076905ae0de8a9282d306f47b04079837a01e20b2c1bd0a2d05860f580da82bf079406d415d83aa036a0acc1dd01b505560ef80da80ff01fc06d415383a2036a0a8c1bd0495053e0de824c828706f40d9413f837a093a09cc24501b504de11e80da826706f40dc412d837a0c0a095c003019304ac06484511f250326095830101920bf402c8be304ae04b459c831503520bac374850d130a3d94639412d930a04ac17e8be300b231d44478b5118be05147c9412b8a12305a094c27d03e102462ff829f0ac5022e045898a8037006c048412580360f1208fc01b0aa1046600d83c0822b006c2b7411380360f7a088c01b0b01043e00d82d4821b006c6ba41018036140a07ac01b03d103a600d8620805b006c01640dd8ba6127a06ac11501aa05b40b78d7281ab1b1472f402b867a00aa04fc09f01e9031e19b82bf151102be0578d0e818b031465a8d0b04f633f2062c0c5035e3302062c27305023402057ccc505023472052c2fd00062d545bf831f0632277c14f8b4c80af000c0994035806a013e17e81d8806b01b405983bd077600ac1808019014a1df4199855d09a613bc01a803780fa0204067403581660e9418080c9065a02bc01a8de71db638ec76c8ec904fe03640b68603009e29da01ac0371b7638dc01a8e40806f00dc06280d51dba37a402b80c681ab031406e8def1dbe09fc06a40dd806e015c06a80c71bd5031601b80031bc63b3c02b841513ba2dbc07b80c4815f02cc1d283010192037407481bf021a02bc0808ea8815f06fc0b280af1bb2377402b80d4815f00dc13f80d5023e02bc75a410d806e375c7528eb3050a031a074c0b3074a02c47348dc5006a395206ec0dd1b863994729828300b103760df8ea31baa09fc02c40a580da02cc1de83b7077600ac18083ff0a72037417e84b7074a000c08d85df006603a4052800119de33ac17380cc806732646578ced19e233ec1428033018d037629c84b700da02cc1de83b700560e9418083ff01920bf42ef80dd01de06fc672810180ae0162077cc95198632e465b8035806a0a0c06340dd814a06ec02c40c781b20312015c06d06020ffc06385e9068200ac0cd805881ab138c01b816d06ee0a244d340cf80360f0a062c0c506ad031e18083ff01660ef44f38424814b00c423e402b86020ffc03489e701aa06ec00d800305fa029418080c700d20324015811701aa14d424b83ff13ce193463380190a9609ac01885fb15ea033c7c884ef02ce018c29e8301019208bc0d4864d000614d468d8565053e01a40e383450d72060435e820b147e230c75480dd1aa9031e17e830100d203240158117000619340eb82a102cd00ae06a80030a6a0c041ff80690c9a031c07782fd03ae00ac1a240ef85fa0354063800306020ffc4f380690192029407781a90a7a04040dd402b847e085401582b11071040600185350c9a0c041ff85c5042a0d12077ce31050636e206ac01b000614d4180864d18ce0064278855d084614dc32340c786020ffc4f38e5d18ce02cc00183bb077a395472989ab06ce165c29183771cad02fe08080bf02be04aa05fcd7302aa397a05ac08d016902f67b780fb01fe22c2059c09d02460c0405980bf013a12c4008832f087603ac07740b38166031c1a240b3817a0c04064810d067e0bf405980030916031c05f8059013a043c28b829f01a9043e12881c1031e1bac1738de105063b0a086c09d060203cc25b8f7081e70bf4002401586020052063c2fd018e02fc19e83410602027431980bd00b2032405980ef053e145c41c825705663bac7788d511ddd03be05e800301dd031e05e830108f6032205fc09d06023dd205ec09d06023dd45dc809d00b202f417e80bf00060c040638517014a20e42fb825713563bda063c2db024502fe326800306020d1405d8f3f0a2e1d1c079874b0bf6186c7c080ce817b0164180809d17720bf405f80bd1e16048c7ba85f7002102fe180809d1eea031a05dc0bb017e3bb413e8f08818f027419f82fd00b20c045dc80c71a123c24701803f04fa021477640c7867e0bf402c8301013a2ee405f810d0506327c063410d85fa0c0404e8bb91a32031e01f8084817f02ec14182751ded02f605e8f290cf2384c13a8ef8817b0a0c70940bb9c2237e413b8e0280eb0bf403a40ad8006242407f8b54813b017402c4083862a2d3203dc30105fa0152034c0030139017617e830100ba01a46a9856280d301ec02e83011aa6006c1a0833d0032000c137872909721304034819a80f7)))) (q (q (ReplayFast.packedGroup 6 0x1464049805303760034001813d0cde02e433940ff801a000c104866f0ce6164c0bd404d8a3200340498053037604dc28c809300a606ec006801900060504026854b038a0c4418781190cde19cc20f810f01fd0466029805502a204a40c2404d8a32024c02981bb001a0064001812d02ea19bc339841f0b3a043c02680ff85ba147408c40fb801a03fa05cc51f0171003606d851901f60bf419f80930032014c0dd85e105a603d4002800c8127014c0978093067e0bf4018811b02a6041402a411b812603ec1a0833f01b604bc28c80fc8127024c08d81a700b6164c096843105bd054602a86d0826f16a40cc82528237024c09780030a3203fc09682f301fa167433940ff80063a72049c0030ce6164c01081a70032024c171810d01fd024e097802100063a7433985a700a6002c14f806102be046c0588092826705fc7634105820a3434661827f194504160828281050a326a082cc95050632da00ec01d003e2ac40994103897e13043a2813281fb03f402940939c6e024c6f140fd81fa061a062c0c500a503fe3258761035503be077832881fb04140c240fb867e167401a40a381461782077c0ef050609d476140ef9bde09dc6f040cd82a2022412940c9807e0652044c0c900a6090c1208088819309041218137019a15c4077805300060e1c3378e5f022e0322077c24304820b8a070cef904fa384a066c243001604dc121812d0af60e62064c0030192040c07e88d281932a1c07f88ce817315ec0b5876105b902ce19c8888814712e4366404983960482016c0490059013664e8d1504fa33fa01dc04d067a013c06d81710075020653d80ce8077013401d8a5f002205cc06d403b81b606744f3804d01b60674040819305fa09bc19f80b300a6000c01d806d028200a417080db053e1dd404580e11e8a08ac78980a2810300444f38a5e807706bc026806d14be020406d807d0076035c6aa81bf1abd020603e8dc901ae350203ec70d00bb0a7c02b404d835e0bf406d819d00da014c0dd819304dd00ee6f781bf1bb900ce27689e715a63d540ce401381b60d04006833f006a1934332859d05fa004a00bcea905263972009c0530006152c0708f450ba611ac3c386bb00a6000c0708f450ba6006400b80130066020403e403380a606bc0ce826f0375004e2a580130eea045c01d81c9009a032200bc023002e104428785590aae00cc0dd80b90b8211147aa4033877a0e947bb81791eaa00cc07781bf19c900361a080db0006014c19f8187019a199402e82fd030a09fc14182750da207c42e185e10e520824006801f01f62d3c0d240cd85fa0d0406d833f030e021c0298003030a09fc14182750da207c43948abb0b86007c10480fb00c6033414640fb8e0a1dd406481771c79033606680fb01fe232418e88ae80fb01f4016414981820a340a482a28363090c5ce41a1848603b45ce41938046005c287417782ee34e20b9c1930e090326064817280ab01540ae40c984520322012c02502c1067e2e381a082a7067c0a941af82e20582092c1250bc1068617c81fa8307022416540c789e206ba044c089018d05a617b81688087010c19a417f84723792069c0d30b5505e62e3862482e734fc0b98d3a82eb014c0018497070e19bc3a94141828205d46f0827b1bdd05d613c8322829b38cc6ef82851d7505162ff829f04d904fe14e80ea81c70a6c071413b9c8637c41428ee4818b00c4062413580a61da455d811a823b000c1c3411b8236371473482831ca9046e08d8e0d0502380208dc27f050a3c0a084c42d1be103a600180db070d032e07c8b88817b26a44d0899b021222aa014c0291c9e02f477d40c982ea04ea05ac0b51cd2392413e8dc4816b02d477a82791c1902f61428dfc816b09ec1428df6815b11e47a682fa8143000c4d180f9150d00be01780a0814b283407d8c0e80af04d402b409d85e6060a023c20f01d900be0238003019203fc017404782aa0924023812c80ef38b46ec82791d35011e076815500de01a4287803f007209040c9829f0492011c03b809d0662053204ec29f034101de0aa824100d205e4037850f007e010415a8249008e000c2a584f9013a046c03b83cb0cde16ba04ec01900a60bd407480eb03a615d41b6844b02fe144204ac1031291011e0508553033200640aa80a5008e00dc04e4047803205540298003025a04fc21580950196047401b8671008d02960cc8053000616a4124812d053e149c2ff8387012e3e140cd40a18006048405082491489028600181210492032407b802e811b1934789842a80b3178402b8f0c808f011c201875480a7000c02c8053158e2d6a029c003017a014c041c0b300d3006401b405380d20164001805301b62df400c866516f62dfc30a82fd014a31945aa8791040639145b48037036101a603480b30006006401b80bc80d3000c03480bd053e1c0a034c08300d208a41a2408380b2000c17e8b55014a016400183450d7e092459080c3010501a617e805301b601640018ed704861a4c05e80751d5d014e03481b10c9a036c02c8003016a0bf414f8b550da62d343818b210d26165418a805280b3016417e81b280b302b47be805901fe246a02cc65b036602340d88075053e06f406d80ff00b217c43328fa111ed02360d88f7d015a06cc14f8b5301b6023400c8f83014211b424189af04b2) (q (ReplayFast.packedGroup 6 0x60138001001a000c3ba80d5017e274c38f81a08057172c013802901b5009e013815f004e0554000800d005600b40558d42805b00ac016803d007100ae01680350072003402980030056042201ec035000200340298003024204fc0558074807300040068bde806b001c0968034805300340c4812300da00a401c4035800e0034029800302be066c04b8abb053e0482019c005001a014c75582831bbd00b6016802702bd00b601385cb001a014c0aa813b01560052013c12d000f009c2f08007004e0bf4000800d005a0a7c16f8061199e25c404a8058805b0bf40054007804e008417e800d1752144c0078007007a0134014c02f1e51009e010800d00a6102c0138385084a10d4289802905ea05b2013c40b00420bf400680030312009c21084350066003c09080cd053e00bc16f80611e15009e010818908160bf42798f7715a605d40b64023816e003402981ad00720704031401d849200d200ac001001a014c6a18d35050a362a000c05b004e007400a800f019a00bc0138015000200340298e7304fe384a00ac027004500060138001000a00340298eab1cbe070c00a8f0a804f0004002800d02be3cfc036802702be01b479f81890072014c141803f005a3cfc0068df0807f014c0af806d1e7e062401c8283001a384a016c05302be01b479f818900720a0c002800d0382377a00ec0db000200b40c48f3f00da00e406d806d1e7e0624002805302960bf400e805d02c900e6002800d1d763ca40e08ee4805b036c011800f0002003402982fd0336025c55d8f7714b237cc0514023800200340298015802a00340cd805280031c5401180db067a003c01d83bb001a000401681bf016239aa016c00d00a604ec36781088003008c38a80db067a003c002800d00a6000467480330299003e002800d040e003c1484023807e000c011802b827e0482011c003001a1c5401c801900a6008c09081970eba042401680a7005500b601c806f005900fe38a8003000e0482015c00d0096014a011c0190006020409040158d9e025a009c02b0199003e002800d040e084c1ba4007801a014c0cd829f05bd00160ae800700be0014009800f008e002a009c2d30279003e17e8007825a001c009800e800f00140068006801f001419e8015018a0034029800f020606340118089041a08fc01f8525015e2bbc4e84023836a050c26280231dfd00fe0cf8044801f001419e801501fd0016002800f007e04b2007c5e1000a006407a800a800b013c00682fd000a131416984b71f0e0d1403c807102d2184c366800f00a6050405081c500fa0c3c188815080f702a4523405f85fa00fa01bc037024100fe02f8019007e01c4067800a80bf003402f807b00ff002408e407b85be02e202fc2f3001a00a4029405b81b60064001807f00be016a03acd6704f234d2026c00d00a6013401e81171ce9018e00680e100a5016e067812080ab139c08040318ab20452009c2d303450036009812b0019004e006805b01b619941a080130312039419f809301b63e1c25b81230312014c17e814b00ae3a9c0d180550062007600e80ba80633e1c25b81a3097212d401f803102ca09bc04280e71e5a007c35480c701322bb42c4401380b600340728013067e014c06881bb05e600c4082807a801b000c0068b9d0106016a006c05b067e0d0406d8019014a003407a807501da178407e803701910036052805b0cca0cfc1a080db00a61934006818900c602ec7c3801d096e032a031c2fd0eb200c406d818900a6052c7c384171d4e015423e839b017a018c7668eb71a2e3c5c689809c817b04cc7678def19ee33e474980d9013b22fc46388c9116a0e44243861505d23eaa031c41701b6014c00181c11d52377406c88bf1182231c45a80b1092101566728cfb03823462006c05b067e0d0406d800d00a6193400980d103760274179803100aa05f421a876f00c60e1405e40d185a603ca065c2fd0345029602d833f0682014c2d0806d014a1b3c0f180b10ed1029602d803b00d2024e02d833f00da014c0dd801305e6076202dc05b001500f60298003014a03e404985d9007a2922052c9fb0bb2029205cc05305e606ea05bc053024e06240c5802f0175016e02d82df0006072c337405b800619bc02d801901e9016e05b805b01d603b41cc80d10bdd02de09685e10122043a05ac00100a61b440c28285197a0704656401d81de0704128400f806201c400e809d001e05f402a829b053e125411340a1814202d477b82791c2102d6142827b1bf102867388dc704fa392a049c7831419013605080cb16562672022c2f30301006e0068053008a066c00180db009a10ac0dd80931e2617ec01080c50032006c0868721003e02dc4e982a88037036c001842b001a125c39685790035024e010800d0b8901360068053008a03a40cd4045825e0034029809709ce036c0068019000610ac2f28ad306620b4c2ad8175070e0444321801b9e5a01142ed400d8126003402680b5026202e456982d3000619bc24b8019000601fc02f804508fa0e8c090875d0036047a05ac093001a013407d80030ce6169c029815f016a02c40a0404980920b7a087c15f01ff06ec02940b989ce13ac006809300a6000c0dd83430ce605042d380b101690136006809300a6146407f81bb009a139405c813702b502e607f804d096e) (ReplayFast.packedGroup 5 0x1c1c083831513e900860018f44803f002c19e801f0046019c0298117000a021c0c2800b0006097c07186fb03e200840128903139a03dc59d4025878e347c06b893c8043000432d80208047014c08b80050006273c1e3870680430014029800300422ca459982e70a2a01da010c053022e001400183c71a3e035c49c401f80061dd200dc00500160cf400b86cd08ca006407a82fd00a6000c0ad86d1084a09ac137804105b60a6c00f80650036044c274825f01ba042a00dc00b067a0004001875102cd005e00c800d007600c40c789e714be002c006803b003200c40c789e700d20cf40008053000600440b38015822e08d402b8e40802717840ad400b8026036c0008003070e005400980db00150056009801b0026008400b801502c20034011810f01a60064006829f01e209ac2b184b9098213140888f7a802f004c00b4015802a004c00d816101b6000400680030856178409c85b9034a3a341c4806a803b036c00340158026036c0008003070e005427980130032003408a801781b6003a00ac01301b6060c00d816100020034001801508560e1c198851b002e048400e8147004702240e7401d8002000c04686fb0e21005e398801702ae34ea00bc16f02c500562f0806b00cd004e009800d002a0d14096401585fa004c0028017002a061a00bc0010006005c24b8386802f004c000800500a6005400e8a5f002e02cc0c8401d8032000c01b8024802b00040068003070e00240304013802a004c0968001001a000c06f40158016004e00c8053000600540dd85e101ea06c400a8001003a014c0dd85e1001a023c322861b0d9a2b34324801901ea0cc401382fd0026000c0a4849d026a166c0a7401d803a00540118053024a06ea013c04300a5008e17e80130045005617e80130122005400e80238002001402980030b1a11bc04f807b022e06a418d8e2a803b000400182430a69005600685c50e96030c2e3821480270034001824905fa004c00a85c503962e7200ac001000614d2009c01300a600bc73b4013802600740008003085616440968001001a000c39283868027033400a8001000a00640068053000600ec0098591011200c4237858d022e38a472d82051ca100560008019001a014c0018013019a00ec018858d058a022a007c00308560002003c11d0003009c06d80070002003c0a5812300da00a4008803300ae0a7c0b28022801f0004013800d00a6066c00a833d015604ea000c02701b60034029802b00020cf4007803b09da17f436783b70ea60142000c02701b6001c0068053012e2aec394829f003e1b3c016800f005e0002016c00d00a6384c739827f1e15))) (q (ReplayFast.packedGroup 3 0x5640968007001a000c2a6400b802600040018387002e006400d8013001600040298003067a004403485e1002a163200bc0190036002c0028017067a0bf401d801f0bc202d403e81508037004c00e4019803203d400d401f965a026c0e281bf19bd006e0018013083a000200bc0070027004c06d80030092002a009c013001600342a2812c8027002c002800d00a60cf417e8017003617ec04785c50025006e005833d000a005c00680530c8a186c00d85e102b61b440a2805680370034322861b0c92006400180f50d9a119400d833100aa2e74002800b067a005c04382fd0002000c2bd801f05b60304010865b139e) (q (ReplayFast.packedGroup 2 0x36c00283448003003c005806d0016057c001800905be04b4000800d00fd002600180058016048c0a580108007001c0068345000600041c38007001600140068497002605ac28c8f870b7216c425b8579025a0024056839500e5004e003800d0689001e0058007048e004c04180068027000c5ce40078016) (ReplayFast.packedGroup 0 0x3800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22728 : (runProg 6 (evenMask 217) (s22728,get4 s22728 0) p22728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1159,(R Z5264 u56 56),Z1159,Z1159⟩,⟨(R Z2098 u72 72),(R Z5764 u56 56),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z3065,(R Z7251 u74 74),Z3065,Z3065⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4668 u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1322,Z5374,Z1322,Z1322⟩,⟨(R u45 Z2331 45),(R (R Z5870 u56 56) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z7511,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4975 u56 56) u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u94 (R u78 Z1559 78) 94),(R Z5484 u56 56),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u49 Z2588 49),Z6526,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7753,Z3639,Z3639⟩⟩,⟨⟨Z1021,(R (R Z5045 u76 76) u126 126),Z1021,Z1021⟩,⟨Z1862,(R (R (R Z5647 u56 56) u90 90) u124 124),Z1862,Z1862⟩,⟨Z2831,Z6871,Z2831,Z2831⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4452 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u95 95),(R Z5282 u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5784 u56 56) u126 126),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u109 Z3150 109),Z7407,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4716 u56 56) u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1395,(R (R Z5412 u56 56) u124 124),Z1395,Z1395⟩,⟨(R Z2482 u110 110),(R Z6227 u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3495,(R Z7589 u95 95),Z3495,Z3495⟩⟩,⟨⟨Z908,(R Z4992 u76 76),Z908,Z908⟩,⟨Z1589,(R Z5516 u90 90),Z1589,Z1589⟩,⟨Z2673,Z6736,Z2673,Z2673⟩,⟨Z3710,Z7832,Z3710,Z3710⟩⟩,⟨⟨Z1039,Z5202,Z1039,Z1039⟩,⟨(R u109 Z1924 109),(R Z5684 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2880,Z7127,Z2880,Z2880⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4516,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1234,(R Z5301 u126 126),Z1234,Z1234⟩,⟨(R u107 Z2234 107),(R Z5816 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,Z7432,Z3237,Z3237⟩⟩,⟨⟨Z483,(R Z4932 u76 76),Z483,Z483⟩,⟨Z1425,Z5430,Z1425,Z1425⟩,⟨(R u113 Z2512 113),Z6342,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,Z7639,Z3545,Z3545⟩⟩,⟨⟨Z971,(R Z5011 u76 76),Z971,Z971⟩,⟨(R u94 Z1666 94),(R (R Z5581 u56 56) u124 124),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u113 Z2719 113),Z6791,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩,⟨⟨Z1099,Z5221,Z1099,Z1099⟩,⟨Z1996,(R (R Z5705 u124 124) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2924 113),(R (R Z7194 u74 74) u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4204 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4580 u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1279,Z5322,Z1279,Z1279⟩,⟨(R u43 Z2252 43),(R Z5854 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3283,(R Z7464 u95 95),Z3283,Z3283⟩⟩,⟨⟨(R u45 Z634 45),(R Z4955 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5452 u126 126),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2531 49),Z6438,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3582,Z7683,Z3582,Z3582⟩⟩,⟨⟨Z998,(R Z5028 u76 76),Z998,Z998⟩,⟨Z1779,(R (R Z5615 u90 90) u126 126),Z1779,Z1779⟩,⟨(R Z2785 u126 126),Z6828,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3818⟩,⟨⟨(R u94 Z1136 94),(R (R Z5243 u56 56) u90 90),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u8 Z2053 8),Z5742,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7227 u74 74),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4404,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1166,Z5269,Z1166,Z1166⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5771 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3074,(R (R Z7265 u74 74) u95 95),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z308 8),(R Z4684 u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1330 u30 30),(R Z5379 u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2337 45),Z6006,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3417,Z7530,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4980 u76 76) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,(R Z5495 u56 56),Z1575,Z1575⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3656,Z7764,Z3656,Z3656⟩⟩,⟨⟨Z1025,(R (R Z5049 u76 76) u126 126),Z1025,Z1025⟩,⟨Z1876,(R (R Z5651 u90 90) u124 124),Z1876,Z1876⟩,⟨Z2839,Z6879,Z2839,Z2839⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4464 u90 90) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,Z5286,Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R Z5788 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3179,Z7413,Z3179,Z3179⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4732 u126 126),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1411 u95 95),(R Z5416 u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R Z2486 u80 80),Z6298,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3501,Z7595,Z3501,Z3501⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4999 u76 76) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1593,Z5537,Z1593,Z1593⟩,⟨(R Z2679 u124 124),Z6743,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3716,Z7851,Z3716,Z3716⟩⟩,⟨⟨Z1044,(R Z5206 u126 126),Z1044,Z1044⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨Z2884,(R Z7150 u95 95),Z2884,Z2884⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,(R Z5305 u126 126),Z1245,Z1245⟩,⟨(R u107 Z2239 107),(R Z5826 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3262 u95 95),Z7438,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4936 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1429,(R Z5437 u90 90),Z1429,Z1429⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3557,Z7645,Z3557,Z3557⟩⟩,⟨⟨Z985,(R Z5015 u76 76),Z985,Z985⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5586 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2731,Z6800,Z2731,Z2731⟩,Z3769⟩,⟨⟨(R (R Z1121 u6 6) u30 30),Z5229,(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨Z2021,(R Z5713 u56 56),Z2021,Z2021⟩,⟨Z2942,(R Z7200 u74 74),Z2942,Z2942⟩,Z4220⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4588,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),Z5328,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2297 45),(R (R Z5858 u56 56) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3310,Z7477,Z3310,Z3310⟩⟩,⟨⟨Z750,(R Z4959 u76 76),Z750,Z750⟩,⟨Z1480,(R Z5462 u126 126),Z1480,Z1480⟩,⟨(R u113 Z2551 113),Z6448,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3593,Z7691,Z3593,Z3593⟩⟩,⟨⟨Z1002,(R (R Z5033 u76 76) u124 124),Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R Z5627 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2804,(R Z6840 u95 95),Z2804,Z2804⟩,Z3830⟩,⟨⟨(R u70 Z1140 70),Z5247,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u8 Z2062 8),Z5746,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2999,(R Z7232 u74 74),Z2999,Z2999⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,(R Z5273 u56 56),Z1178,Z1178⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5776 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3078,(R Z7288 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z341,(R Z4696 u56 56),Z341,Z341⟩,⟨Z1362,(R Z5393 u56 56),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6165,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3462,(R Z7570 u95 95),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4984 u76 76) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1581,(R Z5500 u124 124),Z1581,Z1581⟩,⟨Z2626,(R Z6625 u95 95),Z2626,Z2626⟩,⟨Z3677,(R Z7801 u95 95),Z3677,Z3677⟩⟩,⟨⟨Z1029,(R (R Z5053 u56 56) u76 76),Z1029,Z1029⟩,⟨Z1885,(R Z5660 u124 124),Z1885,Z1885⟩,⟨Z2870,Z7076,Z2870,Z2870⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1207 8),Z5291,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u43 Z2225 43),Z5801,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3183 u30 30),Z7421,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R Z4924 u76 76) u90 90),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1415,Z5422,Z1415,Z1415⟩,⟨(R u49 Z2499 49),Z6306,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3519,Z7618,Z3519,Z3519⟩⟩,⟨⟨Z936,(R Z5003 u76 76),Z936,Z936⟩,⟨(R u16 Z1631 16),(R Z5549 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2687 49),(R Z6758 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3724⟩,⟨⟨Z1068,Z5213,Z1068,Z1068⟩,⟨(R Z1969 u6 6),Z5697,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2888,Z7161,Z2888,Z2888⟩,(R (R Z4108 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4556,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1252 u72 72),(R Z5309 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u43 Z2243 43),(R (R Z5833 u56 56) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3267,(R Z7445 u95 95),Z3267,Z3267⟩⟩,⟨⟨(R u107 Z556 107),(R Z4946 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1433,(R (R Z5441 u90 90) u126 126),Z1433,Z1433⟩,⟨(R u113 Z2521 113),Z6406,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,Z7651,Z3569,Z3569⟩⟩,⟨⟨Z990,(R (R Z5019 u76 76) u126 126),Z990,Z990⟩,⟨Z1742,(R (R Z5595 u90 90) u124 124),Z1742,Z1742⟩,⟨(R Z2755 u56 56),(R Z6810 u95 95),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3794⟩,⟨⟨(R u94 Z1126 94),(R Z5235 u90 90),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2043,Z5726,Z2043,Z2043⟩,⟨Z2958,(R Z7216 u74 74),Z2958,Z2958⟩,Z4236⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4630,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1306,(R Z5346 u90 90),Z1306,Z1306⟩,⟨(R u45 Z2311 45),(R Z5862 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3314 u126 126),Z7484,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z4963 u76 76) u124 124),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R Z1490 u30 30),Z5467,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2555 113),Z6468,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3608,Z7696,Z3608,Z3608⟩⟩,⟨⟨Z1006,(R Z5037 u76 76),Z1006,Z1006⟩,⟨Z1840,(R (R Z5639 u56 56) u90 90),Z1840,Z1840⟩,⟨Z2817,Z6846,Z2817,Z2817⟩,Z3859⟩,⟨⟨Z1150,(R Z5254 u56 56),Z1150,Z1150⟩,⟨Z2078,(R (R Z5750 u124 124) u126 126),Z2078,Z2078⟩,⟨(R u43 Z3018 43),(R Z7237 u74 74),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4306 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4430 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1186,Z5278,Z1186,Z1186⟩,⟨Z2177,(R Z5780 u124 124),Z2177,Z2177⟩,⟨(R u45 Z3121 45),Z7399,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4704 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1383,(R Z5408 u56 56),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6188 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,(R Z7580 u95 95),Z3488,Z3488⟩⟩,⟨⟨Z904,(R (R (R Z4988 u76 76) u90 90) u124 124),Z904,Z904⟩,⟨Z1585,(R Z5505 u56 56),Z1585,Z1585⟩,⟨(R Z2651 u56 56),Z6696,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3684,(R Z7817 u95 95),Z3684,Z3684⟩⟩,⟨⟨Z1033,Z5193,Z1033,Z1033⟩,⟨Z1889,(R Z5670 u126 126),Z1889,Z1889⟩,⟨Z2875,Z7090,Z2875,Z2875⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4500 u56 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1223 u56 56),(R Z5296 u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2229 107),(R (R Z5811 u56 56) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3229,(R Z7426 u95 95),Z3229,Z3229⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4928 u76 76),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1420,Z5426,Z1420,Z1420⟩,⟨(R u113 Z2508 113),Z6324,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7629,Z3527,Z3527⟩⟩,⟨⟨Z959,(R Z5007 u76 76),Z959,Z959⟩,⟨(R u16 Z1635 16),(R Z5577 u56 56),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2712 113),Z6781,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨Z1093,Z5217,Z1093,Z1093⟩,⟨(R u70 Z1982 70),Z5701,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2892,(R Z7189 u74 74),Z2892,Z2892⟩,(R (R Z4112 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4570,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1258,(R Z5314 u90 90),Z1258,Z1258⟩,⟨(R u43 Z2248 43),(R Z5843 u56 56),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3274,Z7449,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4950 u76 76) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1439,Z5447,Z1439,Z1439⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,Z7668,Z3575,Z3575⟩⟩,⟨⟨Z994,(R Z5023 u76 76),Z994,Z994⟩,⟨Z1768,(R Z5611 u90 90),Z1768,Z1768⟩,⟨Z2772,(R Z6821 u95 95),Z2772,Z2772⟩,Z3810⟩,⟨⟨(R u70 Z1131 70),(R Z5239 u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨Z2965,(R Z7222 u74 74),Z2965,Z2965⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,Z5362,Z1315,Z1315⟩,⟨(R u109 Z2323 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,Z7500,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4967 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1510,(R Z5471 u126 126),Z1510,Z1510⟩,⟨Z2574,Z6487,Z2574,Z2574⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩,⟨⟨Z1016,(R Z5041 u76 76),Z1016,Z1016⟩,⟨Z1853,(R (R Z5643 u56 56) u90 90),Z1853,Z1853⟩,⟨Z2821,Z6863,Z2821,Z2821⟩,Z3864⟩,⟨⟨Z1154,Z5258,Z1154,Z1154⟩,⟨Z2086,(R Z5758 u124 124),Z2086,Z2086⟩,⟨(R u107 Z3042 107),(R Z7244 u74 74),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4356 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4396,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1162,(R Z5265 u124 124),Z1162,Z1162⟩,⟨(R Z2099 u72 72),(R Z5765 u124 124),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z3067,(R Z7253 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4672,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1323,Z5375,Z1323,Z1323⟩,⟨(R u45 Z2332 45),(R (R Z5871 u56 56) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,(R Z7514 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4976 u76 76) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(R Z5485 u124 124),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u113 Z2602 113),Z6532,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩,⟨⟨Z1022,(R Z5046 u76 76),Z1022,Z1022⟩,⟨Z1864,(R (R (R Z5648 u56 56) u90 90) u126 126),Z1864,Z1864⟩,⟨Z2833,Z6872,Z2833,Z2833⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4458 u90 90) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u95 95),(R Z5283 u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5785 u56 56),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u109 Z3151 109),Z7410,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4720 u56 56),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1407 u95 95),(R (R Z5413 u56 56) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6228 u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3496,Z7590,Z3496,Z3496⟩⟩,⟨⟨Z922,(R Z4996 u76 76),Z922,Z922⟩,⟨Z1590,(R (R Z5519 u90 90) u126 126),Z1590,Z1590⟩,⟨(R Z2675 u124 124),Z6738,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3712,Z7833,Z3712,Z3712⟩⟩,⟨⟨Z1040,Z5203,Z1040,Z1040⟩,⟨Z1939,Z5686,Z1939,Z1939⟩,⟨Z2881,Z7131,Z2881,Z2881⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1236,Z5302,Z1236,Z1236⟩,⟨(R u107 Z2236 107),(R Z5819 u56 56),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3258,Z7433,Z3258,Z3258⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4933 u56 56) u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1426,(R Z5431 u90 90),Z1426,Z1426⟩,⟨(R u113 Z2513 113),Z6344,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,Z7641,Z3546,Z3546⟩⟩,⟨⟨Z982,(R Z5012 u76 76),Z982,Z982⟩,⟨Z1669,(R (R Z5582 u56 56) u126 126),Z1669,Z1669⟩,⟨(R u113 Z2720 113),Z6792,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩,⟨⟨Z1102,Z5225,Z1102,Z1102⟩,⟨Z2017,(R Z5706 u124 124),Z2017,Z2017⟩,⟨(R u113 Z2928 113),(R Z7195 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4212⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4582 u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1280,(R Z5324 u124 124),Z1280,Z1280⟩,⟨(R u107 Z2269 107),(R Z5855 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3298,(R Z7466 u95 95),Z3298,Z3298⟩⟩,⟨⟨(R u45 Z638 45),(R Z4956 u76 76),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5459,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2532 49),Z6442,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3585,Z7684,Z3585,Z3585⟩⟩,⟨⟨Z999,(R Z5029 u76 76),Z999,Z999⟩,⟨Z1780,(R Z5616 u90 90),Z1780,Z1780⟩,⟨(R Z2786 u126 126),Z6833,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3820⟩,⟨⟨(R u70 Z1137 70),(R (R Z5244 u90 90) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u8 Z2056 8),(R Z5743 u56 56),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7228 u74 74),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4408 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1172,Z5270,Z1172,Z1172⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5772 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3075,(R (R Z7270 u74 74) u95 95),Z3075,Z3075⟩⟩,⟨⟨(R u8 Z309 8),(R Z4688 u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1333 u30 30),(R Z5380 u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6008,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3432,Z7552,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4981 u76 76) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,(R Z5496 u124 124),Z1576,Z1576⟩,⟨(R u113 Z2614 113),Z6562,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3671,Z7765,Z3671,Z3671⟩⟩,⟨⟨Z1026,(R Z5050 u76 76),Z1026,Z1026⟩,⟨Z1877,(R (R Z5652 u90 90) u126 126),Z1877,Z1877⟩,⟨Z2867,Z6883,Z2867,Z2867⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,(R Z5288 u56 56),Z1202,Z1202⟩,⟨(R u43 Z2214 43),Z5790,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3180 u30 30),(R Z7415 u95 95),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4921 u76 76),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1412 u95 95),(R Z5417 u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u49 Z2490 49),Z6300,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,Z7596,Z3503,Z3503⟩⟩,⟨⟨Z932,(R (R Z5000 u76 76) u126 126),Z932,Z932⟩,⟨Z1598,(R Z5539 u124 124),Z1598,Z1598⟩,⟨(R Z2680 u124 124),Z6745,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3719⟩,⟨⟨Z1063,Z5208,Z1063,Z1063⟩,⟨Z1964,(R Z5694 u56 56),Z1964,Z1964⟩,⟨Z2885,Z7152,Z2885,Z2885⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4540 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1248 u72 72),Z5306,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u107 Z2240 107),Z5827,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3263 u95 95),Z7440,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4937 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,(R Z5438 u90 90),Z1430,Z1430⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,Z7647,Z3559,Z3559⟩⟩,⟨⟨Z986,(R Z5016 u76 76),Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5588 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2734,Z6801,Z2734,Z2734⟩,Z3773⟩,⟨⟨(R u94 Z1123 94),Z5230,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2026,(R Z5714 u124 124),Z2026,Z2026⟩,⟨Z2946,(R Z7201 u74 74),Z2946,Z2946⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1302 u90 90),Z5329,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2300 45),(R Z5859 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7478,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R Z4960 u76 76),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R Z1487 u30 30),Z5464,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2552 113),Z6450,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,Z7692,Z3595,Z3595⟩⟩,⟨⟨Z1003,(R (R Z5034 u76 76) u126 126),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R (R Z5629 u90 90) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2807,Z6842,Z2807,Z2807⟩,Z3847⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),Z5248,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨(R u8 Z2064 8),(R (R Z5747 u56 56) u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u43 Z3005 43),(R Z7233 u74 74),(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4422 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1180,(R Z5274 u124 124),Z1180,Z1180⟩,⟨Z2155,(R Z5777 u126 126),Z2155,Z2155⟩,⟨Z3105,(R Z7289 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z344,(R Z4698 u124 124),Z344,Z344⟩,⟨Z1365,(R Z5400 u124 124),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6174 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3463,Z7576,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4985 u76 76) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z5501 u126 126),Z1582,Z1582⟩,⟨Z2628,Z6693,Z2628,Z2628⟩,⟨Z3680,(R Z7802 u95 95),Z3680,Z3680⟩⟩,⟨⟨Z1030,(R (R (R Z5054 u76 76) u124 124) u126 126),Z1030,Z1030⟩,⟨Z1886,Z5666,Z1886,Z1886⟩,⟨Z2871,Z7077,Z2871,Z2871⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4494,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1209 8),Z5292,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2226 107),(R Z5805 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3184 u30 30),Z7422,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z406,(R Z4925 u76 76),Z406,Z406⟩,⟨Z1416,Z5423,Z1416,Z1416⟩,⟨(R u49 Z2505 49),Z6308,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,Z7621,Z3521,Z3521⟩⟩,⟨⟨Z941,(R Z5004 u76 76),Z941,Z941⟩,⟨Z1632,Z5554,Z1632,Z1632⟩,⟨(R u49 Z2688 49),(R Z6760 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3733⟩,⟨⟨Z1089,Z5214,Z1089,Z1089⟩,⟨(R u70 Z1973 70),(R Z5698 u56 56),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2889,Z7163,Z2889,Z2889⟩,(R (R Z4109 u76 76) u124 124)⟩⟩,⟨⟨⟨Z141,Z4560,Z141,Z141⟩,⟨(R Z1253 u72 72),(R (R Z5310 u124 124) u126 126),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2244 43),(R (R Z5835 u124 124) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3268,Z7446,Z3268,Z3268⟩⟩,⟨⟨(R u107 Z557 107),(R Z4947 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1434,(R Z5442 u90 90),Z1434,Z1434⟩,⟨Z2522,Z6410,Z2522,Z2522⟩,⟨Z3570,(R Z7663 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z991,(R Z5020 u76 76),Z991,Z991⟩,⟨Z1754,(R Z5597 u90 90),Z1754,Z1754⟩,⟨(R Z2756 u56 56),Z6812,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3797⟩,⟨⟨(R u70 Z1127 70),(R Z5236 u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2044,(R Z5728 u56 56),Z2044,Z2044⟩,⟨Z2959,(R Z7217 u74 74),Z2959,Z2959⟩,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4632,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1309,(R (R Z5349 u90 90) u124 124),Z1309,Z1309⟩,⟨(R u45 Z2312 45),(R (R Z5863 u56 56) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7485,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4964 u76 76) u126 126),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u94 Z1497 94),Z5468,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2556 113),Z6476,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3609,(R Z7710 u95 95),Z3609,Z3609⟩⟩,⟨⟨Z1007,(R (R Z5038 u56 56) u76 76),Z1007,Z1007⟩,⟨Z1841,(R (R Z5640 u90 90) u124 124),Z1841,Z1841⟩,⟨Z2818,Z6847,Z2818,Z2818⟩,Z3860⟩,⟨⟨Z1151,(R Z5255 u124 124),Z1151,Z1151⟩,⟨Z2080,(R Z5751 u124 124),Z2080,Z2080⟩,⟨(R u43 Z3019 43),(R Z7238 u74 74),(R u43 Z3019 43),(R u43 Z3019 43)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4444 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨Z2178,(R Z5781 u126 126),Z2178,Z2178⟩,⟨(R u109 Z3143 109),Z7401,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z349 u72 72),Z4706,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1388,(R Z5409 u124 124),Z1388,Z1388⟩,⟨Z2435,(R Z6196 u74 74),Z2435,Z2435⟩,⟨Z3489,Z7583,Z3489,Z3489⟩⟩,⟨⟨Z905,(R (R (R Z4989 u76 76) u90 90) u126 126),Z905,Z905⟩,⟨Z1586,(R (R Z5506 u124 124) u126 126),Z1586,Z1586⟩,⟨Z2652,Z6709,Z2652,Z2652⟩,⟨Z3688,Z7819,Z3688,Z3688⟩⟩,⟨⟨Z1035,Z5197,Z1035,Z1035⟩,⟨Z1890,Z5671,Z1890,Z1890⟩,⟨Z2876,Z7101,Z2876,Z2876⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4502 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1229,Z5298,Z1229,Z1229⟩,⟨(R u107 Z2230 107),(R (R Z5812 u56 56) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3232,Z7427,Z3232,Z3232⟩⟩,⟨⟨Z469,(R Z4929 u76 76),Z469,Z469⟩,⟨Z1422,(R Z5427 u56 56),Z1422,Z1422⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7632,Z3531,Z3531⟩⟩,⟨⟨Z960,(R (R Z5008 u56 56) u76 76),Z960,Z960⟩,⟨(R Z1647 u30 30),(R Z5578 u124 124),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2713 113),Z6783,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨Z1094,(R Z5218 u56 56),Z1094,Z1094⟩,⟨(R u70 Z1985 70),(R (R Z5702 u56 56) u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2893,(R Z7190 u74 74),Z2893,Z2893⟩,(R (R Z4114 u76 76) u126 126)⟩⟩,⟨⟨⟨Z165,Z4572,Z165,Z165⟩,⟨Z1275,Z5315,Z1275,Z1275⟩,⟨(R u43 Z2249 43),(R (R Z5848 u56 56) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3276,Z7450,Z3276,Z3276⟩⟩,⟨⟨Z579,(R Z4952 u76 76),Z579,Z579⟩,⟨Z1444,Z5448,Z1444,Z1444⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,Z7671,Z3578,Z3578⟩⟩,⟨⟨Z995,(R (R Z5025 u56 56) u76 76),Z995,Z995⟩,⟨Z1771,(R Z5612 u90 90),Z1771,Z1771⟩,⟨(R Z2781 u126 126),Z6823,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3811⟩,⟨⟨(R u94 Z1132 94),(R Z5240 u90 90),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2049,(R Z5739 u56 56),Z2049,Z2049⟩,⟨Z2970,(R Z7223 u74 74),Z2970,Z2970⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z4656,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1316,(R Z5370 u124 124),Z1316,Z1316⟩,⟨(R u109 Z2325 109),(R Z5867 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,Z7501,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4969 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R (R Z1518 u77 77) u95 95),Z5472,(R (R Z1518 u77 77) u95 95),(R (R Z1518 u77 77) u95 95)⟩,⟨Z2575,Z6488,Z2575,Z2575⟩,⟨Z3632,Z7732,Z3632,Z3632⟩⟩,⟨⟨Z1017,(R Z5042 u76 76),Z1017,Z1017⟩,⟨Z1856,(R (R Z5644 u90 90) u124 124),Z1856,Z1856⟩,⟨Z2822,Z6867,Z2822,Z2822⟩,Z3866⟩,⟨⟨Z1155,Z5259,Z1155,Z1155⟩,⟨Z2087,(R Z5759 u126 126),Z2087,Z2087⟩,⟨(R u107 Z3044 107),(R Z7246 u74 74),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4370 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4400,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1163,(R Z5266 u126 126),Z1163,Z1163⟩,⟨(R Z2100 u72 72),(R Z5766 u126 126),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z3070,(R Z7255 u74 74),Z3070,Z3070⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4676,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1327,Z5376,Z1327,Z1327⟩,⟨(R u45 Z2334 45),(R (R Z5872 u124 124) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z7520,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4977 u76 76) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,(R Z5491 u124 124),Z1573,Z1573⟩,⟨(R u113 Z2603 113),(R Z6537 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3653,Z7758,Z3653,Z3653⟩⟩,⟨⟨Z1023,(R (R Z5047 u56 56) u76 76),Z1023,Z1023⟩,⟨Z1866,(R (R Z5649 u56 56) u90 90),Z1866,Z1866⟩,⟨Z2835,Z6873,Z2835,Z2835⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4460 u90 90) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1198 u95 95),Z5284,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5786 u124 124) u126 126),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R Z3153 u126 126),Z7411,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4724 u124 124) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1408 u95 95),(R Z5414 u56 56),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6232 u74 74),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3498,Z7591,Z3498,Z3498⟩⟩,⟨⟨Z925,(R Z4997 u76 76),Z925,Z925⟩,⟨Z1591,Z5527,Z1591,Z1591⟩,⟨(R Z2676 u124 124),(R Z6740 u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3713,Z7842,Z3713,Z3713⟩⟩,⟨⟨Z1041,(R Z5204 u56 56),Z1041,Z1041⟩,⟨Z1943,(R Z5689 u56 56),Z1943,Z1943⟩,⟨Z2882,Z7133,Z2882,Z2882⟩,(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4532,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1240,(R Z5303 u56 56),Z1240,Z1240⟩,⟨(R u107 Z2237 107),Z5823,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3260 u95 95),Z7434,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4934 u76 76) u124 124),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1427,(R Z5432 u90 90),Z1427,Z1427⟩,⟨(R u113 Z2515 113),Z6348,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,Z7642,Z3553,Z3553⟩⟩,⟨⟨Z983,(R Z5013 u76 76),Z983,Z983⟩,⟨(R (R Z1676 u80 80) u95 95),(R (R Z5584 u124 124) u126 126),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2725 113),Z6794,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3765⟩,⟨⟨Z1108,Z5226,Z1108,Z1108⟩,⟨Z2018,Z5709,Z2018,Z2018⟩,⟨(R u113 Z2934 113),(R Z7196 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4214⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4584 u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1293,(R Z5325 u126 126),Z1293,Z1293⟩,⟨(R u107 Z2270 107),Z5856,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3299,Z7472,Z3299,Z3299⟩⟩,⟨⟨Z724,(R Z4957 u76 76),Z724,Z724⟩,⟨Z1466,(R Z5460 u56 56),Z1466,Z1466⟩,⟨(R u113 Z2549 113),Z6444,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7687,Z3589,Z3589⟩⟩,⟨⟨Z1000,(R Z5030 u76 76),Z1000,Z1000⟩,⟨Z1781,(R Z5624 u90 90),Z1781,Z1781⟩,⟨Z2787,Z6837,Z2787,Z2787⟩,Z3821⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z5245 u90 90) u126 126),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R u8 Z2058 8),(R Z5744 u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7230 u74 74) u95 95),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4412 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1175,Z5271,Z1175,Z1175⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5773,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3076,(R Z7281 u74 74),Z3076,Z3076⟩⟩,⟨⟨(R u8 Z310 8),Z4692,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6118,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4982 u76 76) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z5498,Z1579,Z1579⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7768,Z3672,Z3672⟩⟩,⟨⟨Z1027,(R (R (R Z5051 u56 56) u76 76) u124 124),Z1027,Z1027⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨Z2868,(R Z7051 u74 74),Z2868,Z2868⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4474,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1203,(R Z5289 u124 124),Z1203,Z1203⟩,⟨(R u43 Z2222 43),(R Z5792 u56 56),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3181 u30 30),Z7418,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4922 u76 76),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1413,(R Z5418 u90 90),Z1413,Z1413⟩,⟨(R u49 Z2495 49),Z6302,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R Z7608 u95 95),Z3506,Z3506⟩⟩,⟨⟨(R Z933 u90 90),(R Z5001 u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1625,Z5544,Z1625,Z1625⟩,⟨Z2681,Z6746,Z2681,Z2681⟩,Z3721⟩,⟨⟨Z1064,Z5210,Z1064,Z1064⟩,⟨(R Z1965 u6 6),(R Z5695 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2886,Z7159,Z2886,Z2886⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4544 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1250 u72 72),(R (R Z5307 u56 56) u124 124),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u107 Z2241 107),(R Z5828 u56 56),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3264,Z7442,Z3264,Z3264⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4939 u76 76) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1431,(R (R Z5439 u56 56) u90 90),Z1431,Z1431⟩,⟨(R u113 Z2519 113),Z6402,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,Z7648,Z3563,Z3563⟩⟩,⟨⟨Z988,(R (R Z5017 u56 56) u76 76),Z988,Z988⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5593 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2744,Z6805,Z2744,Z2744⟩,Z3774⟩,⟨⟨(R u70 Z1124 70),(R Z5232 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2032,(R Z5715 u126 126),Z2032,Z2032⟩,⟨Z2947,(R Z7213 u74 74),Z2947,Z2947⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4604,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1304 u90 90),Z5339,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2301 45),(R (R Z5860 u124 124) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7479,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R Z4961 u76 76),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨(R Z1488 u30 30),Z5465,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2553 113),Z6456,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z7693,Z3596,Z3596⟩⟩,⟨⟨Z1004,(R Z5035 u76 76),Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R Z5631 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2809 u56 56),Z6843,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3854⟩,⟨⟨Z1148,Z5252,Z1148,Z1148⟩,⟨(R u8 Z2067 8),(R (R Z5748 u56 56) u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u43 Z3009 43),(R Z7234 u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4424 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,(R Z5275 u126 126),Z1181,Z1181⟩,⟨Z2175,Z5778,Z2175,Z2175⟩,⟨(R u45 Z3108 45),(R Z7292 u74 74),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z346,(R Z4700 u124 124),Z346,Z346⟩,⟨Z1371,(R Z5404 u56 56),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6176 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3464,Z7577,Z3464,Z3464⟩⟩,⟨⟨Z883,(R (R Z4986 u76 76) u90 90),Z883,Z883⟩,⟨Z1583,Z5502,Z1583,Z1583⟩,⟨Z2648,Z6694,Z2648,Z2648⟩,⟨Z3682,(R Z7810 u95 95),Z3682,Z3682⟩⟩,⟨⟨Z1031,(R (R Z5055 u76 76) u124 124),Z1031,Z1031⟩,⟨Z1887,(R Z5668 u56 56),Z1887,Z1887⟩,⟨Z2872,Z7081,Z2872,Z2872⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1213 8),Z5293,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2227 107),Z5806,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3211,Z7423,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),(R Z4926 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1417,Z5424,Z1417,Z1417⟩,⟨(R u113 Z2506 113),Z6310,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3522,Z7625,Z3522,Z3522⟩⟩,⟨⟨Z957,(R Z5005 u76 76),Z957,Z957⟩,⟨(R u16 Z1633 16),Z5558,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2694 49),(R Z6763 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3735⟩,⟨⟨Z1090,Z5215,Z1090,Z1090⟩,⟨(R u70 Z1976 70),(R Z5699 u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2890,Z7165,Z2890,Z2890⟩,(R (R Z4110 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4564,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1254,(R Z5311 u124 124),Z1254,Z1254⟩,⟨(R u43 Z2245 43),(R Z5837 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3270,Z7447,Z3270,Z3270⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4948 u56 56) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1435,Z5445,Z1435,Z1435⟩,⟨(R u49 Z2523 49),(R Z6418 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7665 u95 95),Z3572,Z3572⟩⟩,⟨⟨Z992,(R Z5021 u76 76),Z992,Z992⟩,⟨Z1755,(R Z5603 u90 90),Z1755,Z1755⟩,⟨(R Z2757 u56 56),Z6816,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3799⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R Z5237 u90 90),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z2046,(R Z5729 u124 124),Z2046,Z2046⟩,⟨Z2962,(R Z7220 u74 74),Z2962,Z2962⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4636 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,Z5352,Z1310,Z1310⟩,⟨(R u109 Z2319 109),(R (R Z5864 u56 56) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7488,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z783 16),(R Z4965 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1499 94),(R Z5469 u56 56),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u113 Z2557 113),Z6480,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,Z7721,Z3613,Z3613⟩⟩,⟨⟨Z1008,(R (R Z5039 u76 76) u124 124),Z1008,Z1008⟩,⟨Z1847,(R (R Z5641 u90 90) u126 126),Z1847,Z1847⟩,⟨Z2819,(R Z6856 u95 95),Z2819,Z2819⟩,Z3861⟩,⟨⟨Z1152,(R Z5256 u126 126),Z1152,Z1152⟩,⟨Z2081,(R Z5752 u126 126),Z2081,Z2081⟩,⟨(R u107 Z3037 107),(R (R Z7240 u74 74) u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4448 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,Z5280,Z1190,Z1190⟩,⟨Z2179,Z5782,Z2179,Z2179⟩,⟨(R u109 Z3145 109),Z7405,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z350 u72 72),Z4708,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1389,(R Z5410 u126 126),Z1389,Z1389⟩,⟨(R u16 Z2455 16),(R Z6218 u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩,⟨⟨Z906,(R (R Z4990 u76 76) u90 90),Z906,Z906⟩,⟨Z1587,(R Z5507 u124 124),Z1587,Z1587⟩,⟨Z2661,Z6712,Z2661,Z2661⟩,⟨Z3707,Z7821,Z3707,Z3707⟩⟩,⟨⟨Z1036,Z5198,Z1036,Z1036⟩,⟨(R u45 Z1892 45),(R Z5677 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2877,Z7102,Z2877,Z2877⟩,(R (R Z4070 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4506 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1231,(R Z5299 u56 56),Z1231,Z1231⟩,⟨(R u107 Z2232 107),(R Z5813 u56 56),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3234,Z7429,Z3234,Z3234⟩⟩,⟨⟨Z475,(R Z4930 u76 76),Z475,Z475⟩,⟨Z1423,(R Z5428 u124 124),Z1423,Z1423⟩,⟨(R u113 Z2510 113),Z6334,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,Z7633,Z3536,Z3536⟩⟩,⟨⟨Z962,(R (R Z5009 u76 76) u124 124),Z962,Z962⟩,⟨(R u94 Z1662 94),(R Z5579 u126 126),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2714 113),Z6787,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨Z1095,(R Z5219 u124 124),Z1095,Z1095⟩,⟨(R u70 Z1988 70),(R (R Z5703 u56 56) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2902 49),(R Z7191 u74 74),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4116 u76 76) u126 126)⟩⟩,⟨⟨⟨Z177,(R Z4576 u56 56),Z177,Z177⟩,⟨Z1276,Z5316,Z1276,Z1276⟩,⟨(R u43 Z2250 43),(R (R Z5850 u124 124) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3277,Z7451,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4953 u76 76) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5449,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u49 Z2529 49),Z6434,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3579,Z7676,Z3579,Z3579⟩⟩,⟨⟨Z996,(R (R Z5026 u76 76) u124 124),Z996,Z996⟩,⟨Z1772,(R (R Z5613 u56 56) u90 90),Z1772,Z1772⟩,⟨(R Z2782 u126 126),Z6824,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3813⟩,⟨⟨(R u70 Z1133 70),(R Z5241 u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2050,(R Z5740 u124 124),Z2050,Z2050⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7225 u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,Z4252⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4660 u56 56),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,Z5372,Z1317,Z1317⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5868 u126 126),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3325,Z7502,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4971 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z5477 u56 56),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u49 Z2576 49),Z6494,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,(R Z7746 u95 95),Z3633,Z3633⟩⟩,⟨⟨Z1019,(R (R Z5043 u56 56) u76 76),Z1019,Z1019⟩,⟨Z1858,(R (R Z5645 u90 90) u126 126),Z1858,Z1858⟩,⟨Z2823,Z6869,Z2823,Z2823⟩,Z3868⟩,⟨⟨Z1156,Z5262,Z1156,Z1156⟩,⟨Z2089,Z5760,Z2089,Z2089⟩,⟨(R u107 Z3045 107),(R Z7247 u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4402,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1165,Z5268,Z1165,Z1165⟩,⟨(R Z2101 u72 72),Z5767,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z3073,(R Z7256 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z300,(R Z4680 u56 56),Z300,Z300⟩,⟨(R Z1329 u30 30),Z5377,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2335 45),Z5978,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3413,Z7526,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4979 u76 76) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z5494,Z1574,Z1574⟩,⟨(R u113 Z2604 113),Z6552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3654,Z7762,Z3654,Z3654⟩⟩,⟨⟨Z1024,(R (R Z5048 u76 76) u124 124),Z1024,Z1024⟩,⟨Z1875,(R (R (R Z5650 u90 90) u124 124) u126 126),Z1875,Z1875⟩,⟨Z2836,Z6877,Z2836,Z2836⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4462 u90 90) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1199 u95 95),Z5285,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u43 Z2211 43),(R Z5787 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3169,Z7412,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4728 u124 124),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1409 u95 95),(R (R Z5415 u124 124) u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6296,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3500,Z7593,Z3500,Z3500⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4998 u56 56) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1592,(R Z5530 u126 126),Z1592,Z1592⟩,⟨(R Z2678 u124 124),Z6742,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3715,Z7848,Z3715,Z3715⟩⟩,⟨⟨Z1042,(R Z5205 u124 124),Z1042,Z1042⟩,⟨Z1949,(R Z5690 u124 124),Z1949,Z1949⟩,⟨Z2883,Z7135,Z2883,Z2883⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4534,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1242,(R Z5304 u124 124),Z1242,Z1242⟩,⟨(R u107 Z2238 107),(R Z5825 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3261 u95 95),(R Z7436 u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4935 u76 76) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1428,(R Z5433 u90 90),Z1428,Z1428⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3555,(R Z7644 u95 95),Z3555,Z3555⟩⟩,⟨⟨Z984,(R Z5014 u76 76),Z984,Z984⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5585 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2726 113),Z6796,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3767⟩,⟨⟨(R (R Z1119 u6 6) u30 30),Z5227,(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨Z2020,Z5711,Z2020,Z2020⟩,⟨(R u113 Z2937 113),(R Z7198 u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4216⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4586,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1299,Z5326,Z1299,Z1299⟩,⟨(R u107 Z2273 107),(R (R Z5857 u56 56) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3300,Z7474,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z732 16),(R Z4958 u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1477,(R Z5461 u124 124),Z1477,Z1477⟩,⟨(R u113 Z2550 113),Z6446,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z7689 u95 95),Z3591,Z3591⟩⟩,⟨⟨Z1001,(R (R Z5032 u56 56) u76 76),Z1001,Z1001⟩,⟨Z1782,(R Z5626 u90 90),Z1782,Z1782⟩,⟨Z2801,Z6838,Z2801,Z2801⟩,Z3823⟩,⟨⟨(R u94 Z1139 94),(R Z5246 u90 90),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2060,(R Z5745 u126 126),Z2060,Z2060⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7231 u74 74),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,Z4273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4416 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1177,Z5272,Z1177,Z1177⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5774,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3077,(R Z7282 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z320,(R Z4694 u56 56),Z320,Z320⟩,⟨Z1361,(R Z5387 u124 124),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6161,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3439,Z7568,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4983 u76 76) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,(R Z5499 u56 56),Z1580,Z1580⟩,⟨(R u113 Z2617 113),Z6568,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,(R Z7798 u95 95),Z3675,Z3675⟩⟩,⟨⟨Z1028,(R (R (R Z5052 u56 56) u76 76) u126 126),Z1028,Z1028⟩,⟨Z1884,(R Z5659 u56 56),Z1884,Z1884⟩,⟨Z2869,(R Z7052 u74 74),Z2869,Z2869⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4476,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1204 8),(R Z5290 u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u43 Z2224 43),(R Z5798 u56 56),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3182 u30 30),Z7419,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4923 u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1414,Z5419,Z1414,Z1414⟩,⟨(R u49 Z2496 49),Z6304,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3517,(R Z7611 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R Z934 u90 90),(R Z5002 u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1630,(R Z5548 u124 124),Z1630,Z1630⟩,⟨(R u49 Z2682 49),(R Z6749 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3722⟩,⟨⟨Z1065,Z5212,Z1065,Z1065⟩,⟨(R Z1967 u6 6),(R Z5696 u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2887,Z7160,Z2887,Z2887⟩,(R (R Z4106 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4548 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1251 u72 72),(R (R Z5308 u56 56) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2242,(R (R Z5832 u56 56) u124 124),Z2242,Z2242⟩,⟨Z3265,Z7443,Z3265,Z3265⟩⟩,⟨⟨(R u107 Z554 107),(R Z4942 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,(R (R Z5440 u90 90) u124 124),Z1432,Z1432⟩,⟨(R u113 Z2520 113),Z6404,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3566,Z7650,Z3566,Z3566⟩⟩,⟨⟨Z989,(R (R Z5018 u76 76) u124 124),Z989,Z989⟩,⟨Z1731,(R (R Z5594 u56 56) u90 90),Z1731,Z1731⟩,⟨Z2754,Z6806,Z2754,Z2754⟩,Z3793⟩,⟨⟨Z1125,(R Z5233 u126 126),Z1125,Z1125⟩,⟨Z2038,(R Z5722 u124 124),Z2038,Z2038⟩,⟨Z2953,(R Z7215 u74 74),Z2953,Z2953⟩,Z4234⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4620,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1305 u90 90),(R Z5342 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2306 45),(R Z5861 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7482,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4962 u56 56) u76 76),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R Z1489 u30 30),Z5466,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2554 113),(R Z6462 u95 95),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3606,Z7695,Z3606,Z3606⟩⟩,⟨⟨Z1005,(R Z5036 u76 76),Z1005,Z1005⟩,⟨Z1837,(R Z5638 u90 90),Z1837,Z1837⟩,⟨Z2815,Z6844,Z2815,Z2815⟩,Z3858⟩,⟨⟨Z1149,Z5253,Z1149,Z1149⟩,⟨Z2077,(R Z5749 u56 56),Z2077,Z2077⟩,⟨(R u43 Z3015 43),(R Z7236 u74 74),(R u43 Z3015 43),(R u43 Z3015 43)⟩,(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4426 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z2176,(R Z5779 u56 56),Z2176,Z2176⟩,⟨(R u45 Z3115 45),Z7398,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4702 u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1381,(R Z5405 u124 124),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6182 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3465,Z7578,Z3465,Z3465⟩⟩,⟨⟨Z894,(R (R (R Z4987 u56 56) u76 76) u90 90),Z894,Z894⟩,⟨Z1584,(R (R Z5503 u56 56) u124 124),Z1584,Z1584⟩,⟨(R Z2650 u56 56),Z6695,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3683,(R Z7813 u95 95),Z3683,Z3683⟩⟩,⟨⟨Z1032,(R (R Z5056 u76 76) u126 126),Z1032,Z1032⟩,⟨Z1888,(R Z5669 u124 124),Z1888,Z1888⟩,⟨Z2873,Z7089,Z2873,Z2873⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4498 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1215 8),(R Z5294 u56 56),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2228 107),(R Z5807 u56 56),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3220,Z7424,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z446 65),(R Z4927 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,Z5425,Z1419,Z1419⟩,⟨(R u113 Z2507 113),Z6312,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3525,Z7628,Z3525,Z3525⟩⟩,⟨⟨Z958,(R Z5006 u76 76),Z958,Z958⟩,⟨Z1634,Z5572,Z1634,Z1634⟩,⟨(R u113 Z2708 113),Z6779,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩,⟨⟨Z1091,Z5216,Z1091,Z1091⟩,⟨(R u70 Z1979 70),(R Z5700 u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2891,Z7172,Z2891,Z2891⟩,(R (R Z4111 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4568,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1255,(R Z5312 u126 126),Z1255,Z1255⟩,⟨(R u43 Z2246 43),Z5842,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3271,Z7448,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4949 u76 76) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1437,Z5446,Z1437,Z1437⟩,⟨(R u49 Z2524 49),Z6422,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R Z7666 u95 95),Z3574,Z3574⟩⟩,⟨⟨Z993,(R Z5022 u76 76),Z993,Z993⟩,⟨Z1756,(R Z5609 u90 90),Z1756,Z1756⟩,⟨Z2763,Z6819,Z2763,Z2763⟩,Z3800⟩,⟨⟨(R u94 Z1130 94),(R Z5238 u90 90),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2047,Z5731,Z2047,Z2047⟩,⟨Z2964,(R Z7221 u74 74),Z2964,Z2964⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R Z5360 u124 124),Z1311,Z1311⟩,⟨(R u109 Z2322 109),(R Z5865 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4966 u76 76) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 Z1501 94),(R Z5470 u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2558 113),Z6485,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z7728,Z3619,Z3619⟩⟩,⟨⟨Z1009,(R (R Z5040 u76 76) u126 126),Z1009,Z1009⟩,⟨Z1849,(R Z5642 u90 90),Z1849,Z1849⟩,⟨Z2820,(R Z6857 u95 95),Z2820,Z2820⟩,Z3863⟩,⟨⟨Z1153,Z5257,Z1153,Z1153⟩,⟨Z2083,Z5755,Z2083,Z2083⟩,⟨(R u107 Z3041 107),(R Z7242 u74 74),(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4450 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R Z5281 u56 56),Z1193,Z1193⟩,⟨(R Z2202 u110 110),(R (R Z5783 u56 56) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3147 109),Z7406,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z4712 u56 56) u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨Z2456,(R Z6220 u74 74),Z2456,Z2456⟩,⟨Z3493,Z7586,Z3493,Z3493⟩⟩,⟨⟨Z907,(R Z4991 u76 76),Z907,Z907⟩,⟨Z1588,(R Z5508 u126 126),Z1588,Z1588⟩,⟨Z2667,Z6735,Z2667,Z2667⟩,⟨Z3708,Z7828,Z3708,Z3708⟩⟩,⟨⟨Z1037,Z5199,Z1037,Z1037⟩,⟨(R u109 Z1918 109),Z5681,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2879,Z7116,Z2879,Z2879⟩,(R (R Z4072 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4514,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1232,(R Z5300 u124 124),Z1232,Z1232⟩,⟨(R u107 Z2233 107),(R (R Z5814 u124 124) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3235,Z7430,Z3235,Z3235⟩⟩,⟨⟨Z479,(R Z4931 u76 76),Z479,Z479⟩,⟨Z1424,(R Z5429 u126 126),Z1424,Z1424⟩,⟨(R u113 Z2511 113),Z6336,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,(R Z7635 u95 95),Z3543,Z3543⟩⟩,⟨⟨Z967,(R (R Z5010 u76 76) u126 126),Z967,Z967⟩,⟨(R u94 Z1664 94),Z5580,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2718 113),Z6788,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3760⟩,⟨⟨Z1096,(R Z5220 u126 126),Z1096,Z1096⟩,⟨(R Z1990 u110 110),(R Z5704 u56 56),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2921 113),(R Z7192 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4202 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4578 u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1278,Z5317,Z1278,Z1278⟩,⟨(R u43 Z2251 43),(R Z5853 u56 56),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3280,Z7452,Z3280,Z3280⟩⟩,⟨⟨Z589,(R Z4954 u76 76),Z589,Z589⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5451 u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2530 49),Z6436,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3581,Z7680,Z3581,Z3581⟩⟩,⟨⟨Z997,(R (R Z5027 u76 76) u126 126),Z997,Z997⟩,⟨Z1774,(R (R Z5614 u90 90) u124 124),Z1774,Z1774⟩,⟨(R Z2784 u126 126),Z6827,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3817⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(R Z5242 u90 90),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z2051,(R Z5741 u126 126),Z2051,Z2051⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7226 u74 74),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,Z4258⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4664 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1321,Z5373,Z1321,Z1321⟩,⟨(R u45 Z2330 45),(R (R (R Z5869 u56 56) u124 124) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z7507,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4974 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R Z5478 u124 124),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u49 Z2579 49),Z6518,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,(R Z7747 u95 95),Z3637,Z3637⟩⟩,⟨⟨Z1020,(R (R Z5044 u76 76) u124 124),Z1020,Z1020⟩,⟨Z1859,(R Z5646 u90 90),Z1859,Z1859⟩,⟨Z2828,Z6870,Z2828,Z2828⟩,Z3873⟩,⟨⟨Z1157,Z5263,Z1157,Z1157⟩,⟨Z2092,Z5762,Z2092,Z2092⟩,⟨Z3063,(R (R Z7249 u74 74) u95 95),Z3063,Z3063⟩,Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22728 ok22728)
