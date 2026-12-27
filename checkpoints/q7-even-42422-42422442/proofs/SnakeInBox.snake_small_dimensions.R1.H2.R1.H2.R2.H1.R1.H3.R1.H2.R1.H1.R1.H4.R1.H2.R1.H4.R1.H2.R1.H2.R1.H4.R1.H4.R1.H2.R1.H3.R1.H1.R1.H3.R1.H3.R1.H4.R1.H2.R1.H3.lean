import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s27899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517937393688) (lf 57349) (lf 57349)) (node (lf 1400999) (lf 1144026463994478620) (lf 1400999) (lf 1400999)) (node (lf 62127843434569) (lf 1071972723750453328) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 1153051260133146692) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 112163272884288) (lf 2885787659) (lf 2885787659)) (node (lf 3825524759) (lf 112155286831148) (lf 3825524759) (lf 3825524759)) (node (lf 9076798002143725928598) (lf 6789140486433576091660) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358985975)) (node (node (lf 83418980840616371454885892) (lf 112155286667280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028280) (lf 900822187572265018) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 9002749779680795328532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 10551960982613777367054) (lf 927825094175735832) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893214411) (lf 950360685840629772) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 8560054952304818077732) (lf 16577847527) (lf 16577847527)) (lf 3228003))) (node (node (node (lf 1597587) (lf 116561319460892) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 86865713922078) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573325) (lf 936836692550746120) (lf 123709085573325) (lf 123709085573325)) (lf 8523817079)) (node (node (lf 42334217707533) (lf 918844288233209928) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279119897) (lf 112158239719468) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272217) (lf 8560117989505461846028) (lf 15101272217) (lf 15101272217)) (lf 3260675)) (node (node (lf 253975) (lf 8053587984) (lf 253975) (lf 253975)) (node (lf 112713432342661) (lf 109958679560256) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1153052356423565332) (lf 876647) (lf 876647)) (lf 3440961)) (node (node (lf 15033704600) (lf 98959536521244) (lf 15033704600) (lf 15033704600)) (node (lf 100344827939109294114947084) (lf 116009618112550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 8781587017975575740452) (lf 7449960491) (lf 7449960491)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 10939269164) (lf 13221568645) (lf 13221568645)) (node (lf 3557187605) (lf 918821190502973470) (lf 3557187605) (lf 3557187605)) (node (lf 64327135043605) (lf 9002893888271801679880) (lf 64327135043605) (lf 64327135043605)) (lf 8523833459)) (node (node (lf 13892706443) (lf 123158389456992) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 837768491032854580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 1153052355886694412) (lf 2056415) (lf 2056415)) (lf 3391763)) (node (node (lf 88520954929301) (lf 711652308303462424) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893181639) (lf 1144030862041055296) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 1044928582776586282) (lf 1990819) (lf 1990819)) (lf 3375437)) (node (node (lf 15369412773) (lf 1008905279020367900) (lf 15369412773) (lf 15369412773)) (node (lf 130306960629901) (lf 1062965521542905892) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 8707718980185845383210) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 107214464221236) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702591025331) (lf 927840484519739436) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 7674512144379207122956) (lf 581655) (lf 581655)) (lf 17248985325)) (node (node (lf 10403094675) (lf 102258473926672) (lf 10403094675) (lf 10403094675)) (node (lf 4362592315) (lf 927840487338524724) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 8560226076996030562318) (lf 15101305045) (lf 15101305045)) (lf 3408159)) (node (node (lf 1946378259) (lf 837753097870065688) (lf 1946378259) (lf 1946378259)) (node (lf 99135164195684672269221896) (lf 116009215262728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1044942876427747396) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 1044936279761125512) (lf 123151745286172) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912858300559) (lf 140751649718314) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 8560226100085774745656) (lf 16040911055) (lf 16040911055)) (lf 107214866432016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966985670684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564839) (lf 113257751363612) (lf 1564839) (lf 1564839)) (node (lf 62127843434513) (lf 140753327775852) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306045013) (lf 8781713142954398154832) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11476770955) (lf 116559171977280) (lf 11476770955) (lf 11476770955)) (node (lf 11437512781245633052694) (lf 7516717100) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 8120901717) (lf 8707601870102859120652) (lf 8120901717) (lf 8120901717)) (lf 9445881521099733975230)) (node (node (lf 99516071190661) (lf 7516553232) (lf 99516071190661) (lf 99516071190661)) (node (lf 1614019) (lf 8265069188806141919290) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 9002812830075578630164) (lf 123709890896033) (lf 123709890896033)) (lf 3195187)) (node (node (lf 105014166282395) (lf 86864371630108) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893197963) (lf 950373879980359692) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 6789203550022498926628) (lf 66528037642341) (lf 66528037642341)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 13087146012) (lf 1409359877) (lf 1409359877)) (node (lf 133603213598867) (lf 954849988058644510) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322191048) (lf 7674584199774221926408) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783987)) (node (node (lf 9463480452) (lf 1144024269602144328) (lf 9463480452) (lf 9463480452)) (node (lf 1531963) (lf 113257751363628) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 7674728317161321299980) (lf 761883) (lf 761883)) (lf 3449251)) (node (node (lf 10268893319) (lf 83565836730392) (lf 10268893319) (lf 10268893319)) (node (lf 125908377247941) (lf 954875276826345536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 936838893184614436) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 417827) (lf 112155286667292) (lf 417827) (lf 417827)) (node (lf 130306155323595) (lf 116012436684880) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 1153049058962374692) (lf 15906726059) (lf 15906726059)) (lf 3195253))) (node (node (node (lf 11074183301) (lf 113262784528428) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412501) (lf 86868935311390) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 9002947931467330224136) (lf 134704470204565) (lf 134704470204565)) (lf 2089211)) (node (node (lf 13892837519) (lf 139651063988344) (lf 13892837519) (lf 13892837519)) (node (lf 3959857197) (lf 900818886352961588) (lf 3959857197) (lf 3959857197)) (node (lf 1728667) (lf 1044923084010487822) (lf 1728667) (lf 1728667)) (lf 3293461)) (node (node (lf 88520954912905) (lf 83567179038744) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893165191) (lf 139646433361984) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1062947379332612146) (lf 7315726437) (lf 7315726437)) (lf 3490125)) (node (node (lf 1368199) (lf 102258876825628) (lf 1368199) (lf 1368199)) (node (lf 8707854107422429315212) (lf 950360687585460262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 1153035865225297962) (lf 130307833233612) (lf 130307833233612)) (lf 3359103))) (node (node (node (lf 9740205143287027277830) (lf 918841538850160698) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134702591025317) (lf 98964099989548) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827033) (lf 747685508469276684) (lf 1827033) (lf 1827033)) (lf 1153058959936815324)) (node (node (lf 1220629) (lf 113254932381712) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 900822184887844922) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 1153049057485979662) (lf 1810645) (lf 1810645)) (lf 3522847)) (node (node (lf 10671579283) (lf 918817891968090136) (lf 10671579283) (lf 10671579283)) (node (lf 119311039013061) (lf 950363984107126792) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1062963872007028816) (lf 15906676901) (lf 15906676901)) (lf 3539287)) (node (node (lf 10994736873683535806474) (lf 918844280247222300) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532717199) (lf 1044951124375568440) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 8707908139066776682552) (lf 62129856913489) (lf 62129856913489)) (lf 123158389325840)))) (node (node (node (node (lf 1335429) (lf 10939269148) (lf 1335429) (lf 1335429)) (node (lf 1958079) (lf 1144030862041055260) (lf 1958079) (lf 1958079)) (node (lf 62128917192781) (lf 8707493781512778776584) (lf 62128917192781) (lf 62128917192781)) (lf 13724918087123332661300)) (node (node (lf 13624270987) (lf 123158389325888) (lf 13624270987) (lf 13624270987)) (node (lf 4362543157) (lf 927851479636181036) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 6789167508031340363788) (lf 6510288921) (lf 6510288921)) (lf 17249067233)) (node (node (lf 810731505810817156) (lf 98964099989520) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 46734412161093) (lf 9371900854828492554298) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 1153022669609173012) (lf 141302345441441) (lf 141302345441441)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 900806791724777500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 42336231399437) (lf 116009215311886) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 8707691955289546227748) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195245))) (node (node (node (lf 2483134469) (lf 107212987269150) (lf 2483134469) (lf 2483134469)) (node (lf 8929061900174174208146) (lf 1144001175226777630) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123159329734856) (lf 7674611221371986198536) (lf 123159329734856) (lf 123159329734856)) (lf 66528306077753)) (node (node (lf 112159649513604) (lf 112163273179212) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015911276699) (lf 116556286296108) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007691) (lf 8707800028486463782924) (lf 1007691) (lf 1007691)) (lf 3293449)) (node (node (lf 13745439023113) (lf 900803493189877784) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 954876376337989696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 140748495519780) (lf 1925351) (lf 1925351)) (lf 3260741)) (node (node (lf 1466531) (lf 7516553244) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 130856044986478) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 8560226090190170095654) (lf 16846250155) (lf 16846250155)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 13087211564) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 7822347315643144585246) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1153051256106614792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816755)) (node (node (lf 44531361898505) (lf 900803493189845008) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362510365) (lf 1008905279020466228) (lf 4362510365) (lf 4362510365)) (node (lf 9224371956932425629850) (lf 6272631653468280750094) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490073)) (node (node (lf 6789122479188201341064) (lf 954846689523761176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729259987013) (lf 954873080219074632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1044936279357980728) (lf 7852630117) (lf 7852630117)) (lf 3440975)) (node (node (lf 1908903) (lf 1008908577555300380) (lf 1908903) (lf 1908903)) (node (lf 43435743043599) (lf 950363986388828202) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574823) (lf 1153051258388316202) (lf 69826572574823) (lf 69826572574823)) (lf 3473791))) (node (node (node (lf 13490004103) (lf 107214866874426) (lf 13490004103) (lf 13490004103)) (node (lf 1098979476296319140) (lf 918836583665713196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728711) (lf 882793497290637324) (lf 1728711) (lf 1728711)) (lf 137455329968348)) (node (node (lf 29139004497941) (lf 8053293072) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705567) (lf 1008908577555349562) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 1044923084413141012) (lf 1040479) (lf 1040479)) (lf 3260709)) (node (node (lf 12550627467) (lf 83570400428056) (lf 12550627467) (lf 12550627467)) (node (lf 8560262142083443769540) (lf 1004417075240370184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 140753058922600) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 3020251173) (lf 109958679560220) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 1044951124778221630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657386792662138960) (lf 8560226103384309628990) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 107212584484888)))) (node (node (node (node (lf 1597575) (lf 112161125400604) (lf 1597575) (lf 1597575)) (node (lf 1071961176328683662) (lf 139646433361948) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750363153) (lf 8781289765007005958152) (lf 53331750363153) (lf 53331750363153)) (lf 16443547829)) (node (node (lf 1155085) (lf 10939727936) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 1144024264971190316) (lf 8120705081) (lf 8120705081)) (node (lf 15101272277) (lf 8707628891700623392780) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 954862087250813060) (lf 113254932676624) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681115941660810297348) (lf 918844280247222336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 8781587009179482718228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195197)) (node (node (lf 10805821592) (lf 1008893184392282140) (lf 10805821592) (lf 10805821592)) (node (lf 59928551661581) (lf 950352989795991572) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 8707718976887310499876) (lf 1925227) (lf 1925227)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 107212987891742) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 837756396404949022) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 7231979435594699227144) (lf 1728707) (lf 1728707)) (lf 113643491687329514818043960)) (node (node (lf 43432789811215) (lf 1008922877850550356) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004372998078634) (lf 1144037459110920236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810643) (lf 8707908114877520871436) (lf 1810643) (lf 1810643)) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 83570400133144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302198343) (lf 1144027563506122816) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 801734202898137130) (lf 1990891) (lf 1990891)) (lf 3408201)) (node (node (lf 10773348923200854310916) (lf 98960341893148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323533) (lf 950363985986175012) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722712141) (lf 1153051258119880742) (lf 62129722712141) (lf 62129722712141)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 98966985769012) (lf 4764852231) (lf 4764852231)) (node (lf 7852171301) (lf 837768490630152236) (lf 7852171301) (lf 7852171301)) (node (lf 729111) (lf 8707502790911056789516) (lf 729111) (lf 729111)) (lf 16846250171)) (node (node (lf 1225023080250834952) (lf 83570936971280) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1423172670513905692) (lf 7600959377255090946100) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510321693) (lf 8707628892800135020558) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 7969822190145161576584) (lf 1143997876691894296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57730333745221) (lf 9371954912317672259668) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 936853186835775550) (lf 7852564517) (lf 7852564517)) (lf 3391829)) (node (node (lf 15637717129) (lf 109955995140124) (lf 15637717129) (lf 15637717129)) (node (lf 100949364644900102929465358) (lf 1044951123436044330) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538450182222) (lf 1153055656971763762) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 139651063988259))) (node (node (node (lf 13490135177) (lf 109962102112320) (lf 13490135177) (lf 13490135177)) (node (lf 4228325427) (lf 102262098051116) (lf 4228325427) (lf 4228325427)) (node (lf 1826967) (lf 1071944681640542220) (lf 1826967) (lf 1826967)) (lf 14093884496544902398014)) (node (node (lf 46731190509573) (lf 98959536521232) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200551866527) (lf 7527172404258653405242) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 140748226986004) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 1302559) (lf 7822320290746845429784) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769480) (lf 950349690724188172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 7674593222366639472676) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 3020201997) (lf 954875276826345500) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412365) (lf 1062965523690389572) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 8560226106682844512324) (lf 7852679219) (lf 7852679219)) (lf 107212584779800))))) (node (node (node (node (node (lf 90119) (lf 107212987154460) (lf 90119) (lf 90119)) (node (lf 1564843) (lf 954876376337989660) (lf 1564843) (lf 1564843)) (node (lf 44535523123217) (lf 1062977069569114216) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 8707908152260916215888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885804043) (lf 113260637044800) (lf 2885804043) (lf 2885804043)) (node (lf 7986421799) (lf 113254932676652) (lf 7986421799) (lf 7986421799)) (node (lf 1777753) (lf 7010501415318493364236) (lf 1777753) (lf 1777753)) (lf 141304358953199)) (node (node (lf 99516071190675) (lf 113254932512784) (lf 99516071190675) (lf 99516071190675)) (node (lf 1597507) (lf 7600977394952135344186) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1153011674492731412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195179)) (node (node (lf 86441664369572064459407374) (lf 954846691403137048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15772262603) (lf 950363984375562252) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8707628904894762926116) (lf 16040911047) (lf 16040911047)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 123156241842204) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816485367955) (lf 900806791724892190) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573321) (lf 1062937482117349384) (lf 123709085573321) (lf 123709085573321)) (lf 8121147495)) (node (node (lf 42334217805837) (lf 1008916280780783688) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023577) (lf 1144026463994478636) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 1153022669072302092) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 188423) (lf 139646432968720) (lf 188423) (lf 188423)) (node (lf 125908377215173) (lf 109959216431168) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 765702107344224292) (lf 942187) (lf 942187)) (lf 3473729)) (node (node (lf 303139) (lf 102258474057756) (lf 303139) (lf 303139)) (node (lf 100344827939107644646129676) (lf 116009886548010) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 9002947946860493013028) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 4496818220) (lf 10000375941) (lf 10000375941)) (node (lf 7852171315) (lf 927828389891932190) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833451)) (node (node (lf 10671480967) (lf 123158389522528) (lf 10671480967) (lf 10671480967)) (node (lf 4362559541) (lf 7379535397975390371892) (lf 4362559541) (lf 4362559541)) (node (lf 1826971) (lf 1153055654421626892) (lf 1826971) (lf 1826971)) (lf 3195157)) (node (node (lf 101715094462613) (lf 711652312061558808) (lf 101715094462613) (lf 101715094462613)) (node (lf 15503794375) (lf 123152819290176) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 1062942981286101034) (lf 1597603) (lf 1597603)) (lf 3391821)) (node (node (lf 1026919682161262724) (lf 98963563118620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132676) (lf 1071972720797663268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429734148748914294828) (lf 7674728333653995716650) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 102265520652346) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517816152213) (lf 954862082686615596) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 8559955859918876213260) (lf 974871) (lf 974871)) (lf 17248985309)) (node (node (lf 12013707411) (lf 4295196688) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 1008905280631341108) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 8707800029585975410702) (lf 15101305037) (lf 15101305037)) (lf 3440927)) (node (node (lf 1946378251) (lf 7379535382582227583000) (lf 1946378251) (lf 1946378251)) (node (lf 99135754527527676485877768) (lf 950349690455752712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1062957274937262148) (lf 15638241445) (lf 15638241445)) (lf 3408215)) (node (node (lf 1400875) (lf 7516717084) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 1062965522482430002) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 8707800052675719594040) (lf 17114718415) (lf 17114718415)) (lf 10939269136)))) (node (node (node (node (lf 1106053) (lf 107214463729692) (lf 1106053) (lf 1106053)) (node (lf 1368207) (lf 1144027563506122780) (lf 1368207) (lf 1368207)) (node (lf 53331750395977) (lf 720652915320127496) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 1153051260938453072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624254603) (lf 116553870237760) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570589206) (lf 8053588012) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 5973385241) (lf 8781388846397831544844) (lf 5973385241) (lf 5973385241)) (lf 9445881521099197104318)) (node (node (lf 117108257235077) (lf 8053424144) (lf 117108257235077) (lf 117108257235077)) (node (lf 1630403) (lf 927843785336537146) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 1153019371074240532) (lf 141302345474209) (lf 141302345474209)) (lf 3227955)) (node (node (lf 105014166282383) (lf 810734797835190300) (lf 105014166282383) (lf 105014166282383)) (node (lf 15772246155) (lf 1062965519932293132) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642313) (lf 9002812838871671652388) (lf 66528037642313) (lf 66528037642313)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 10939727900) (lf 2483101701) (lf 2483101701)) (node (lf 837768498751226002) (lf 1008893184392396830) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791199944) (lf 8707601867903835865096) (lf 114912791199944) (lf 114912791199944)) (lf 17114783975)) (node (node (lf 112159649513604) (lf 954875282128011340) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228341803) (lf 1144027563506122796) (lf 4228341803) (lf 4228341803)) (node (lf 680011) (lf 8560172032700990390284) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 10671546515) (lf 810731499300290584) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289221) (lf 1008918473160097856) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1044925284241702948) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 1351843) (lf 113254932512796) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 122609506451536) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 8781713118765142343716) (lf 16846282987) (lf 16846282987)) (lf 3228021))) (node (node (node (lf 13221666949) (lf 116561319460908) (lf 13221666949) (lf 13221666949)) (node (lf 3825639461) (lf 86869472182302) (lf 3825639461) (lf 3825639461)) (node (lf 9003002018649834406084) (lf 1153035862943596552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056435)) (node (node (lf 927828394254614662) (lf 83564762955792) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3959857181) (lf 918833285130879028) (lf 3959857181) (lf 3959857181)) (node (lf 2056395) (lf 1062937482520002574) (lf 2056395) (lf 2056395)) (lf 3375385)) (node (node (lf 101715631349909) (lf 900803493190008856) (lf 101715631349909) (lf 101715631349909)) (node (lf 15503777927) (lf 139646433427520) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 140749435043890) (lf 7852597349) (lf 7852597349)) (lf 3539277)) (node (node (lf 1892519) (lf 900822184887795740) (lf 1892519) (lf 1892519)) (node (lf 8707854109071898083468) (lf 1062965521677123622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8707908131370195288106) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 9740205143287027277828) (lf 954865386523361338) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 134702591025301) (lf 1144013269854748716) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777863) (lf 765699906978791436) (lf 1777863) (lf 1777863)) (lf 140754267570412)) (node (node (lf 15944596496403) (lf 116553869918224) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823350956063) (lf 918836583665762362) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 738678309751390228) (lf 1810637) (lf 1810637)) (lf 3178789)) (node (node (lf 10671579275) (lf 927825091357048856) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035269) (lf 936823494854443016) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 140751448309840) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 12550758539) (lf 927851479636181020) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 1062965522885083192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 1153051259327840312) (lf 62129722695761) (lf 62129722695761)) (lf 13087146000)))) (node (node (node (node (lf 1597573) (lf 13086752796) (lf 1597573) (lf 1597573)) (node (lf 1958031) (lf 123152819290140) (lf 1958031) (lf 1958031)) (node (lf 53331750395921) (lf 1152998479547695112) (lf 53331750395921) (lf 53331750395921)) (lf 16443662549)) (node (node (lf 11476885643) (lf 7516717091) (lf 11476885643) (lf 11476885643)) (node (lf 3825639449) (lf 954873077803057196) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 7010528436916257636364) (lf 8120901705) (lf 8120901705)) (lf 17249059040)) (node (node (lf 954846693886673028) (lf 102258876825616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55531042054213) (lf 1008908578629353530) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 7674701299961603538964) (lf 141302345375905) (lf 141302345375905)) (lf 3424567)) (node (node (lf 8191210140627843072142) (lf 918821190502694940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928820162629) (lf 950352989393338382) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 9002839860469435924516) (lf 15638257865) (lf 15638257865)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 107212987432990) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 810734798640676894) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 8707628889501600137224) (lf 696403) (lf 696403)) (lf 13872496543863466164312)) (node (node (lf 13691363460) (lf 112163273244748) (lf 13691363460) (lf 13691363460)) (node (lf 102816351084699) (lf 1144030862041055276) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 8781587004781436207116) (lf 614427) (lf 614427)) (lf 3326217)) (node (node (lf 31337759301641) (lf 918817891967795224) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670170696942895236) (lf 1008919572671742016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 765703206855852070) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 1351717) (lf 8053424156) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 17181696160) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 8707800042780114944038) (lf 15772246187) (lf 15772246187)) (lf 3375481))) (node (node (node (lf 2617319431) (lf 139648916504620) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 8265096195010743402526) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 720654015100207116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816747)) (node (node (lf 44531361882121) (lf 918817891967762448) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362444829) (lf 98963563216948) (lf 4362444829) (lf 4362444829)) (node (lf 1810525) (lf 7674584203072756809742) (lf 1810525) (lf 1810525)) (lf 3522841)) (node (node (lf 7969714099905612644488) (lf 1008889885857513496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 40136939708425) (lf 8265096221399022469198) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1062950677867495480) (lf 7315693637) (lf 7315693637)) (lf 3457359)) (node (node (lf 1515685) (lf 102262098051100) (lf 1515685) (lf 1515685)) (node (lf 61028197523471) (lf 950367284923760682) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856897103) (lf 1153055656434892842) (lf 62129856897103) (lf 62129856897103)) (lf 3506559))) (node (node (node (lf 10268778629) (lf 107214866939962) (lf 10268778629) (lf 10268778629)) (node (lf 1098979476296319124) (lf 927843783054671916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023635) (lf 936836692819181580) (lf 2023635) (lf 2023635)) (lf 140753864851676)) (node (node (lf 46731190542357) (lf 139646432673808) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341855) (lf 102262098100282) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 1062937482922655764) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 837756402512576650) (lf 83570937298968) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7969930299079227113608) (lf 1062965519663857672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 1099008062188847212) (lf 7047274535) (lf 7047274535)) (lf 3440993)) (node (node (lf 3020251149) (lf 109959216431132) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 1062965523287736382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792527921232) (lf 8707800055974254477374) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 107212584615960)))) (node (node (node (node (lf 1204363) (lf 112163272884252) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 139646433427484) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 7674512142180183867400) (lf 62127843385361) (lf 62127843385361)) (lf 16443416757)) (node (node (lf 15944059559941) (lf 13087211584) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120639513) (lf 927853678659469356) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 8781415867995595816972) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 1237015) (lf 116553870213136) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 927851479636181056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 9002947938064399990804) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244349)) (node (node (lf 123156108132504) (lf 86868935032860) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114947140) (lf 950373880517230612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 7674728330355460833316) (lf 7449976939) (lf 7449976939)) (lf 3375473))) (node (node (node (lf 9463472261) (lf 102265520603180) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579221) (lf 7822257243650597011486) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 7674701293364533772296) (lf 1990867) (lf 1990867)) (lf 13872496543862660726840)) (node (node (lf 9961593089371192508422) (lf 116561319690324) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1126004372998078618) (lf 8053981228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810635) (lf 1153049057351761932) (lf 1810635) (lf 1810635)) (lf 3457297)) (node (node (lf 10330573028832560988180) (lf 83570937004056) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 6912811079) (lf 1008922871206674496) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 828755800662409258) (lf 1925315) (lf 1925315)) (lf 3424585)) (node (node (lf 10773348927598900822020) (lf 900818886352863260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 950367284521107492) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 8707691958588081111082) (lf 62129722662989) (lf 62129722662989)) (lf 3473785))) (node (node (node (lf 4765048839) (lf 98960543318068) (lf 4765048839) (lf 4765048839)) (node (lf 7852171285) (lf 98960341893164) (lf 7852171285) (lf 7852171285)) (node (lf 680007) (lf 8781289767206029213708) (lf 680007) (lf 680007)) (lf 17249034485)) (node (node (lf 1204243) (lf 86863432089616) (lf 1204243) (lf 1204243)) (node (lf 1423169371576303644) (lf 8265042163909842763828) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 6241820749) (lf 7674701296663068655630) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 7969822190145161560200) (lf 810731500105793560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259970569) (lf 116556286525524) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1044939577892864062) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 1515657) (lf 112155286831132) (lf 1515657) (lf 1515657)) (node (lf 100949364644900102929432590) (lf 1062965521945559082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 7674701319752812838968) (lf 17114718443) (lf 17114718443)) (lf 107212584452112))) (node (node (node (lf 900803497552822404) (lf 109955995164736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825623079) (lf 102262634922028) (lf 3825623079) (lf 3825623079)) (node (lf 2023623) (lf 1098966279404814348) (lf 2023623) (lf 2023623)) (lf 14093884496544365527102)) (node (node (lf 46732801187861) (lf 102258474057744) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325151) (lf 7600959380553625829434) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 6567779561946705330196) (lf 1826975) (lf 1826975)) (lf 3227943)) (node (node (lf 10551960965571011592206) (lf 900803495874592792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443753096) (lf 950350790235832332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 6789167521225479897124) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 7315234853) (lf 1008918473160097820) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434573) (lf 140751649931332) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 8707800059272789360708) (lf 16577896691) (lf 16577896691)) (lf 918841536568459288))))) (node (node (node (node (node (lf 155655) (lf 10939105308) (lf 155655) (lf 155655)) (node (lf 1400975) (lf 1008919572671741980) (lf 1400975) (lf 1400975)) (node (lf 62128917192783) (lf 1071984262045827155) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 8781695128555888640080) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 113262784528448) (lf 9597722763) (lf 9597722763)) (node (lf 4228276263) (lf 116553870213164) (lf 4228276263) (lf 4228276263)) (node (lf 6510288981) (lf 7674584201973245181964) (lf 6510288981) (lf 6510288981)) (lf 141304358887615)) (node (node (lf 117108257235091) (lf 116553870049296) (lf 117108257235091) (lf 117108257235091)) (node (lf 565315) (lf 918836586081779770) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 7674593213570546450452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244331)) (node (node (lf 88521357615255) (lf 83570937692184) (lf 88521357615255) (lf 88521357615255)) (node (lf 13758980235) (lf 1004407179904008204) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 8781415881189735350308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309923))) (node (node (node (lf 1089541) (lf 123158389325852) (lf 1089541) (lf 1089541)) (node (lf 133603213615283) (lf 918821190502809630) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556937) (lf 140748226887688) (lf 123709085556937) (lf 123709085556937)) (lf 991351)) (node (node (lf 81000833945388945089052676) (lf 109964249923656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416622745) (lf 1008919572671741996) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 7674701295563557027852) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 10268893331) (lf 112157702848528) (lf 10268893331) (lf 10268893331)) (node (lf 117111478853765) (lf 1144024264971190336) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 828752502127525924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 319523) (lf 4295327772) (lf 319523) (lf 319523)) (node (lf 100344827939109294114897932) (lf 116010826072120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 1153035864822644772) (lf 16846266603) (lf 16846266603)) (lf 3506545))) (node (node (node (lf 11074117765) (lf 13086752812) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 954849988058808350) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 8707800026287440527368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833403)) (node (node (lf 113810124955783) (lf 13087211632) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362559533) (lf 7822257255745224917044) (lf 4362559533) (lf 4362559533)) (node (lf 1728715) (lf 828750301896310798) (lf 1728715) (lf 1728715)) (lf 3227925)) (node (node (lf 88520954929289) (lf 810731499300421656) (lf 88520954929289) (lf 88520954929289)) (node (lf 13490512007) (lf 123153356161088) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1098971778305130538) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440973)) (node (node (lf 1368103) (lf 98964099989532) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 140751649669156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 8560226092389193351210) (lf 15906726093) (lf 15906726093)) (lf 3244411))) (node (node (node (lf 9740205138888510980100) (lf 107214866481210) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573477) (lf 1008905279020367916) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 1153002877862707212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248919773)) (node (node (lf 12013756563) (lf 109955994845200) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 98964100481076) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843421) (lf 8781587005880947834894) (lf 1843421) (lf 1843421)) (lf 3473695)) (node (node (lf 3959660571) (lf 837753101628162072) (lf 3959660571) (lf 3959660571)) (node (lf 99135754527527676485861384) (lf 950352988990685192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 140750643003460) (lf 16443613413) (lf 16443613413)) (lf 3424599)) (node (node (lf 10994520700901422022666) (lf 8053587996) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405532717255) (lf 950367285863284792) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712696983758) (lf 9002947957855609290808) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13086752784)))) (node (node (node (node (lf 1138821) (lf 102265520603164) (lf 1138821) (lf 1138821)) (node (lf 1958055) (lf 116555749425180) (lf 1958055) (lf 1958055)) (node (lf 62127843418185) (lf 6051162634893771505672) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724918087124272316468) (lf 1153051262549065832) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403045515) (lf 116561319460928) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544167936022) (lf 139646432968748) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 6510288969) (lf 1153011673955860492) (lf 6510288969) (lf 6510288969)) (lf 9445881518900173848766)) (node (node (lf 117110136316053) (lf 139646432804880) (lf 117110136316053) (lf 117110136316053)) (node (lf 1663171) (lf 8265096210403906191418) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 7674674278363839266836) (lf 141302345441489) (lf 141302345441489)) (lf 3277107)) (node (node (lf 8191075032088930599054) (lf 837756396002066460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8634004080183119200394) (lf 1098994316951322636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860044900) (lf 1153019372147982372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 13087211548) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376486105250) (lf 86868935147550) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 123159329751244) (lf 1153011673687425032) (lf 123159329751244) (lf 123159329751244)) (lf 139654554599654)) (node (node (lf 112159649513604) (lf 954875284275494988) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959840811) (lf 1008922871206674476) (lf 3959840811) (lf 3959840811)) (node (lf 1007699) (lf 1153029266142167052) (lf 1007699) (lf 1007699)) (lf 3178761)) (node (node (lf 10671546503) (lf 837753097467166744) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172896167502018) (lf 112157702848576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 1062939682751217700) (lf 1876163) (lf 1876163)) (lf 3195205)) (node (node (lf 1368227) (lf 116553870049308) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 127557510103144) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1153051257985663012) (lf 16040943819) (lf 16040943819)) (lf 3277173))) (node (node (node (lf 13221798021) (lf 123158389325868) (lf 13221798021) (lf 13221798021)) (node (lf 3825639445) (lf 1144001175226941470) (lf 3825639445) (lf 3825639445)) (node (lf 8117540287063797563540) (lf 8707908112678497615880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056427)) (node (node (lf 9346855575561) (lf 83565836697616) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959791645) (lf 927840484519837748) (lf 3959791645) (lf 3959791645)) (node (lf 1663131) (lf 1071944681774759950) (lf 1663131) (lf 1663131)) (lf 3408153)) (node (node (lf 119307817394325) (lf 918817891967926296) (lf 119307817394325) (lf 119307817394325)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 855785095008075832) (lf 7047258181) (lf 7047258181)) (lf 3359055)) (node (node (lf 1368229) (lf 927843783054671900) (lf 1368229) (lf 1368229)) (node (lf 61028331806791) (lf 950357389318963242) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574827) (lf 1153049059365027882) (lf 69826572574827) (lf 69826572574827)) (lf 3408255))) (node (node (node (lf 10268778631) (lf 954870335869190202) (lf 10268778631) (lf 10268778631)) (node (lf 134702322458773) (lf 102258876825644) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 828750301762093068) (lf 2023641) (lf 2023641)) (lf 140754267570396)) (node (node (lf 46731190509587) (lf 123151744991248) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228341791) (lf 927843783054721082) (lf 4228341791) (lf 4228341791)) (node (lf 794719) (lf 765699907515662356) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 12550660251) (lf 954846689523925016) (lf 12550660251) (lf 12550660251)) (node (lf 114912455598217) (lf 950373879711924232) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1062977066146562152) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 15772115115) (lf 954873077803057180) (lf 15772115115) (lf 15772115115)) (node (lf 8191291231262545068174) (lf 950367286265937982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992464) (lf 7674728344649111994430) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087211536)))) (node (node (node (node (lf 1138823) (lf 109962102112284) (lf 1138823) (lf 1138823)) (node (lf 16040419471) (lf 123153356161052) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418129) (lf 720654014831771656) (lf 62127843418129) (lf 62127843418129)) (lf 16443662517)) (node (node (lf 13624500363) (lf 10939662400) (lf 13624500363) (lf 13624500363)) (node (lf 8120639541) (lf 109958679560236) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 7674611223571009454092) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 954862087250813074) (lf 109955995140112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 46734412128261) (lf 1008908579166224442) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 7674728321559367811092) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3506487)) (node (node (lf 8191210140077751713934) (lf 927828389891653660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388872717) (lf 950363984509779982) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 1153022670682914852) (lf 15638241481) (lf 15638241481)) (lf 3162479))) (node (node (node (lf 2483200005) (lf 954852741804097566) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 679955) (lf 7674647250169005228040) (lf 679955) (lf 679955)) (lf 13872496543863466164280)) (node (node (lf 1171471) (lf 1144026468625399884) (lf 1171471) (lf 1171471)) (node (lf 138001260109995) (lf 123152819290156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 9002947933666353479692) (lf 1007643) (lf 1007643)) (lf 3244301)) (node (node (lf 31337759285257) (lf 927825091356753944) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172895966150788) (lf 113257214492736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 1062940782262845478) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 10773132750418740527108) (lf 139646432804892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724033677) (lf 950350791846445092) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1153035864956862502) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408249))) (node (node (node (lf 4764803079) (lf 139651063988268) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 954849989938020382) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 6051171644292049518604) (lf 729159) (lf 729159)) (lf 17114816699)) (node (node (lf 1225023080250851340) (lf 927825091356721168) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3557138461) (lf 98964100087860) (lf 3557138461) (lf 3557138461)) (node (lf 6510321749) (lf 8707601871202370748430) (lf 6510321749) (lf 6510321749)) (lf 3375389)) (node (node (lf 7969822190145161576596) (lf 83570400264216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729796874309) (lf 954876378753957966) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1098979474886524984) (lf 7315693605) (lf 7315693605)) (lf 3539279)) (node (node (lf 1351817) (lf 102262634922012) (lf 1351817) (lf 1351817)) (node (lf 100949364644900102929465414) (lf 950373881993625642) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 9002839868166017318962) (lf 69826572574799) (lf 69826572574799)) (lf 3539327))) (node (node (node (lf 110511187370117) (lf 1144021520219095098) (lf 110511187370117) (lf 110511187370117)) (node (lf 1098977826827436180) (lf 954865381221548076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728663) (lf 1044923083876270092) (lf 1728663) (lf 1728663)) (lf 2089087)) (node (node (lf 46730922074117) (lf 86864371630096) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819325087) (lf 102262634971194) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 1071944682177413140) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 1946329101) (lf 1143997876692058136) (lf 1946329101) (lf 1946329101)) (node (lf 8560226109437932765320) (lf 950340894631034892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 140753327358060) (lf 7449927751) (lf 7449927751)) (lf 3473761)) (node (node (lf 7315234859) (lf 1144024264971190300) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 140751649882174) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1153035866567475262) (lf 1990771) (lf 1990771)) (lf 878304192119652376)))) (node (node (node (node (lf 1335435) (lf 113262784528412) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 810734797835304990) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 765699906710355976) (lf 62128917192721) (lf 62128917192721)) (lf 1103514964915290292)) (node (node (lf 24740957921293) (lf 139648916504640) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953542169) (lf 954875276826345516) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 1153014972490792972) (lf 14564368537) (lf 14564368537)) (lf 3227907)) (node (node (lf 2080579607) (lf 123151745286160) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 954873077803057216) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1153035863748902932) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 15033704606) (lf 86869471903772) (lf 15033704606) (lf 15033704606)) (node (lf 100344237589254090412032012) (lf 1062965520469164052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255283307) (lf 8560226089090658467876) (lf 8255283307) (lf 8255283307)) (lf 3408241))) (node (node (node (lf 10000343173) (lf 107214866432044) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864371) (lf 9371783745845017919518) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 8560145008904202862600) (lf 1728659) (lf 1728659)) (lf 13872496542763149099064)) (node (node (lf 10671480971) (lf 116561319755860) (lf 10671480971) (lf 10671480971)) (node (lf 1126004372998013082) (lf 139646433361964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056413) (lf 8781713105571002810380) (lf 2056413) (lf 2056413)) (lf 3490065)) (node (node (lf 10330573028832560988168) (lf 1143997876691763224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6912860231) (lf 116555749425216) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 882798996190953514) (lf 1925283) (lf 1925283)) (lf 3457353)) (node (node (lf 88255274414894044026257412) (lf 927840484519739420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121509793800333) (lf 950373881590972452) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 1153022671085568042) (lf 62129722466349) (lf 62129722466349)) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 107214463828020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 900818886352863276) (lf 64324987297813) (lf 64324987297813)) (node (lf 679959) (lf 1152999579327774732) (lf 679959) (lf 679959)) (lf 17249034477)) (node (node (lf 3422724115) (lf 2953019408) (lf 3422724115) (lf 3422724115)) (node (lf 1423172670111186972) (lf 900818889574252596) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 6241820701) (lf 7674728318260832927758) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 1269787) (lf 7822230218754297856024) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 1144030862041284692) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1071961175657136190) (lf 15906709733) (lf 15906709733)) (lf 3473749)) (node (node (lf 1908921) (lf 113254932676636) (lf 1908921) (lf 1908921)) (node (lf 100949364644899552838074382) (lf 1071972721200316458) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1153025970560024632) (lf 16040943823) (lf 16040943823)) (lf 10938974224))) (node (node (node (lf 1138699) (lf 109964249595968) (lf 1138699) (lf 1138699)) (node (lf 4228325415) (lf 1144016568389681196) (lf 4228325415) (lf 4228325415)) (node (lf 1630359) (lf 140748226920460) (lf 1630359) (lf 1630359)) (lf 14093884494345342271550)) (node (node (lf 83417800140907063963435012) (lf 4295327760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139650796044446) (lf 7822320309438543102010) (lf 139650796044446) (lf 139650796044446)) (node (lf 1843297) (lf 6789140490831622602772) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 10551960982613777399830) (lf 900803496411463704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 950352989259120652) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 7010528450110397169700) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 7315234829) (lf 112157702848540) (lf 7315234829) (lf 7315234829)) (node (lf 44535523155985) (lf 1062965524495695952) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 9003056050843736145988) (lf 16443662515) (lf 16443662515)) (lf 107212585173016))))) (node (node (node (node (node (lf 548871) (lf 13086588956) (lf 548871) (lf 548871)) (node (lf 1958059) (lf 113257214492700) (lf 1958059) (lf 1958059)) (node (lf 53331750412305) (lf 140753058463827) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306159701) (lf 1153049061915164752) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403029131) (lf 116553870213155) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570687510) (lf 123151745286188) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 5973385289) (lf 8560027917512914272268) (lf 5973385289) (lf 5973385289)) (lf 9445881521099734106334)) (node (node (lf 117110136283283) (lf 123151745122320) (lf 117110136283283) (lf 117110136283283)) (node (lf 581699) (lf 7822347331036307374138) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 6789203541226405904404) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391789)) (node (node (lf 88521357615247) (lf 1143997876692516888) (lf 88521357615247) (lf 88521357615247)) (node (lf 15772278987) (lf 950367282910494732) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 1153014974101405732) (lf 1908841) (lf 1908841)) (lf 3178857))) (node (node (node (lf 872488965) (lf 10939662364) (lf 872488965) (lf 872488965)) (node (lf 133602810945683) (lf 927828389891768350) (lf 133602810945683) (lf 133602810945683)) (node (lf 1008921229322191048) (lf 6272631650169745866760) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040503)) (node (node (lf 81000834017453136196747268) (lf 109964249989192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416614552) (lf 113257214492716) (lf 12416614552) (lf 12416614552)) (node (lf 1007709) (lf 1153025967607234572) (lf 1007709) (lf 1007709)) (lf 3318163)) (node (node (lf 10671562903) (lf 112158239719440) (lf 10671562903) (lf 10671562903)) (node (lf 125907571875973) (lf 927853678659469376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 882795697656070180) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 352291) (lf 109955994976284) (lf 352291) (lf 352291)) (node (lf 114912724082885) (lf 116011631378500) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8707908128071660404772) (lf 15906726091) (lf 15906726091)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 112163272884268) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 1008893184392560670) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8781587002582412951560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13946306040905086091322)) (node (node (lf 13892706439) (lf 139651063988336) (lf 13892706439) (lf 13892706439)) (node (lf 4362559517) (lf 837768494790950964) (lf 4362559517) (lf 4362559517)) (node (lf 2056403) (lf 855771899660582926) (lf 2056403) (lf 2056403)) (lf 3277077)) (node (node (lf 101715631349911) (lf 837753097467297816) (lf 101715631349911) (lf 101715631349911)) (node (lf 15503843527) (lf 8053981248) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 140748898172970) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 1324114368157466630) (lf 1144013269854748700) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898132620) (lf 950352991003951142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 8707800044979138199594) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 900827140340645946) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702322573461) (lf 98963563118636) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 738678309214519308) (lf 1777875) (lf 1777875)) (lf 16443613405)) (node (node (lf 7748434236364146507923) (lf 112155286536208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592287) (lf 1144013269855305780) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 8781695092272004923406) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 3959676955) (lf 900803493190172696) (lf 3959676955) (lf 3959676955)) (node (lf 128106595147973) (lf 950360685572194312) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1044949473497514064) (lf 15906676933) (lf 15906676933)) (lf 3490135)) (node (node (lf 10994736881380184383522) (lf 139646432968732) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 113813078204559) (lf 950373882933149752) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 1153035866164822072) (lf 62129856946281) (lf 62129856946281)) (lf 109964249595920)))) (node (node (node (node (lf 1204357) (lf 107214866432028) (lf 1204357) (lf 1204357)) (node (lf 1564815) (lf 116556286296092) (lf 1564815) (lf 1564815)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724904574675183108148) (lf 1153052362060709992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476787339) (lf 123156241842240) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 918844280247222316) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 1153012773467504652) (lf 8120967257) (lf 8120967257)) (lf 9408965512754617893054)) (node (node (lf 117110136283269) (lf 98960341893136) (lf 117110136283269) (lf 117110136283269)) (node (lf 1613893) (lf 954865383100809274) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 9002839851673342902292) (lf 123709622460577) (lf 123709622460577)) (lf 3309875)) (node (node (lf 8191210140627843104918) (lf 86865713807388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1679437) (lf 140751649472524) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 7674674287159932289060) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178861))) (node (node (node (lf 1409392645) (lf 139651063988252) (lf 1409392645) (lf 1409392645)) (node (lf 1089970077883973778) (lf 86869472018462) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123159329751240) (lf 7674593206973476683784) (lf 123159329751240) (lf 123159329751240)) (lf 66528440393833)) (node (node (lf 13691363466) (lf 1008918479804039244) (lf 13691363466) (lf 13691363466)) (node (lf 105015911276715) (lf 116555749425196) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 8560226075896518934540) (lf 679963) (lf 679963)) (lf 3211529)) (node (node (lf 1253401) (lf 83567178907672) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 112158239719488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1098968479770247204) (lf 1876131) (lf 1876131)) (lf 3227973)) (node (node (lf 1400995) (lf 123151745122332) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 129756533358700) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 1153055656032239652) (lf 16040943787) (lf 16040943787)) (lf 3309941))) (node (node (node (lf 7231862348606289805445) (lf 10939727916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7852204085) (lf 7822320294045380313118) (lf 7852204085) (lf 7852204085)) (node (lf 9003002018649834406036) (lf 1153049057083326472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056379)) (node (node (lf 44531361898509) (lf 83567178874896) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362510381) (lf 954862082686713908) (lf 4362510381) (lf 4362510381)) (node (lf 2056347) (lf 140748226936846) (lf 2056347) (lf 2056347)) (lf 3424537)) (node (node (lf 119309428072601) (lf 927825091356885016) (lf 119309428072601) (lf 119309428072601)) (node (lf 44535120453701) (lf 954873079682203720) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 882806692772347960) (lf 7047258149) (lf 7047258149)) (lf 3408207)) (node (node (lf 1515687) (lf 954865381221548060) (lf 1515687) (lf 1515687)) (node (lf 44535523106831) (lf 950360687853895722) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856929871) (lf 8781713122063677227050) (lf 62129856929871) (lf 62129856929871)) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 1008913531397734458) (lf 110511187370119) (lf 110511187370119)) (node (lf 828761849185206420) (lf 900822184887795756) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777815) (lf 855771899526365196) (lf 1777815) (lf 1777815)) (lf 140754267504860)) (node (node (lf 15944596496389) (lf 7516422160) (lf 15944596496389) (lf 15944596496389)) (node (lf 8523341883) (lf 954865381221597242) (lf 8523341883) (lf 8523341883)) (node (lf 778319) (lf 828750302298963988) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 12550627475) (lf 1008889885857677336) (lf 12550627475) (lf 12550627475)) (node (lf 128106595131529) (lf 936823495659749384) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 1071984265401319528) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 1053944578863022218) (lf 1008916274136809500) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297806) (lf 950373883335802942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657386792662171728) (lf 8560172060188781084734) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 139651063988240)))) (node (node (node (node (lf 1204359) (lf 109964249595932) (lf 1204359) (lf 1204359)) (node (lf 16040583311) (lf 8053981212) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192777) (lf 7674485120582419595272) (lf 62128917192777) (lf 62128917192777)) (lf 16443547861)) (node (node (lf 7453250302387237781643) (lf 13087146048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543129) (lf 109959216431148) (lf 4362543129) (lf 4362543129)) (node (lf 8120901657) (lf 8560054939110678544396) (lf 8120901657) (lf 8120901657)) (lf 3187075)) (node (node (lf 954862087049461892) (lf 112155286831120) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681079912863791333380) (lf 1144016568390189114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 8560226080294565445652) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522871)) (node (node (lf 123705863954585) (lf 954849988058529820) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928820162573) (lf 116009215361044) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542600) (lf 7674701308757696561188) (lf 128108541542600) (lf 128108541542600)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 954870333990141982) (lf 4630683653) (lf 4630683653)) (node (lf 3825639475) (lf 8264952079822667284510) (lf 3825639475) (lf 3825639475)) (node (lf 1745107) (lf 7674674271766769500168) (lf 1745107) (lf 1745107)) (lf 13872496543863466033208)) (node (node (lf 17043571204107) (lf 1008919579315667022) (lf 17043571204107) (lf 17043571204107)) (node (lf 855786745484361882) (lf 123153356161068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 1153035863212032012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211535)) (node (node (lf 10330428896601853558792) (lf 954846689523630104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630279) (lf 113257751363648) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 140748629737510) (lf 1892515) (lf 1892515)) (lf 3375433)) (node (node (lf 10773348927599370608674) (lf 837768490630152220) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130306960662733) (lf 950352990869733412) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1153049059096592422) (lf 1941613) (lf 1941613)) (lf 3424633))) (node (node (node (lf 2617368583) (lf 98960341893155) (lf 2617368583) (lf 2617368583)) (node (lf 3557072917) (lf 9371900839435329765406) (lf 3557072917) (lf 3557072917)) (node (lf 974937) (lf 7674485122781442850828) (lf 974937) (lf 974937)) (lf 16846315707)) (node (node (lf 1225023080250851336) (lf 83570400100368) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1423172670513905708) (lf 1144013269854847028) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 6510321741) (lf 1153011674090078222) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 7969822186296669536392) (lf 83570937135128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 44535120437257) (lf 1008922872280514644) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 140749837697080) (lf 7852564549) (lf 7852564549)) (lf 3375445)) (node (node (lf 1908901) (lf 1144016568389681180) (lf 1908901) (lf 1908901)) (node (lf 100948774286038799349235726) (lf 1004417077522071594) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 1153049059901898802) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 13086752803))) (node (node (node (lf 13490004101) (lf 109955995140131) (lf 13490004101) (lf 13490004101)) (node (lf 1098979476296204436) (lf 1008908577555300396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023647) (lf 1062937482385784844) (lf 2023647) (lf 2023647)) (lf 14093884496544902529118)) (node (node (lf 46732801155093) (lf 86865713807376) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325179) (lf 1144016568389730362) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 1098966279941685268) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 7600959361861928157208) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262138234951729288) (lf 116009215295500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 140753461575790) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 59926403964941) (lf 927853678659469340) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 950373883738456132) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255348851) (lf 1153051259730493502) (lf 8255348851) (lf 8255348851)) (lf 89620398735384)))) (node (node (node (node (lf 1597579) (lf 116559171977244) (lf 1597579) (lf 1597579)) (node (lf 7718002739) (lf 837756396002181150) (lf 7718002739) (lf 7718002739)) (node (lf 114912858317001) (lf 828750301493657608) (lf 114912858317001) (lf 114912858317001)) (lf 2023543)) (node (node (lf 42333143965709) (lf 139651063988288) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023605) (lf 112157702848556) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272265) (lf 7674674273965792755724) (lf 15101272265) (lf 15101272265)) (lf 3252619)) (node (node (lf 204823) (lf 7516717072) (lf 204823) (lf 204823)) (node (lf 125907840344261) (lf 1008916274136809536) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 8707908119275567382548) (lf 876645) (lf 876645)) (lf 3375425)) (node (node (lf 123156108132504) (lf 1144001175226662940) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827885064449117683724) (lf 116009483894820) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 8707800041680603316260) (lf 7315742763) (lf 7315742763)) (lf 3441009))) (node (node (node (lf 11074084997) (lf 4295327779) (lf 11074084997) (lf 11074084997)) (node (lf 3557187621) (lf 900806791725056030) (lf 3557187621) (lf 3557187621)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 113810124955787) (lf 1144030866671910996) (lf 113810124955787) (lf 113810124955787)) (node (lf 1126002723126591642) (lf 139646433427500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 1153051256375050252) (lf 1810587) (lf 1810587)) (lf 3522833)) (node (node (lf 10330573028832560971784) (lf 711652306961285144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 6912794631) (lf 116556286296128) (lf 6912794631) (lf 6912794631)) (node (lf 1990851) (lf 936842191719497770) (lf 1990851) (lf 1990851)) (lf 3539273)) (node (node (lf 12148056197) (lf 954862082686615580) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 1004417077119418404) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144620) (lf 7674701312056231444522) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1008913530995081268) (lf 1122313) (lf 1122313)) (node (lf 101716973740181) (lf 918833285130780716) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 720657313635139596) (lf 974919) (lf 974919)) (lf 16846332141)) (node (node (lf 82814444134824463330082835) (lf 98959536390160) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564735) (lf 8265069185507607035956) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 8781532962685419290638) (lf 6241755165) (lf 6241755165)) (lf 3359007)) (node (node (lf 2080612379) (lf 810731503863889944) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485877828) (lf 1144030862041350228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 140750240350270) (lf 16443580645) (lf 16443580645)) (lf 3539285)) (node (node (lf 1908873) (lf 116553870213148) (lf 1908873) (lf 1908873)) (node (lf 114912858300615) (lf 1098994318964588586) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 7674728341350577111096) (lf 17114718439) (lf 17114718439)) (lf 13086457872))) (node (node (node (lf 1006739467) (lf 112161125400640) (lf 1006739467) (lf 1006739467)) (node (lf 4228325399) (lf 109955995140140) (lf 4228325399) (lf 4228325399)) (node (lf 2023575) (lf 6272631652368769122316) (lf 2023575) (lf 2023575)) (lf 115457101795695841518534718)) (node (node (lf 83418980840614172431630340) (lf 109955994976272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362592313) (lf 8265042167208377647162) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 7674584206371291693076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247)) (node (node (lf 10551960982613777399822) (lf 927825093638864920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 950357387305697292) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 7674611236765148987428) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 11068532857727317475340) (lf 112158239719452) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 1062972121565462608) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1153049061109858372) (lf 16577880243) (lf 16577880243)) (lf 107212585238552))))))
set_option maxRecDepth 524288 in
private def p27899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30bc119800f0042036c0808441187e10fc2b98175000a30a40d18559006a06f437787b10d6a1bb43e187890dd61f0437b87af014e0e3c19a832f0ace0d3462285910b1e181c0014007836208d412f8c1b04c2312429585390a7e17d430081dd1886073c6178007188a001461481a30ab200d40de86ef0f6215cc37887970f5a1ad437587c10dee183c2e18c0f02ea1ebc053838f0b911ebe0028c2903461eba2e1c44116d5001e0028c290346156401a81bd0dde1ec43c985730de21e5c3d686ed0f861e245b68b710c1e10fc2208c3f0b86000c6078047066a0e3c1de85c11c2e167c0f78c308007001461481a3006a06f437787b10ae61ad437587c10efa1bdc0ba8e97000e000c29285b9014d3a5e2b980051852068c0e345c38b1e170c1a6838f065915c62f385709d170d140114e15860a110418c4c4b8b42385234bc565000a30a40128039006a00c461f8c1b181e0c24224869696df068c2ac8259036d1bee62385770b421bea5b5cc3f008e1a7a3d7c003038d1eae61f879587760cd23c8c49b09011cc60d181b48e5f153c70845ad809616b238cc5fd1c251c360b8816f00451bee0d386f70e02071c00181e88d9313ac33646c389d20cd2355c5a1188d1a5634a80088d5305bc15d46998d320022353c5fd18911a8e07e812f054d1a7e21f8441187e1a6e1848697877e0cd2339c49b089d0eee1dd83ad09a116fe35586d28b37183c0808e9b0f5d15c62cd85710b7e14943c787c10ef919ae33584bd0ce51a1609781988c230c2419a45d9871e02aa2d2c7c10ded166634f86fa8a47167c0f343598b4a169c268408b835615b42fe81c3001e08ba002c1d3186e022c60d824d039a001216cc6a30e1900160e98c37000a0a0e61d828184fa30ba002cc2f03a630dc1408c45040630c40fa8005008a01346078c3f079602042a9839914be1cbc1414005800a31242b68c2f03a630dc0d581c304ca0a0e13d8c3485030014624866118950016617800503ae310a002c1d3186e15cc318854b0116306c16c8591069a148c30887a70d2e1bdc0e98c370c62152c0458c1b0ae60b642c8834d0a4618443d786a70d921eb435187310f561a7c38d858d05060a0413e8e97186a18145b78b6b16da00142fb8c3f060a00dc1ac83510bb20c6c23287650d521d443e786850b32298c2de8c448bef0c24026856f066117660458c1b069a148c0e98c370c62152c61d860516da0c14187803706361a1434d45998f2a1df42b9854b034a2dbc2b485c90b32168c2d48525188e30c42fb8e8b0cf217641bf83d68d3715cc55881c10b7a31142e485a918623a2c1078c168d0b13a422940058116306c1c78005187e0c1401b831a800b074c61b827d1876022c60d81ab16da2dc4184804d0ade0ccc273844f093212743428c45075a001430084d1184206240cf46858bce312c62386850d25148e21f8441187e0b76184804d0ade0cca16cc1d3186e18c42a5827d18763a5c61a808b183606ac3c387890d2e1a6c37b86c30e321e443d486110c1a10fc22085230bea30fc184804d0ade0cd41c78005188a17040fa8203186100161df8c0f02ea001416c82dd055207cc1198c31003600be2d481ee800b05d40178c370ae6069414b80fd000a071a74dc6a70d913a663e087009d2f074c13d8c36811706ac024808b188a15a474b81c29d2b1be4384c7c30e11022e74b8e95181e01240d581c30ade16dc05480b30036022c08b84e707853a5674b81fd1d293a5e0e98c3704c630d40e6827b185d3a5604c804903a630dc0d581c30ade15b461f8c49073216dc1278a5f079713ac1e5472f80660c141318265183631240ba8441014e0c6c35a87b10e5d3a4e2fe82309d23155401a81bc9d1f16cc04a81ee8f031a7c3c085249d1b138424c85169d17069c02b81c69d131ae4743c7cb0dbd3a162b386689d07119437187b90ec93a062fe8e7f84ca187273ecc2904ae306a73dc0530ae6071a620c30500720c6c18b8c4106aa110460d4c4198920d546204e79812a134273bc6210c7639d61808e738f6e1ee43904e7189ea1444287868709960faa737c7bb0e7b1e8c39e4e6d89ea10dc24c84809cd713d4210838107d92e1604480a897072e0c5c284809cd316ac2f24e678cb2195c2a24e659c6a06541bdc16b00450dd61bd846b06e916b618484490ad60cd22d5c5ad0b561342731c4a302ad398625181589cbf1dc472ec7c70eb1396e26e844502ee1d6c72cc7b90db1395e26c81770a02395636b87c70ee1394e1bf839c9ca30e241f94e4f83a6319a0d6c1ab035a0782726c2fb1621392e152810d02ad392627b83410702107c1f64e4789ea108c722c34107e1390e1a084f508460fb2720c6550d1538fe27a842509c6145271ec64f0ce138ee10a82bc9c731b7c3e586ca9c6f13cc0b3864502fe0ae633c815b8dce1de43e9415182b611bc0a842b78572133c15b4e35825605a40ca4e338abe165a718c5c50b8e151253bca7713a20b144d74a77858e0b4c53b4e2f882a027c06a4e2d89e6057c7104e2b82da063a714c21d050d389e23d846d1c4b01e41bb4e23892e0a6c31b4e2185ce387270fc4ed090a1354281495f92be0a5c1498ad492bf25cc148895e9c3b04840be4e1b89da107424885069c33124427f4e17810e022c2684e15834e0aac0f34e1381c608ba708c1a30371) (q (ReplayFast.packedGroup 6 0x1ba639486e896db133c3364b6b84b23632389c7b90e251ebe26c84910b8604ec3d6c7730f571ee4367479589ca193c336477784360aea36fc71f0e4a1f2c3bc86df0eee05f4254850284cf099c3e4479389f60bd4715475b89f61d6617a81e68da31b4436f473388761944301472f89f2195417c868e8e3310dc2274717863a112a382c43708951c0e3bc87768e03038c11546fb9c7204ea37bc4f905f61a22377c4e50cd91b9e2ed85df0a891b5e14982868da31f2c3b7451d891610cc28e46c38e521c5a355c7770ef21c92353c76f0d3f1f2c3e4469789e2189c17486788c0305b427d8e2b057604ac11745f589e2189c17986788b871244281459f86820de2291c3650eb214863e387388a3f1ee43ad451d888e04ec1c5c7590f8e1b3219ac57b0d0d0c6e3bc86e6855f1f1c36b42ab80be035a142c63705071ddc3bc87bc85031b7c133c7cb0e3d083617382991a9907a636f87cb0da9079e0938e2a83a305c41c584d0836b13d474640ff89ce0c7422640b38546125c09e40b18f7a029e3bc86d0810715742e44003810630ec0018c35050a09e461781cf186d020e0418209185d020e1018c31000630d40028c29047e07c41018c31000a30a405880830dd6305c3e082170df500be04984d0800706c4001802f014e000c1018c3101fe00146148209041e30bc0418c168007029c0018c37000a30a415482af1862092c0f8859f0161029e0538005185207c40da40af815e003405941b7986e00141258c28814f30ec0018c370502029c61881e90552000c61b81b1000a30a40d181d11886153c1068c470b42079c38287b10dde06dc11a825104a6306c38c8c4883d306c40178003186e30ec17f8a6d055606d60538c30805f00140178c28814f000c0538c3681ff000c61b8005185209441298c1b189206c407f40b1800a30a40d181b48107015c0d181e9038e147429081b70162020a0f4c1a30dee1be43e087c30dd61c0c0db851f010506d60db8b6f036a1554624869718890796235846d1ce106f6324866c81ff038c1338e928107020c0f440db89c2113a053c20104060a0a001c0051852029c62281fb000a30a407f8c0f0062036c3538c490ab2000c15481b10346170c0de86ef0de21ec43cb871b0f5a0b6c0ba869f183610fc12f8e130bea183a07fc0a701b61a9c0d88005185203fc0128039006a30fc60d830904be384c29586010ce213ac36140ff81b6170c0028c2901b61a9c6248559034606f4379876d0e6607946188089170a02bc0ee8047008603fa0f2c6eb0f821c040538c45000a30a400182a90346148a058ce990dd5029e0028c2901b61a9c624855900060aa40d1831b014e05c415982b1186230ec2e181f1016206f437587c10e02312c19a81e4816300146148025007200c461f8c0f077e02c2353c1b104c217f4117431b8c9e000a07fc38f187e310462140a781b600146148b6d16e203fc1c783bb020230fc607855b00721a9c35580a70d56001461480390ab60c1406d81a30b861a7c0de843f0de60c6c362c76d0e651aae00281f91851029e0028c290346029c35a87b10dde170c0de46a7810201fc6188205182d1a7e0ba8c1b1842097c0a581148b8706c40028c29046a0964353822e81ff03fc2d480db0362001461481a30402081c1028c2f188e305c2bb80570b9214ac2a38567045e30fc11a80390376071c0dcc5a50dd503fe0028c29186207c407f80251862000c15482bd0372167e37587c10e02001461481a304221aac0f341b98f5e00143978c2881ff001461480ff186207c400180b3181e00c403e82a9000a30a40d181dd188607942a781b881ff30c407f80ad181d03fe0028c29006207c406d81b116da2dc42cf85c90a7214ec2d3822f09a2097c13084e91836312407f85c31359167e06d8003055206c40028c29034614ac2a3822f046a097c0de8c1b0dde170c3d8871b05b506e638287b10dde06e206dc01b001e039406d8003000a30a45b68b7103f207c40fd8c0f1862311415a80b102030ec41e084d081b7001461480e3183600d4001822301ca036c010800f00360aa40d18b6d16e239f42cf8c450b861a7c62485650c9e0b6c38d87b10dde1b140de81010ab610fc3d5469f800a30a401a81a30ab21a7a351c34306f1170e0ba80a9181d167e07180051cfa306c007801b00060aa461481a30aaa3a4437787b10f261c6c16d8175181e2e140558c31071e170a19ac083188e084c60b40ff96da2dc421f8441187e159c3ca4003800a30a400181b1045a17f4624822b01c6306c12e859f0346156401a81bd0de21e5c36380e501b61a8c1538175025e303c19a80fe8f5f077462146ed80860442351c59f000606c40028c29034608b411585fd01b6038c6248c1b0ab200d412e869f837a1bc43cb86c70d4517662b985908b3f001461481b1005d000e0d880051852000c017c1f903e207ec6078c31188a001e044802e800706c4003800304660ef600d800f01510cd6010800f0036001461481a30ab200d40de86ef0f621e4c5b68b71087e110461f833518621a7c2b38c450b3e17642e0433583de3a3c29485b1066a0ef4268469f888230fc21f8021001e00146148559066a1a7c1c78c450b87167c2e04003981e097c60d8175000e001461481a304c231242ac8235006a06f437887970d8e06c40ee81cf1886) (ReplayFast.packedGroup 6 0x3cc6798813c9e6701342b781c29e631eac72d4f2b8c921a22748c283044139c622f835e9ccb162c31e4e5b8ee6088272bc73b0eda162c1af845f0c75392e32486869c770dfc1ea4e3789b23cb23e3c04b06611f161c083ec8f870e2c22247c1875213423dcc5d507a91ede2b0832c8f6307040df86108d331a6435747af807a010422644518c0a03a422847a989c214523d1c4ef1e550c8e21b83228f3313b43d746df89da1b7a3cbc4fb1cc91e362198e5a8f0b13b472b4783891e38ea3bfc2f11c6d1de62768e708347068c7484507893a392a0bfc4f302fd08862768506835306a411041c7834a071a18bc305062d0c66182831887af13bc1eb44478866111a221c4330885141627685048cf313c433c418389e6060a0bdc4f302f5060627981808cf713c433d467789e219da33fc4f10cfd0f7627783dc87b713bc1ed43d589de0f521ecc4ef07b106ee0d181ba8d831de436046bd8ef21af234ec7b10d391d963e187648d331f0c34c477d8f861ea2396c7c30e591d1e3d187468d771e8c35d47638f721d8a3b6c7b90f6d12de3e384b681bf1f1c06f47438f8e1d0a383c7c70e0d1c7638e87988ed71c743c647358e3a1cd2358c76d0d611b1e3cb86c68ed31f043b446958f821a52323c7c50c8d14963c185248ed31df429247678f0a14923b2c77f0a4912de3b584b688cb1da423247638eca1192360c76708c91a863b1846481bf1b0406f40098d42002234ec69d00113abe32281671d5d13fe27684fe9e5f04840bec4f302f93cb6248850189da140238bc49b09ce1c5a33ec4f10cf9388e3128e229c4313cc7104ed189d23b4219ac4f906691c060d8870083cf13ec0f34d4d89f23532740c56d1d013a4e0d88e92811709940454e4189f23902728c4f71ca1070e0d581c2865b0c24196433386120cca301c43b0c05039e21e80e68a3713d428d451989ea146228bc4f50a2d145627a851488a710dc229444d886e1132228c43708a10e36186838c865f0c24197433186120cc21f6c4f707d907be0d781ee87df13dc1f743eb89ee0faa1f8c4f707e10fce27b83f28d1f13e4347468789f21a1a345c4f90d1530a60028c28846306c41184233836208ca117c1b1045d08ae0d8822a845b06c4116419389f6064a0c6c4fb031938ae27d8e2a831f13ec0c7419189f60642344c4f90d111a3627c868c9e43127c79047338c521cca003c1af000d3a3e0d78e8e9c7f127c71f4e3589f638d20cac4fb03293cae0bd84b307ad386624884ed027a1eb470c4f2987020f1a793c66107953b4621b86171da10cd631583349e4b0c3c1b94f238b0e0dc2790c4f509c6109428b4f1f89ea172c2ea8a830682108c1f584bb0a2d1ce639c86cd027211841b1841b11f91d263bc87488a430ce472983610a421d0a78ec5cb0bd9170e27685c28a0713b42814f1b88fa0de278cc3811e2f138c21083c29e2b13d40cb81e69e2713cc08e817c84cf099c1804f1181d21c62787c64d0c96151239dc7b90e751ca616389468dbb1ca436e4b6d897e2db2786c2c711f51f2e31d87b30f931f2c27887c90cf1312e27a8c4a8e171ec43854f0b8d961f2c3e48f098c8a13c417786270cf13c1e04f8c729e0b189431d4c49893a3122722c4fb01923912781c2cb14b5111621984449e0313ec27284a1032e146277fc413196d112e16889448647112c38b83230b913bf626e8efb81e61472754c4f31d513be61888dfe9def18845464ef58e9a1ae275ac4df1d693bce2f987b70f721e7a778c1ab04e13bbe27584e915020c445424eed9c922a0a352c0090eda1a92775c4d902be2dbe2798b6e9893186c6244ee98aba1512773c11d02753b961688a66889f10dc274844e9dc705c41c284d09c3b13cc1798e1c9dc318143384edf8c761754769ced30f751afe39486be8e9b1f2c3a6413f807602a209bc13f08b204da369c6d309de0f6439487548eb313d40cb87589dbb1eac3904edb880e1364276837f1dae1ae435d87cb0f461d343ba83d708aa140276cc433091203ec30584dd088d1c5e21b87169daf027c1fe80d481ff10dc07f4ed5808e02a2769c5f10f431e8c3d04ec589da3b12768c323089519ce21b84e90c3619ca767c2d114d11c4638887cb1d9b1c7c1804e7d891639f2624c43709d23122765c03f04ed3b26275866e9d8f0b445354ec58d5639c2761c43718913b063228eaf85e20ae627882b89cb3125c75746cf89be027c3678e5902ed3afe75386369d7b18143364ebb821e041c0114eb98b160d8a75bc4e90ce13ad604f81769d67118409d4eb187021342142c48f1c3e182c1424eaf827602c431b4ead89ba03cc08e851c9d57308431942b9857205f2754c17d05030a041804ea79cba1ed2752c29f0c1618da751c7cb0e21176e2ed8e9c9d431a7c3d94e9f86721d863e5876108c93a76314862b0a891aae35583009d3712d42fa444f893a113a393c7290e4d3a663e887538f461d4a74bc06102793a3630d84e90cd939f6079813a9c53189414a8e289ce3123c26c85029c7713b4312864505de19e435385029c7338ec3974e1389f60be47154d4d8d22312e2728518989304342274c478926310e2c5863a89ff123420b84fe988310ec2684c3f80c2000a61ace17004530be325866c9843117c1b14b7180c204e22e1c4d90b85036e21b80da96df170c08e877b02fa))) (q (q (ReplayFast.packedGroup 6 0x12cc0bd4949866e0d0454185d507b51b4e1a0842c8c03172c34741e78b4617220dec0b10baa189c784867d14da0b7c17981e7144102c630081bd11fa2a24058841b082a29fc7908a8081632a247e786d301611d3e18786050e091b4e0de8601151612646a68a8d0c4213944a489a51e8606d47e688fd1e42108c78f8a81015e2a0c1bf874f0c36296c15082cb0da63ef4536816d14411d3e04f870518f60c3c3a78fd10d991d3e1bf809f0c0a1c14187836b1fa231d43a786311d660f527e7ca891f9e02c653f894911fa01845458fcd01613f3e54281bd0c022a2c2728fcd1512127c6a68517151a188447e89a5037a18047908a81013e127c26e894901e60a6c79f8fbd0d9a05747c3c2af02ed3d060308f789e6b11ec1f946019f9e2a144a48a87092223f44d28a89083a38dc3b9876d0e761eac2748a8b1e6a2a1c5448fcf150a13a44a489a511fa107471b8771092206f4420849b1e863d0454080af013e3f4463e8785061e1a4c0af81650e0a19245108a6d0c26186c17c86009e832a1c5448a8b1292269447e841d1c6e1dcc3d5876d1f9e2a1424887171f0e3d027e8c09f1f653f3e4a489a511fa2a1c544841d1c6e1dcc3d58a8b1e7f047c79f4fcd9292125c5454fcb861e0e727dec1bd11fa25242118f1f15060dfc3698a211f7a04ec365874d0d3e0f643a3c7470cf93ef608d8461031e0f5416f8fb98ea61f4433e46d3823a02e4369813a8a470c4426d852308893e3e75f84469e6b29fc0308f349f0f126c07f871701d218147dc4f23808e0cc23a3c0b505be064239fc3d51d3219da39cc33901723e3439d83628a3f12543028453061e0d947c383608a1f132c1e441bd9e460fd447e89491512068427a85090a26143c39f8a811516125c0de8a85086e269426f809f1e863f3436c86db055e1db43d587470a3e2a0c2118a7f00c2162c39c451f892e394c18787050c0a186c7de41bd92922a2c24b873f15023c8c0d085130a1213d447e84db1f9611cc4d2809f01e63f3436c851f088a111c188860514fe1cfc5408f230342108c4d288fd013e02bc7e5861f1516144c28481bd1f1d3f2e4a48a8b092e1cfc5408a891e460fd447e89a5013e03cc7e78a7f00c20c442c58fca9f9f25240d08199134a03cc47e873f1502027c0578f230a262a2c31284db092e1424544842315061bdc54685d51f1e181422387570ebe1a7c36e8677096a05da7c7ca89151a2a0c2ea8cc1108221147c785950b263c3c2f285a30cd11bde32486f69f1f25246618cbb0c6219b408f8fbb1f1e39f27e6c17702ba05947df864f14d93f2e7d987388e7f3c8c0d08a8907ea23f44a48425084229fc5418061092a0ce4545858b06c61cfc2df8f789f931c141d9866a9f6b18847da4017802e04427e3c2fb1f8b19543444fc38ea61b9228ec0f70a393f0678784d09f7f19bc33684d10aca169c2e44ebd8b0e16542c986331e1e3af27decfb914b53eee31f86491f6a2a32056c3b901593ee6150813b08c618da7dac5d50ced3ec61e180851da93c8e54489491516125c47e8f2314fe3e8603080b18b1602c2765c03d1d953c8e0d084e5151606647d08a8d0c42269454488fd1292127c7d88a81013e10547918f431f693ece26f82af0e863eca7dbcb8909be2a34544833706820d0c541837f0baa0f54659874f0bca0abc2d5815d02ed3ed626f8497023e0a6c72c813b0c0a1b3438282af0e860c3c7d9c17709660e727d8c1a109ca127c28a81991f422a2c7918faf81fe1c5c18e866107860f2c1c28fad808602a2791c9a51e462a127d5c3830a893c8e7918a8c9f533b643058ebe9e47252427886211e453e9e71886709f4b0f547d1c4b10ced3c8e07984dd0866125c08f829b1cfa1b2c36680a70ec239743de8337088a3df41878f229f43139434886490a2a11b437b4f9f896a19e27cec1eb05793e6e70b80ac9f333a1c34f8e9b9d363872776c0b501723bb23d4c4990f513e5e31086769f2b0ad426846a188660de41ba8337061e1a847c4ce5d08853dbe7b780b51f1102c67bc80b11ef93e4e0b681949f2300f403d401b803604427c7c5bf0fa93e3637187510f453e2e7bc80b11c453e2627985f50c4e3dbc3e780b90ec62a0c19b8e6a9edf0bcc7b785f49f0f1184318813c9e6b162c79a4f85802a01ea79ac36506c60c3c230845f027218cc0748f349f0711043194f818c8a3dfe31086789e23181478843e98b560fa41c64f7d85363c127b9c4fb08fa0cdc238834109a22a0c1be83d507ae175405a8f7315193dee32486929ef3047c14d813c9eef0ce41eb4eab8b163aaa7bac2fb05ea2a347848a6c9ee70bec0ca4f71870613427b7c7d306360602793c717063a3c9a72fce5f08853db626c850302be3dae3b78e8702f53da60bb81e983d205ea7b3c6a70a053d9672e87710a053d8e74c83d49ec31d1c3ae4f4789aa182c7a34f5f888a39747aec7710a013d6e14d813a9eb30ce475c4f578256008a7aac4cd07e50d4e72e876306a611127a9c56b06613d462e58f4f87020faa7a6c5cb016a0ce41ed4f4b89660f5a7a4c11f02753d1e2808e5f088d3d162db866a9e8703a407887191e83186c52d47c389be03cc73e83110f853cfe14d8e7c9e7b1b843718e5d0ec6111419b8f249e7715841984f3989361c62738ce710c653cde3b68e571cca0c3c79ac60508a5) (ReplayFast.packedGroup 6 0x13cc09089a502be38743718763067623f47b786431d82210c41f86070c120b5c3c0871a9ea302c409189a5032e28840af84f30942055c7e7811b1c3a0bcc371831b0ec61f4c19c867d1ea22a0a7ebc1230d222a3454586210912144c05889a509ca065c51088fd094221044228eed0efe29b47eb8ebf94b63b6430582951d7d3f5e03c82a51c7a3f3c13985c50b8e0de411285930a893ef637487be9cab39542814e5b8e06140a0a2c35f066e051272bc08501512a1e32a868e841711ec1bc4123950e02c40918e5b134a13646248a5b15122a2c24785030ee61db472b86050892082c7de8a7f1ccb0a547324fd580be05627dec3130162127403c8fbd1cc13f4e2c58f429f0715fc719420b950e02c472d814b02820524091810b1892395c30b81c30c0a269426c8a8b091e140c3b9876d0ede1a7c1054f438c4a18ca105c19d041618947a14e57950e048c27480b11cb603a44d284d91516123c2818771093a1c1472b8f829f7719243384f8395122a04208830f1fa223f27bac34107d5395e0588123093a13a4382830f134a2a1c54484d91516123c28187731892296c38b8a7f082e162c72b824f1ec9082e420884503c23dd40e4820b0f2d396e058812309d22a2424e8a87089a1c64545830f0c0a123c7c18a7f082e162c7b28e5a9f072a1c54481231516123c27480b1093a1c643028c4914b603fc540841109ae14043b9876d03b30a540ec4f7389620e827b2c76d0e7639c27a3c46d08fe054a78ec47f02a93c0e26683c69ddf011c6f9c56b0665347619c8e3a99e31354242840b06223d7a3e2cf65088d1e3e1998567078d1b460ca8601817a030c01145d38c62354a2e7c0b102ae046c312876286270a3c0ecc6250c6d0516230833902f62a0c05a87c48247048c53f8a87150a135424280b1108221145448417028a2a2c2c584ff0ee21dcc72e873b11fa07640748f47088a269452d830f06223bbc08181091502173c51081270626017c036836300460ce40b58a8301920632189c0b1150e2a1424284d5024629fc5448a8b0b1623f40ec80e9082e269427f87711cba11141878eef06222a042e78a21024e111c30283130eea1e843b7869f028a056423685d30d2635ac612842f1e060e0468e45d38c9219c42db86010bd9173e27f87750f421dc4157876f0e9a3a1c20b815f0f4605dc541809907020f241b2c5b70be507665438a85024629fc5448a8b0626135427f87730e761db42c58145082e1214058815100be0d941b1845f0c661814220860b14b633c40ec82768b83072402e431389aa13fc3b9876d090a3dca0c5c6d10a010516543812314fe2a2420b8a8509aa121405885010ede1dc43ba869f1cba1e844d2814501d205042228447062218145408a8b0b163bbc0ce83130702062c54686930c42347433b85ed0c7e16dc334418b8bc619242e083f31f06062c239868e8b8313ec23d84711fa90c4e5438a85024629fc544814501d22a2c0ce84d5082e121428087711cba111c303858b088a0c4418987750f421dbc34f8773086610bc54185f10baa2a3477b833915021db420b84ed1086210441f88450b96174c2e787691eea1e3c312868f0b82310c3b1862b0c5209fc7188df29e07105c1ad85f09a3b02c442088450b963dd406483f3032a0d240b6879714da04247814145950e048c53f8a89082e2a1424284d50a021dcc39d876f0d3e02c442088451a3a017c0a2807300da0674545858b06c60ce47dd4d1d934a2a1c0918a7f1512105c54288fd1516162c68e8a81086202bc188809f195e1edc6544d1d81622a1c542812314fe2a240ce8127090a105c26a85010ee61db45458f7302ae119c7e7858b0eea1e843b7869f09d634741c08f83151a1a4c31086330c0a3c7431f84cf0cf20b7c06481949e3b13ec2688669030e16dc78e83f29f0713ec32484d1030e3af268ec0b1150e2a140918a7f151206740938485082e135428087730eda2a2c7b9815708da162c39d876f0d3e10bc54183391dee0d7c7e98a8d0d2618847c18d1c9fab1a3c0c484d09fa71dd43d0876f0d3e17c4300cf750c013f3e235847d02ad3eee54180c91eea1e5a3d1c33901721e8a7b9c28f0c4a310a75ec5e307e51a762b786108c4728842dcc12702b10cfe23083d6862b0fe471d41238162128c5438a8509aa12144208845134a01e454585030ede1dc47438e5d1db2296c152812302b2054408d8129024e049408480231442057c0be8e1d05be0bb45468a6d0c9207ac0b882bc824702c45438a891516121426a85030ee2397476c8a5b054a1d0c3b78079086613b4421883f11fa10740ce81271cc603a422384450c12181c75e8a81013e0c543c284b302c2058c0b283a105ae16e438d87810d3a188c19f81230ec13af654384851512135454585030ee2397405880791db2296c15288fd033a049c73180e9088a0c3c22386050212040c27d841d0ee61db43b7869f0e9a128c420884509d63f3c20f8a831dee3dcc1bb85950b263f547dd84c902d6189424080a907923af42e28fd29fab13ac2628383075212043348fd39d3a1a4a7ddc4eb09a210ec7d34f73908221141a2837b1ee53bde3248ef71f753f3e058807909462104422837306ea0d141a1859500463c3c0b58f729f7b11f43128fbc9f9b0bb40b38f2e9f7b0ddc7a1c5870c651e8e09087a29d67)) (q (ReplayFast.packedGroup 6 0x2a0426f844d061e06d41fa842311fa2a0c04f8e530e82158e34f81bc8a47048c0a284e10162128438c8605089a0c3c02a81b507ea3c842108a7f15122a0c19c8d4d15162a34249858b0c420d7c7378632828b2a1402a80b1024612842b18a8109ca35345458a8d1512122431089a50b9e3afc0748a85091202c409184a10a2e0fd426d8145054a28843bf8a7f0622162c29188fd05e63cf23bfc15f0162048c250851700f2108c0ac88fd1506046c04f80b91ed1173e54285630246269402a8a8b016212846a68a8d0c4212242e78ebe8a43048475741458162049c54284db02461284152814502b205ac02f807911fa063453f809f081e02fc24383110a422a0a36ec4431ec20e9236dc4430d833a9c31945cf95022a1405889a5054a054403c807311fa02bc53f832f013e0c446384563950a10cc02a80b1024612842718f210a2e29fc1fa8421090e2a2454184ef067235345458a8d0b1618842ea833b0ea21f3c7d2433b8eda1cec3b1863b06c6046c1478fd4828b02c409184a1108221140818109004601b4152815880fb1b043de40558ac629fc09180b111fa26940a28a81013e137c057807d00aa312452d84e5032e28840af84a115120cec074814b02ee328c36c876d0b9e181454584931fa5173e3828cc30bee094c646433b8ac6048c05888fd134a0514540809f015e015403e8c4914b61394250844d18ca17dc19d4563824602c447e89a5028a2a0404f84df015e015403e87a907ea312452d84e5032e28840af84a11da2108c54180b906fe158c07481770daa3a1c3a6833f867e05ea2b1c44d18ca0c940e1833b84ae32320a2c055024601f43d483f50162312452d84e5094238fc2108a7f15122a0c2e787b31f92181454584931cc901f605880551892296c09184e5134a065c510815f11fa1284289869115162a34544862100fa2a0405784df013e105419d8a7f0926162c657814501d2042c0a581770db21db431983530ac6070a0a2c44d18c217dc0a2433b824602c447e8a89082a269404f86910a26312452d84e5094213d47688079067603a4085814b1f6e070c1b98353089232d219dced1089a318419281c3028b095c642407d8246144c02a843709ca02c425084f500fa042c0a287050cb619841e58e17015105160918513151202c447e84e5094201547d78a7f083601f40a4800302160414545858b09261a445468621086e065c51084f5108221141878329028a1dfc536864f06762a0c1c084d102e2008c34cc349018e39aa1a9cc9f04a6321219dc8fd08360ce42e7873706bd05165448a8b14fe162c20d812309ca13d44208845016a02e40668a831cd60d241a380230b2e3c3c70b8cae80fb048c5448a8b0a2602c427284a100aa3ebc53f858b092623f420d8691151a18844d281971442057c2268719061e18143198f650f761b8c39e814480ab02c409189a5150a137427281971442057c47e84a10676145402a80e900fa2a0404f81770db61aec54584890f1a0c4453f8423150602e476b407d8246139405884a10a2a0fd44d284dd032e288447e8e3f084229fc54184870172173c3ab84470c0a19b4327864914da2a343bf86211515015619d8a89150a10cc05889a511fa1b7454080af013e319407d80f901da296c1528a8b0912015453f83110b1632b43db8cba80ab048c27280b1094214541fa8197144223f40978843107e0d3403c8e630846304c0948a8301720d4c62e80550196019c03e86988dbb048c27280b1094214541fa8433134a38fc2108a7f1506121c19c8a8b0b16173c39b875706c63b6402f8a5b054a0d4a2e7c0b10246065c51088fd1d0e1d343d143538162048c0cb8a2111fa02e427984a102ae173c08d8f8c86772a24542812309ca02c44d281971442057c47e84a109ea144c3488a8b151a122419d8a81015e027c20a835301d205243c6830f062229fc7db837286a702c447e89a51502027c0578a850912318407d8a5b054a0d4c30286190dba29fc196831119511b7631080b1024626940cb8a2102be128403c8fcf06f2161c70e8fbd0c650d4e05880af11fa2694540809f150a318407d8a5b054a32d42208ca90f6209da19dc1230d222a345458621150a12242898a890162269426e84e5032e28840af88fd09420cec302866106a603a40a484470eae1d7c72e874d0dba1ed40bb86330132161c2c583c714fe0e047768379150610244a443538c0a048c3488a8d1516188454284890a2602c44d284dd032e28840af88fd1d82296c76c8e5d0f6a18cc189858b06a629fa760c6610c0a048c3488a8d1516188454284890a2602c44d284dd086613940cb8a2102be23f4152861906a629fc7a8807306660f0c1e5838501510d4e0588123094201e477681571f9e046c1b9817b061e3e24370433b950a02c4544833b029203a40918691151a2a2c31084890a26269426e81971442057c47e8ec114fe106c1a980029e7b13740af84450f1a1d5c0668e8702fd0d4e21984f30242387437083530dc53b060918691151a2a2c31084890a2602c44d284dd0866065c510815f09e612840908f3d1c390cee0918a8b0a26269447e8fd714fe106c2c5833b14b603ec3058d1a86773f5c53f81230d222a345458621091202c44d281971442057c11a8e1d0dc61db43198123151612242198691151a188405881971442) (ReplayFast.packedGroup 6 0x15c826c577038d412e04280caa09315cc0e3504782be13640bb47b7890a1eda822c4f509f60672398c0310e6114662508518851b0484179877f0519410e0158e10a0831cd4359503f86720ffc1eb503d880a0f62455c8ad1156008a81dc5fd045d401e01d90069f8313ac7e0436f86de158402083328dbb121c36e503981c202340115037891a08822b8c5490ae140d62d485690b9140ce414858b102d40c611982748ebf125c26e80f3088e1d7c2df8f3e9ffb123c1108ffd0ee940be27484eb0c2140b6008801d015140ae2b3856b0cd51ade20586b684d315b4134861ca05313ac2e3866ea04f409c6c381f91939409e0f981f1191940960f981f11909408e64a81f91afd408613b8d8381c608ca64ccc7d03f234c2644cc8903e607e46c14c89993207c4644501f8382186413848b782e61342451c8a3116e229420888a0916f105c20588b0914723044518401116d407635f877aa037108428a501998d607c4633418b831605ea80bce171f593a1627486171d0a1c12760cec10c7540560368022a027385c7ef80a89a0f341c8098d8b04aa33ea809c25304a23422683cdd51a0e09746c441178086045a808c01100263a72807c4e109321462806c48f0a05402e26b8500818b135c2088500817f031405f8022a013011c803c0850155401632784d0a007124420c806104421eb47bc50018092114a7ffc049009a1132759c1210c4a123c1798eb31087210c2814f118eda1eac7884e91891e105c7488c429ffb1e842f74ffb89560f527fcc6e50ea61b8c27980b906721d8c25583d69f0f178c72046e18dc2027c26f8f869fef125c09d4fa1892e3e82788c4971e22388a7fac4b107a93c46788813a9fe70bcc0ad85629fe3072c2c24fef885e03fc2164fed9c6a3fb40ca8797099a0d241f64fed88fa04b41f68feb8712008a7f4c3f107de11f47f3c4cd032903fe24d80fe9fcb169c1c64fe38a62165a7f0c46d0e313f7e021804708993f762c58e0e86f73f540c98191025a0dea7edce9d0d193f660228ef68bb71a242ed868a9ebb124428146b78622135472987431eb90f3e26583c2869f05b40c840bb88de11f41bb40599c460a0c2e14033823e189426a8433092213b40798f3f02be1b2c36687ab1d0e1d841578e5d0ee605ec0bb84450f6e0f3c02c807f0066033c1a7839501760c5c39686b69faf08540ca4fd582d204ac0c747c589aa1f127e9c627050d2a0e24284dd0826027c28087850ee212cc3a18e5d07422a0c2234fc98d621e2a1f1c3e308593ede08f87989f5f0dfc1ec4fa989123ea27d2c64f05753e26265868a9edf175433e4f57825a3d5a3dcc40d06fe0ce43dc4f6981e6122c7b2c15f0df53d8e244849312f101f603e863a9ec3172c3434e9f89de3a7a77dc4dd023e3bea7a0c4971e813d4624b805f1ef13d1629c85c8934b26940c146dd89b60c4436e4f3d8a66187278fc0491e1715b40e146fb823a1bec789457f894e140a2bec57f0afa12026ecc5e107dd296e2af8a5a96d737641218b6a9bb337646d74ef78ad2070a776c4890c16136c7c74ed18c6e3b0614185009d7f125c3b687ab0c76118c09d4eb38952129c15c4dd9847e3762361c6c30fa938a61778e289d4f127c28c4e6f9c4639967508f08996b3c2c79f4cad883a1412630c48f0f0921064208370908b03c43cc411981e2211208ac119001e0452546c413013e1e12545c0f30f312a260648e48950b003403d4a838c0a3d12540c0f105421e6253fc045015129b6038802294b715743354a21870203241f949a59f860f6a4a4c7ab027123f607b8845852604ea421cf990edd21060208610907f0c3426847b789aa14020adc15b0cf91ec623f81948f470bb40b3876f1d0e3cba3bfc7150e260c6c3b3c7cf1d351d5602281c28e6f01c403b80228d8b164c2ca85448c471d9c36283168a47195415d445d81723acc1ec431383da0af20dec0b902f5051639a86f48287159c1984123804602c60b580bf0319015622e8a810162051429189a500aa2a2c47e809f015e048c0868a5b052a31b2091c05502462a2c05884a1028a1384544831314fe162c2498d4d151a188429189a5021a296c0da843709ea0a3c0a1863b0f663a1c34f82cb037a29b4541864f0ac628840b684d107c206322b1c15f1c390c4e02a80b1024612840a28a891a9a2a3422e8a81036a0fd42118f1f15060dfc2b1831308aa3d8c0de45638162051429189a500f2117454084df01d2048c270805509421dfc311431388ba2a040588145134a048c27088fd013e01540da8423150612845448d4d151a2a2c26f83f5037a1f343e787430eda394c3a7831288bb02c40a28523134a042c0828055024606d41fa84e1086e128427a8841108a3c842108a7f11fa2a2454183391a9a2a2c54684930b1618842ea856308ba2884093815900be01b41b180230e6e0e140b5869f1dee134222ec493067213bc0af80b907b61d443aa833b0dd211740bd456380aa048c54580b10942353454686211e4229fc0a281b51512162c249842115060a3c31d85630f65173e05a82df0325148e02a80b1024612840a284e1036a0fd42268719061e18142b58523134a35345458a8d1512173c53f83310926162c3d78f6502a61b8c08d812714420bcc0bec15f02f9173e02a80b1024612840a284e1151235345468523134a)))) (q (q (ReplayFast.packedGroup 6 0x272a88fc61b01b5447617b8f2b9a9a11b4795495385a6254a88dc2d3109944660d881af056d3ce62748f389d6f186c75b51178ef21dbc7438e2ca22b083c347511382ea31f2888c5670aca1c127e5c04302252c2e166805480fb125c14d862500f92c061bf8fca95f72bec20b83ff16152bee57d84051601443e3e7910d8eda18ca885c57f1efd039e0b780e68f1f1e3c1e2508980e604240a84ea985ce04847544f1d854a3c727cecf9d00453a26744817e9fbf106406c4ebf81d23afa68ec0b919911ebe19287af1fbe3ffc02743f787ee347237dc2a30df53b46271842121123d3a4bfc4210a2d25ee250851686530ca483d4977870607b42da48d5891e3b42468c8d10812106c4bb48d191a2100446a48d792f625fc20188d68c7b162c249876d0c7a117c623475d881a1d72880c2eb2201442614a890e8ebb136c188858b0eb9441e14a8ad2a20b122426d8442a207195417b8a87040e0af2171c2e308b2429a171c2e3214e118c73a51018c421f2422c8e74a1ff04843e44f2587ea3c923aec4930eb943f630c86150a8943ee31985f30c0a43e62db8e3ca1e30cd42cb48418682108c24f884106e215ac87686708db7122436d46b58b321ad273cc6050c6539c620a80a121e243a23dac49f084614523aec4430eba397439e87b51ce139d673a86368b67195473c82bd071b16cc1c64e5387fa394a155ce471ec202d4155461f8c3e0c0287bc58b1ef1036e24c80daa1eb127c1a0842306e53a2e1858e8aa1e7103c06c50f181aa1afc3a550ef8d720352867c4991fbe433a420c4230682127c4208f60a1db159c2ae83708e9f162c564463d8eda1cec31e874f06bd43ae39083009e270a8c24b862105d63c4a84ac341212943a620a80a121cf16f41d04e899d12035222dc45b096d439631282990c6d3a562ae859683531c84059c2a30eda1eac3898f791c4641bc0598287051617e406e81a91d2a0692384c6f90e1206a2871c6190c2a1b9a30bc6170e31438635286fc8277189424b871f0e423a8c3b687ab050e388c124813aa1bf095c6c9509f8a6a14fc316909e8a5f14bc29b8596a1bb14b429a8596a1b715f42cb4f8f89123e3a86cc69f0cf91a76026869c9df3162c77c502ba0560cb286bc5651ef943562de85f29f3f1dfc17982869e2718dc3d98e870d3e3e7c78950d3837e09da868c0491ded408681082708a7b14bc29e85c8a19f126406d8f5320d93d161b687af06613cee2958f44874b16a40f7439f873e12941d24e078b16381a750cea1188d0dae1b58f3a868b0d140388376a19b02e41eb50cb9aa633cc09a8c22a19315ac023861088d311a426850c78aca159c22950c58912124c5a650c3868a0de2854c3f920151d9e17990a880d30a1c14581a90af201a2371c6e30ecd43061a483f2a17f192433750bd8c423aba85dc4f706820fa285cc5b70db9425684a83f1216f031c0114e5f891e135c305840a85e30bc47c04e0b9b9207d470546d386ee1b4c1ba440b88160c4472f8500a16b178c34784cb21670fbc1f98341086139e627c86551cf20af2858c29b1dcd42be209900aa15b19c4191c49b06453b862db8ee0a1571ebc0a94eaf823a3aba51ec2e905c228f27b0c49f0846167a30fc7210e461db43d086370bde187c7b04ef39de618ea854c11f02761bec36584b50d3e17d2853c16705c63aa27b9c4a71ee51f2631082eb06023aa438f84b50f9129b624f842306820dc41bc804114d9429617282672105428e24b82a30c75428620a80a10b7a0e942f987498e921e92795c6911e55336666a81f119b1427e1858439090142762de85ee81cf088c09280e69e3b11b478e509b825201722e0c3450b813b7e21984db096d149640f8821004501ae3108ede80d30b64292400180d2000403546358c6a115c31e50998c42175433e8e991f5d425e13b826f0bfa08ca84ac0c11ca1424e17a834ea123312c23686f6a11f188432285d50e7d3a1632486890bb611b4742508d8c5208ba845c49f0846145a844c46b0a2d421e278869f0ec212b47bf508589b2210a08cc11f02313e2e24b8f8a988712346214639892e18e27bec5a90b913de624b8f7c886b125c7bc40df886a037a224c56b0891406e271901a9ec7125c7b14f5f890a13547af506d893241b278fc26d1e3d420e32282e51efd42063278e8c9fd70894399467b8baa3fd433d479187e20fbc1a48fea87d310dc3c8409189a202441f446398c4a0a6c31c507f82da13ec32784eb09a141f60b6818ca07f0dfc81f4f1786120c3478b507b89321384382502580f2409211ccd071a1e08e46805079899e19ba812c3090616128c1bb5023a04a408a83bc1b303f6322283ac88106222232839c8b511520c4445f5071811207ba837c2a31fed41b6270844ca0d7027404f8a2488931124199506989423532176c2ed1dd52dbe25384b516dd399624b8e651ef91a6e02385670d35419e5a08b3b148a41967598b3ea0c7098c15d5061840216125d9d045209e2eca73dc1b1035e0afa146c627051906960d28e7a8983130c260905fa0b60aea82ec5f903511ade24986b6a0b7080c15f50518de61ac403145318a62172251cca3920a2293282cc0cd00a2018a290c6270a41415e3308276a0ab06e402b460d8bf2183251cc2f305de28e2829c053209941461768af6a09f13e427a869280af) (q (ReplayFast.packedGroup 6 0x3376310867c982f305c1ad8cdc9863370c1ad8c309b370d6c6cd51a985f6032434784cb099e0fcc23e8194a34f44fc26851a5854a468e03c8e60805f3a3c2d4802f03dd46862168717085d01ae204806a944f467451782e906021c7c34f919d0c4e19f439186bb0e421db47628a271459467e07480da944f28ac2e58c470baa288c5138e47228602d45128e2f11e946760af8ea8a33706c40d782c0a3330e6c2f3835ea32f049c0c6519590ba0a5444d5109a212248261ac1251869464e0b5818ca21f02bc2758e16a1bf188488782f09a1f343c12d90de9b1309646c45145848637524d2c339080602e44d2445d881211720a7c0290a960d6c2208319228a16420a3c14f028e12028c8d1911b3e154c6cd51918ab615546fd507d824e065c83e491b8c420a0a475c8eb1235463e09485c092ff138c4bf50c7882214127b8cf710a892416302917691d723ac48250558842453a7b3c48f1ece420a037c12900de39827adc11f1eb53c8e74e8e4a8f631ec434748eb85a623aa6c5c213032934260d0818e8c470c143114cfb858e2c2a67bd0c708a61c641df849b1e4533be67d8cef049e33da67dc24d04b635522b0c5610665068e0fd81a2991341540dd424187e610aa11fc24104ae096411f8d0884833224120825b1b15322667d82431a0131fe64481fd03ea31fa2ffc5fb0bfe09d2804c55904ba00d40dd5007a012401c1b9518d85f6178c0648fe8a317438c8bb4f49852e3d2274bc4951d2d43be2518e8b004601bc1b94f9f81721174877433f8e9a3a1c0af833e9e8b05447a281b49b1b189c7cf4d0b8da610c2681cd0b1a0609046c64d0b84ae08fc685434386860dda8c4c38707e538ee1fd8e3aa1330fec84c51878baa45e2823c15f1ed61412760c48f1d8107a60af81e9208d461626c9047055e1dc4282418b82be123c26c818aa083123c7b6501d882602847ebcef51f8b407406a44ff85f205b47e28e4108fe3f5a000c54d06b6000482083168507123c2c584ff050618ca35bc0a10d6d42ae24e810b2155460e2fe822ca30315340d2917f862e1cb437c445981221ec21b1c45908c20d8a71cc16d0caa38e2099c49508c204cc1b14ec3893a3b0a3d7c49b0f5d16c62d881ee9bab45fc6c5824b1ba945fe11b823f1b2545f65d48bab09a145ee2478220a2f31d3434f83d89a4f125c151863699fb33f41248d9299d734bc67584411a4d45de32484e50d2219b27d1c29912bd0a2e313828a9deb135c20985049d333bd476b467f81c20442231c0791ec10f661ed83d908be3e8a0c1c4630cf21f3c3e98763063612bc0c14463896a12b4741818287bb1dbc34f90830ee6188408f82e9016506060c0817f08c2118c25984b507ba3a6433f417b8172057c0bd86e50d763b5a8bac0270a920e648b9c35b062d45c68a98b1f08362d0a687cd0f04b233f2540c11d1501140e26c8502a2df03a409a851e96df031c5b7516d95ee1754579445d8e9a3a1c22e44558ea611541ed5167880e12967a5876f0949170603885c0a1231a448484a3d85ce28f28a4c4852291431624790c48677124c19d4f1185363c428afc4090be1404e21b90129ff3100c7fc47c389161f0a866cf350d1916d61c185b49f8704848af44a58172101c8b382210952129422a817f1f8643328b5d13f057545a62f18a86a2cb3e648b25037883240da8b3c4070a0a3d2c3b74a8785ee2a1a8b2c76f0a09458e3d68138a2c33c7c8688670a27f10f421d822e8cf719f422f867aa1833924109914296df0e04860452f96de14bc5904b6f882e44fa421c491023a0bcc313884316de12a415c515f8c4e0ae27a5c74d1d0e02e40c0817f08c23d2a8a3c07922b9441614d829512b53b8615291468c5b4414770839a8b031604316515d894602ec0ab515b85320b9c180515985463afa41fc439107d429e08e82a3214d455e20e8220a1b343643b75153a2a6245420e8b20a2ab0f241e58381085d454e20c8417123d454621d861ca29f0e041f7514d9c4607644ad514b8c16076236fc299091e048417386df060138962518e24a2931354221509b8392426a8a3c0791cc53ac627b8eb086570cac2264f31883201847984f37820219c275fc48f0b16448420b87731d7e3cda85bc0c1216d4516396878888bb02e422e4eab80c23aaa22ec45d08c20f6a8a1c381083e3dd28a0c2f70bb5395620384d70a021dbc743874d067d31062a28e6718810cfe1bf80b9067d14be20b852e8d83136472a9046888f1b04223513f880a2c6a844c2a5211130d623a812918693cbe0af8f2e9f7318140ec4e3b8baa3ee471d513d80960dca89dd08513b13e763868f9ca27317544ee513785363c44371513585aa0152899c5b722631a4c3374edf81d219ca1c8c3911dbd1ee620687b90baa0dfc19c87510e7e12b43b1512f882e104458c452f87fe2cd20d6c52f035918462b38610a25b351c0fa8d749f7b189414c8fbca25718148725129862222ba334ce951c6619a2893c2d314c911260258448a24b311c3b686e2a247105c24984e91e6d448620b82208e3b11ac1f646ff8e3a1bfa7dece2d1f7a311a7a9c44d1ea61c6218ac339206e1dbc3a683149cb7396c39247cb8c421f2a106c2a50419039e08180e69587123c561510b8946042c3d74ac38e3e1c9434f8703221526ee56182c7058626ea561cac305a2) (ReplayFast.packedGroup 6 0x242a512c0c912052536048817f129a015479084a109ca353428b89b510aa214c51881231d8d2536790894d20d22a8a4a6c4e50942422c28b83f520d226d44868aab129702e40bd846119bd23fe17581808f9b1d6c4c445498e820e8222dc9a31e420154272908b0942145c4038805136a26cc4d589890c42420c1728e3b0f9e11843898e29024626821ecd08f08b61f320bfc17f152e2a3c02a89a7053215220bfc94b15322a5402a89a701221284271851711fe0fd42108a91058e29bc3ad8a2302be0bac05c83d902fd252e8348090830317541ec80b903010246048894b152904ee09d8300929702444a58055129a288c5128a9921d62a5a512c091129625345118055152e429c88e8a6e929b42444a6497d82da384c17c847f1c7206424a6c055012223fc4a58a99152e0a8c8528a6f212602d406482e915220c0420485d522f21c7a37dc0c9212515261c788ff015e027c37d409180aa127c79085490122253449484e51a9a422c4ac894f015e23342ea809f18f2084463740918a923c8424f84e5211602420dcc1b9034902466a680af00aa13d44be89a915362a8455185d5058e43ac5388a250c9e1e4c17a909302da11d404882e91ab925f602a897d135626cc4da82a3214a43ac4d18989212602d4174909892fb015460589031216243431085d5058e23ec17490990cfa02d43e99093063625f2605c055013e0a5c37dcc6d0d2b393c0ee86950a9e31d234ace4f03ba073c0ed8c7518d2302c0d281b9208515264d88f21093e015455d8a9f12aa152455780af1212027c24b8d4d157a0b1c53c8695145a3c4c0af82eb0c0a467c37d4c6f85d231ba2a4c0551e422a7c24f8d4d157a02bc48482c7013e29e42a48a2d0d2b0ba417a8c6e8aa71a542a94d239ff21d8c25781bc99e7057c8b98eb496e312545b846ad945e048435646699ffe3c2a19ac649066a139475386688e731254030873899cf28bc14d893e98d728b4517858b1445307619c8aa692fb3cbc47a493388fe389c03c85ad1cc51df66c181d704ed1d560eb82708d93192c3648f3a8e6b00b4673436b86d6152455745538aa6268208cc49102311ace00f802102e620fa34ac0f10d291ab64d9890b152e2aa40af89a48d2b03cc53144ff89fe3382306c7950bb3181477d456d89263fe22a9c0f701e226b22a4c9551ed226c21b5ca2d05f62af218bc3b506d50c161da80ae83ef1274382408183ea07dc691893303ee348c2db81cd1a660c143068080860b07dc69181d71a8207346998573062e34f40ea8c1d005a0c142a9834d1a8a093c2a486310b221e243968ae50b7a339a2a8c0371c290c5e0fb8d23062e075460e43178aa234ec0fb8d23009a15bc0e183171a8a099469c81cd04f634ca2a8c1f703a6348a18bc1f71a460c5c0e68d32862f15440fb8d23060a0d34029831719da00a409a80670d661dac0eb8d410c62176218bc1f71a4601342b7856d03850c160fb8d230b6e0c1460e81d7039a074c6a08d331a760c5c69e856f009a070c34a856d84c615b234ac04d0ade070c3068d450c620ccc2fb84e71d8633b409a897d06ba34fc1da85f8862f07dc69181d71a8207346998573060a30740e98d3b062e15246a2860d84ca15b613d8d388a9308d41ad85490c62053c2c88ced0f12098c3be860d1a710c5e2db81f71a460c140e981d71a8230741ad8d3b01023514127863115b90c160fb81d51a4507de2db91c6834f037482e40819e3e15b47858755004a013401f8317238a075c0e681d303ee350c6798d632382432c69a81a701020c1402980670d5a1a5406e808b1a9107de0fb8ced1a7a350469d8d3306b645d409a80530d5f1cd43598066862f317c63b8c711816075c0e681d30aa631d46348c6d06b615cc029813500ce1abc359872d0ed60c5c2de858e8bf317e463581f518ed472e69181f51a5947261088e4aa38f07ec0f88d428b37166c7e451c5984607dc60e459b8b3607540f98c1c8b37166c7e44925924a028c4774fc983e607e469149278b223f24033459b80be07cc2cd8d451e3e074c676815111a6249a2cdc1f30b3624ce0e98d3a8b3707cc0eb8d410c62166a469c13511a516962d281a491a7234c05080a31195234e469809d1265470e0f98d468b37166c04e80a113fd47066b6835b1ac546fe0f98d449ae707cc6a0492783e634ea2e9cd730ba635b22fcc1fd03e6350a2cdc927014623c20d4c0dd0bf209242cd413b827606a2059c625027602ca1b1c0610546106c2c583010e421cec3d583631d2d04ee08f813a908b18043cb4123824e422415291a502b20554215806d0206048a14ec29d108946f608f8f1087b31ba43ea86e50ea602e42ea83d8a37741548dcc5cb0cf946de15190a4a003013480051b5834206740938f929ed30b9c14b8f6887b70ce420183daa29339748a450d989b202748d5444581e61112866d0d90b853e561598f949f13186c83d4f779f124332729c4e308420f1228fc4dd01e605da09cc4031eed04de26f809f1ca504ce28f80e9026e04e43188132a36713a426851b1824e0bd47c951af8942139428b51ad80e6055a8d5cfc50a0945ce19f86d49fbf01847ef50eb823a0a8c3e44e998f5643aa10bd143042e39226e1c47b06e5339e2a6917299c305b432a82f90579337e1bf8e9907ad305e60b8ce09833339c66f835b1831))) (q (q (ReplayFast.packedGroup 6 0xf86048849305321194243816d0c9e139427a82f51c56064423784750a2e134447f86ad07c23e8460e855288970154232890b0eb6112a232c2f91e55112e36e809086d70cd41b5828f00aa0a4414c85f514d2214442784a1024e05640aa908900da040c011860123250dae19a8a9100aa0244786805519f60dac780844a86d7124c3488a7914fa162c1748e76866b065c02a833508ca0dac67d844b8bea251c53d811f0c4a112c53a85ab0c0a186c72c80f114b116ae2258a750932047c27287a907ea2aac382906f061e1b343358fd1076629c2225c4e51df63cfc30286cb0d3e45dc3368a7d0c7e1a5a1b5c33500aa065c2fa836b12ae112c3068ab088974204767436b866a01540cb85d906d64204225436b8bb20cd402a81970bea254438a85ab054e251408a836a8b57254424486250c9e139427a87950c0a186431b85ab0f7e256439387cb85d20c0238ac05508e63f1c4ac82e905ea2fd22ecc16d0c9e119419a8055032e17d427284f5023e17643ca86051dfa3e2c0308a931c7e02bc54e8fbf013e2e3a2ecc16d0c9e119419a8055032e17d427284f5086e12643d49081202613441538ca3013e0b4452f83a90cdd16ae0b6883f05f23f1c345919b0b563a72232c33500aa065c2fa88cd058e0b4447d88f921021e542ec88ea866b01540cb84e50d2214442898335119a242c09d890c866b17d423289590d5a2afc42a885315320b4453587150e420b1c1808a7d05be193c0b682bd057607b40f582250d8a081419a81948e2b047c3d58f111cfa2aca232c4870bea0ba42328abb0dba1a1454b830115521c7c39183410d3e1aec8dc8a3088cb0ba4163846512aa29e408f864f02da0bd415e82bb03da086c14387151d46029c3d98f411cfa388c54a8aaf0c0a42b2232c2e90d0a04ec180894f128e1c7c06482f50d3e3fa42e58cdc80d70cb4232869100aa01ac0cb89b3125204ec4da406b8d2223d446e89b50122015417489b313620a64249858b00d61f2c83e8645134501ae04884930b1601ac3e586450eb6032453948f591ea024247fc5f5012223344ab895912aa124c174858b00d61f2c4a786450192424c4a348f591ea2372232c32d08ca015247ac9b312523e844d847c9823e23d236ec5f512ae2afc08f82e911fd17d614b829912ad154e174811f1d2e421c36544878c4e189455f446593660a647808929100a201c09d89b50c920bec3458e852316154a1b5c0fb1a210cd623e8f5700ee0de2196c335065a139402a8a270332128451684650a2a0dac168890119f621444278a6914f631243278795156219bc30286190b6e121c554817f22822afa243c3f50846406c54b8aa1013e1b721b5c4a109ca14544d983f505ce0dac8ad89a70e3e108c7a589aa88cb0484348851308ca26cc3e489b488cb0b9c09084f31c5a0b4448086e50dd22afc53486bb0faa189c0bf8c490bea19f45548ab1095a172c5188337068211942438a9694633d3c1f88aa3154128b602a89b112022aea513c33511ba0154480890a8aa704bc153855294471a4471f40b38e420a6405948ff86023b7474b48f580c2125414b8e9902790cd619a8a2d00aa23d4517841b1312139424986250b160a647798a270b6e28c434ac691217d0cd619a8a2e8d0b0ba40ad8ecc866b288c47a832d066a24fc02a89890532289c03c8a310d2238fc83580af1826328c0e981cf029607746468c8f18ca32ec01a854f0372384219ac685065904ee14d811f0c4a0ba4852813a865b0cd402a906901220cb448588f5121a1894484829922490cb602a9069065a26245178a310532289a196c4e50942145c1fa805520d202441738121065a26cc55d8abf02be0b443138f9911fe0ae453487411552129c2588c4908422ac45508311013e0e72196c12109e61394250851700aa41a4048834d09260a64312836b13622af40af8e2d1dca3e646c682b90dd23fe462482a50f66086c2568465154e18ec80f835108420cb46a7436b8c4a0a646238e7322b50cd60488055066a0dac3568ce70d2a24a44ab8fbd12a9339e46e890b1f7a242234ac11d1f320a5c34a46ad957e24344ac8fa115790dae5188ce7144e262219ac05501220d3433a86911a9a3cac807846d05be0cd47258d710b96178c1b5858b0d59337e1bc837506423a2a637ccfb14f9154e2a981151a21302e19c84010baa3fd47cb4aab81d203cc06d8a74954702d47174a9f89a20eac7cd4a9199f629ea547c2c313451b5e31082a31d423372361c6c30dad253617a8ddc92071ddc14346d7823e087436b4901853246723e6c11d226d1a563658e968cf704843bf828a88b70ba47cc82971d9905fe20488fe82b71a7c3a685d5081219ea048c17f1e4202442508055129a116c34a84e52116145c1fa815b02421f3455487c985321f223e6cf990d7223fc05c8ed7153d056e175890b1212240c3108e2d0baa056a34ac45b11ba3c844d4805505d626c420a81811356108c8458d59097608447ba445b8d2a1f3479089a90cea116c4d8469592021a5447a816d19f623ea34ac90100aa3c8434a8127151e289a34ac0af00aa468c1478a2702da2a4404f869495230b1c53849019e4202bc8d7842312022a448358a9b824e0634107818e952301e402a86951cc231b40938a8f853228ba480c90111ea24244818127031a063c05a82df2132) (ReplayFast.packedGroup 6 0x206c1698846828f01ec35383f9061a10e483f846f08da05b427e84fb06160a6417482f50f2634240a384a30852376a1cdc30d087241fc24783030fb222fc45a882f06fe0fe4854876f0ee21dcc3a687430eda1eac312829921ca3cfc31d86071002128c83988a9073a0e6c1fb80a30ae11fce38a807b091e13ec35388510fe622fc45a90a90ee61eac417909f024e3cfc40047f390a21c5403d86a7091e13ec0098021003e00643fd87f31036149485487730eda427c093914b07ba1fc23f9c7fb0fe60b4c42547f38ef21dcc3d584fb213e049c79f82d30fe51fee24784fb1102204c44690a90ee61eac84f81271e7e1fe2228ce2308a23d6a3f3c21519c11c5632a823b00f6123c186843920fe13a43f38881103622b445887790ee61db43d5862505323cfc621863b0ff61c5445047e78caa08ec27482f902da01ec24786a707f242a43b987750f561e843f38f930f62049c2e587fd10be3cfc414909d100d217e45d909d10951ff63fe909d0fe51f9e353807b091e42a43bd86bf0ede1d341fc830d087241fc27e80b5207e3ebc2e5872f08fe384c42f8817114a38bc3f3485f885a21240d0485d900620cc169883090ab13d4186843909ca40120c0c409030120f60508cb08dc31b846904839901e027c43447ff852e1a123f6c2eb094914268da909289071754313867688bb0b4c41e40d781e63d2203dc30900260c2c00f87ed01ae1ffc22e882d1136142403d88b30156120c04f849f052e31b40ed81dd06ed01ee28486a7026221cc06b845d0fda1ffc009801f00323c84453807b00c2214441c80cb10a92146186843920fd1426098887301ae0c3421c819920fe035c0cc813110e61174241849f10a21424361485186120c2c36ec37303be0dc2241c82d0fda22cc04f8013003e02ac35380d7118a10243ff8019114e01ec21586dc88bb04c4439845d1072120c05a909301ae0682241c45d10721fb446186a7026221cc186843920fe20b476d88b288bb1fb406b87ff11861a9c20380b9023a20b40af8f6b1c6d035e353848301ae20e4461882d09b21fb420380b90242411a06bc6a7026221cc06b88c50b961754464865505ee1a4434540d7890620e4416815f11361fb435380b90032007c065813110e614ec29a80d7118a1794204894b05ee22cc09082e7134a214466d40d7905a1fb405c8309118a10244a5845d19ca22cc35c842501ae229c86e805f1831214621288a6890704c443984830eb2230a241c13110e6049c0b687ed0d4e101c24188c905f2065441680b521b22142241c6a70fda101c0988873024e13ec18684390cea427c24184a3093a088445388bd0ee21d0c83f882d11fe22ca42ac0b9182921262518309061601e41b947db8c8a3ed23dbc48f0f46140a370c5131a311b760308c0e86c3126c2748309002600841b0844c8d67027463d461f8d260cd2205c407080a1faa098c40b0262215435386dd0dc20b1c244882510521f7c20484e50d661fc415190a5105e1a4432491770cde18142db82e10c3d1ace20482a90d6620bc172815b0baa1e6c2f887158b0e4092370c6dd10aa0c2447a8821104a41ec161861b10151b76205813110aa1b74163848f104220a43ef849b22ae1dcc3b6848f061213a489587048dbb102c42a86a709aa0b1c41484050a0a1dec39386d785320b84180440b8dc221521b0c9090e0904c642a86e110aa04c4274830906c2127462487050c0a102c24790e50f7a1c0c3bc862f8586202a205c13106c2312442a86d70586217a1b0c8550dae04c436e87db0e2a13a41518ebf11f504c636b88491146109c42a86e1218a437435384ef0612217445288c1117622c419c84330f6e135467883110816397c3b787731bf218bc31888610e761d846ef836102620a943fe485d8dae2124451842710aa1b8486290dd11f60c242c58df910ba22ac48680c49157004c010801f003222ac3db890d8ee61db445cc6250532310a42ed1291171212636b84eb0612004c186801f085e212218ac4050f6e1dcc39d87710e861354246833906fe0c448cc83148daf215435386d710ba1b8486e84ef0d220b1c40b90330fe20ce4603807d823e01f2485c30900260084836907b1213186c08846d790aa1b5c3edc2c710511b5e42a86d70dc30b1c41646d790aa14ec29a85e521ba1a9c37090830fa21e843e785d50c4213bc36b88fb067210042c5823d1c1e381460287db0a1a144c19d46d785ca1b5c47d47ef81721fba47fc311026d23ee163881691eb0b1c42a48cda0da3c7c83d488589fa066a42ec2a90d6713e427286490d223c0435948559616204a427c5870b16409443e484981520f1211ec58b22bd08e611c8d07047a091c67e483f81e6346240ed07718fd1e366ea8d89049e375239cc2cb10b91c5616387f08dc30b1c41746dd858e2092361c64f04750916250812709ea427a11dc4fb02da20fa11ccd07047208ec1228d928d5b471c8e546a7903a2214169884882fb057c370817c8a3b12fc83c42a185421472306c4e90e09176627185148b57047439c455389ca1452243ce6109463c6a225cd7318e90f860b284950622027c079878c86d719147bf86a720190cd62ea8d76865b13ac758409185de189c3618f0880d70cb4035833506d61d6c02a833506d6112c232809107c2243446682e912121b5c2ea8a252125)) (q (ReplayFast.packedGroup 6 0xddc016835b0b221e2c3588067052609ec56e8263179901060158bb70082074c5e74041806a2d945cc802900562edc21b8135039a075c5e38bd900a615cc2a58631029e2f4c16e834d124d00d601581d5176d00c61088194805700c45e781cf178e07745ec80fd16ca00d42ac802b008206e40dd40fd8062076c5e740dd86b61e0201acbdf006a19845f040358ff62f6c5ef8031179e091c1358b99006a068c37886c700d62f3c5ef826b04c22f3426384c9057e2e6406e832f046a03f467d82a5128d0cbe09781a11745091e5ed8555087610dc30e855f0ad62f4c01c8bd900622f3c70881db039e1bac5b285a5178d010611a8247108d00c60188bc70412132426382bd087610f41198bd104f22f32018c24b108210dc39886f30d6201042ad85550ab2153c5e98bdb17be2f6434d836f16fa2d9401880530aae0194031834d026a11245cc40419082083c398804117a600e45c98c8917ba08444204317886e10f401e880080831bd43b586f30d62210421b843d062e2df40188041065e15845b2432f886e0dbc5ec8573065e2f5419a834d0b1e16442f5863117c22f6c3308bde866b131421b84b906690cbe263843709720db41978df30b1b0ecc338456180a6155c37f8063173204bc0894557819a1582020c8410082012c5b28b99026a155c2b0c20f17250cd63c7832e862f1bd43b586f30d6210dc023831717aa16345ec836f0ac22d941a6802b00a6019c19a812f0fea2e6218bc047086e0c5c1da8bd921920cbc2b98bdf069a18c42c8458d886e1a6c5ed80470ae617ac2c7858d069a18c46f98bde8e6320e421b855b0aaa2f4c5ed869b16fa07e4398483983760094015803516ca2e6441c8ba2908f44fc5e6484184fa2f4241cc437087a20060a481128ffb1fec5e081f5176d1fee0fd81f117b51fd621b843d1f9511a623384688dff00ac128813520a206ea2ebc6ff0bad1fce1cc8bf6872f0e5c5fc47ef894601e42cf43e789ee11c41f384d08fdb032c0ce47eb9642103c48f478da28a1e323f4d15508611f86687824d0496093c68047d981c6044a291c16d0a451f5e1ad8c448f8b19548a047b985f238e23c0c02d2301000601680008ea313648234715892e42c224ac4951e61155e013905887ef12141fb4551892e3d6a222c06d213509262458444834f09240d341a384ae068a1c6c5570aa1025604a838c8c5b3c5c03d406988c201a226dc4db0c591b862498eaa8d4f43948a6468189d242b2323c4f10f7116ce25d85b28c3f139442044478912111a303c415213917b620a90d48b3b234446b456d8242363229dc489229512de24691208817138486743d388263f5a1e8cea9060212a4392870319590cd609a80668657139c195408f835e003400f808f06f50c0e709847f0e5d08ee2f191a883170bec2f180c91eee46a434087b0828f178c09382fb019246a40ca80f988f63d5204dc4dd013603e40bb41319d66227a065c4e50a36154c250819880f70c0c0a3807b0d4e032c448881303161f92065c23b066a0c0c0a381790262006400f80cb0d4e0f4405c82f705ce331a1e8c07b028e1fa488b87de866b0c0c098814702f21a9c29d801f0a6a00642f283d10d26032c1e98ccf066a1fba1e9c8c1118e1fac20587ec87a30f44463807b06062304759814687a314ec29a85e5060604c4353861f113d0c0e098823b0a7614d442a815d060617941e88897028e05e4353801f0032227c2ea80cb0fca02e466643d1828e0a0403d43038262447411d424588da392a098c23b00f6051c0988303048a21540ae828185ce388414c8280867b0b4c0354303826208ec0a3817900f61a9c29d8535112e2244181889f0bca175419e851307a221f4424819887a30d34200858b21ba381219ec897067a21f486e8fdc867b204c009801f1c7e220405587e5013e3302181c81310aa0574348862502421f940de817b110238fc2b6887c8263051c0bc807b02621a9c2778303091e22143708715080a08843b787710ee61dd43b687a10ea21f5c409815f09b218940909041109e3b0431991951892223421986090c0e1d8419e83d307a217b425b859d0f02191a3a8c07b0dbe051a38ac897222e20a2370c1471d6601ea06ac09d01a908ee09888650476051c35387e10dc221bc252c40705ce1292370c7e110ca1b8434888748dc305fc438423b828e04c411d886f02f201ec353801f0032032c3f080b90dc238fc438886721ba162c67446e18fc2004c00f80ab1072317211dc13110ca051c03d9117101d062e05c84070242062a0a3c23b02621c543fa880f028e21bc485886d01e6004c01081130d4e01ec3a888750a7614d443885e50baa33d437084090fc11d4640787f510ca0a8c485886d120a3bea38ac14709a621740b688548477217427d812704761c54250909e8e2b051c269c891048b446c412423b90ba091409381470d4e0be478a8f930fd202d442686550476134c186843920fe22bc46086b786fe39c2122c85d028e04c443784a1032e3534122445d8ea21f3c605444d8c4a047c3b044298e0a09b422643f98222114a1fbc0f30f89051e42e8131028e219422e880e828f051c1cdc4e90d85051e36187f308de05b403d84fd0d4e0c3421c907f028e220444682f51a12015425187e50d6e21f20a3c30d087241fc3f984d30e2a01ec353839b028e) (ReplayFast.packedGroup 6 0x28a21f1c8eb071e2d345298b5902da0c0c70982f9032211bc23e83e3200e3c1a10fc8eb0276240414b82c7082a027c7d08625023e137c1c7821f15fa28ec5888e191d821a9422c8e4d00be161c05a846f08fa11fc1bc90b5085913be751890288b3027c15182c7161a1a942e78ec4864f024412dc05905a62ab210fc2c71619024638a8b3d167e25b40488aef0c9e23ac7d08b1d04b6210410f8b41064e2cc430f85871ef21eec3d085ed00d50c9e26f837f0baa01ac145c6070e9243a212dcb3d12da1c5459f88eb1f422c74790819911461c544b68b3f167a024457788eb1f422c7471f869116823c840cc8425093e223444484090baa0a2c0b682f504b6161c277428b967e25b414d8115054e2b3c07b8d0c84b7193c15d82bd044607ac66f807700e215aa048c96d02ca024426f88eb1f42105458e821f16823c2473283d90f9e161c59887ab1ea23d8210fc49f071e139427a888d11121a446a681990c921bdc17d85db08fe11ec345859508b2061c2e0879700ee0c9c1bb40918536189408f884111d63e8458e8e3f0d222d0412d80911e1239bc73287cf0b121eac3898435050e0a2c10f860f0b4a1e9a38acb3b00b20e3c5858aef11d6068404f8715042a1a4c0578c7c842b0be46708303042a142238ac71512d90f6632284f107b1228e5448b308e1f1ac438744ef9da63de203ec4ef0c4a0a6c2c58401188e0ce43d9807d0e9a3fea450c49700c23d62448c12902b1152604f84df06fe0cfc2a44885a16610b23ccc0e90f3121d626584cd0575212e25d84cb0cd9208605190e68f6f175411e405980b2123450689df05c2283c14c88eb0d57123c35547a38f46455a246ccfb00b1115e26c8cac863f29143db8b3e84b70bbc1708b4080b3210402c8457139e207c41084fd141e123c31289df053223ac246899702da049c17a8195016a0324501840722f61dcc3b6863b0b0e2834748845513da284467081ed04b61ee418f8e26891b0a6417383d114191156203862705d2056c7b785d50ede1f4422a915688af212c02c845709fa12343ad82f5236a21ce17a816d10e3193c434c205057912364338a4488af210443884570cea04847168e870ede1de443488ea88af0b9c7168e870ede1de42818b5f08ae12347f98b510b96450c5aa916711d521c64208121167e21c482080b510c22cc405c88ea90e341945a0486f87e601ea434cb5b16be10743a880b501722d54430c3810bc63cd4543485f85a228d2427c40522f11dde34b82e9050e18fc3bb484781920fcc3dec47d1f25016642084eb109e215424880591042207c4ef89cf108e28445068a0f0f7a43943028feb10bd1ef63de870322ae23aa423c2e9052e1244423405990aa0164425caef05a629d202cc23509d6193c425886110d21b0c0b68e7b05a62acc224822500b22ac2434c5c30ede3a1c716886785a628a2430c235109613ac444888d16821c542248b3f044a016602c860510bf38f43638e308e2b222c443811f0b861dcc3d5876d0ede3a8c2488a451eda2cfc38a80ef11d602dc004484b823e170c3b987ab0ede1a7c75184910c4e210c42582971e920ba4384c697219a04f414580eb050e190438490529097193c3a684eb09fa2cf4522816d05ea342423a907f1d620df4598884b016a142242ec2d31561215649b885112d9213e42789bf13be0b3c4d6484f909e170c3b987ab02322b3c1698a62909f24dc427896c90a30b4c4a8484f85a22572425c5d5207921267f390b2908f099c18084a71cb51aae3559156908327e44208b28895712b4255484185a62a7241cc2990601200614c90fe84cf1a5c14b82668e7f1cfc0fd81fd190d1cfe65c81f91b4d12ae255873e8fb7124c2c5910c87b31f6c1bf83d882a712840cb812702a506ee2718eb081ef06ec07b892e8ff711ac23685848fe7193c15f47c78c9608ca3c0c30b061a0fac03d46a984461aa23b5ceb3127d1cc632782250c2a17fc30146ff886e46ca37ac60106f508e6021804504711bc624e86f08de71034188839e8de313a4375cf330cd21c12367c149007a0442363c5df0c562a1a122c24518951a9620e8fc51c35194e2f38c748ca319442fd868e8c2f05b415e42598f3617ba127c61704b2093c69246179aaa092c697458d891e07622b5c64f1f39158631290a285b30894301425b824e384c17c8e9d0f7246d2028c25b03b10026312805905363de4075843500a2002435282d90dfa06960d381a50511155e07986cf1cf915560ab8151024e06722a7c54f05a20b0c4ea454f938a0b1c563445988e61162298c4e90c2d148e15291ac8a3341ec3e380da88930be4291443983aa0ecc16e81d706f10e5e2938530872b089c301436f89ce3ac219ac4e521150cbe27583c484d7194432986e71fb5091e20b916f1d7d005e0058016837703ec078896c8037003400d41b98f1a052c11f40f781ee277a0d4c1970a31063e0938197031d00a601481a881fb03f43f98bfc829f06bc21d8439029d068e0d7843b087216a42b48544829f16a477440fd872a0e5a045c2650083131c25c8670806b05d409a8928805700ac5db8035039a074c5e38bcf04f6022c5e64035806a00ac5db84c7086e11c425c846717be01040e681d303ae2f1c5e78bd90a9618c407e869d05ba16341bc40fd97b215cc5b2805300562edc238846717a6))))) (q (q (q (ReplayFast.packedGroup 6 0x127427487490e311bd610a86f50eef0cf453b46f58cfa01ec09391b10dea039c3b586550a921e4a3b5c33d15711ca63a480fe8deb0cf41688a648beb02bc2739012842b17d4169885d08be1dbc74382151c5a24fa10ac2d30e520cf416981a1042a25622fac85d0bea0634169876a8beb063442e84d91ece1bd419e816d10ba117c0c685d105ea046c169876f0d3e3a8c31085f50eed217619e8952909f1754427485185321aaa424c4010e09035e06b80368e0b162c38248378c0a42e241ac625053239d23eacfcf06e51cde36284250e6e337a316c499061201ec316860d0cc2406a382c5d50be21e6c3a6869f18151696580906c86471704422410f89c2126430d8705223e043c21b84f502da38f42d283590646050a2d2c16d0b4902ce08f80b28fa30ff4679467b85e619ea2d9c4cd0b651e463c087908f9319644bb46578a4e3cf219fc3fd067d096e32a825a848b1a4412242d98cae0b62124c4dd04910cae24e832a88bf1de40c6406988be01a23bec77d045904ce249813288a3125c2284709a2323e72370c41b0dc111e623c8c348da71e0484a45b3898a16ca226c49708991b26364866a8c2724040c645ab880616aa2edce8b06f10f160b8838518810ade70b83c484c3098415b45cf85f609aa2d2c64f086e13d430d8eb70b130eec83d45719eae1e4a06cc061080603620c6c33d0319153e274861b0ad6043c38c445986160c3443742c18c9e1e4a135c26b0bb506360c685ce853b1d24274853109a21c642d986131f5506360c68589189200da0c6c571031a11642d285c2831b0a742a7818d053a1c24160429d831a1a4c0d08589006e174417a834f023602d406487c90fa20a7484086d315cd1f4646c8987130a11544c0418d87b60632384c235058e25943848b168f93162401b869305a2420457141bb8d321c340dd43d185ce0f42195c10b0655099e17482668f7b106c61f47b788420e043d3c2f501921ef41f6479382da0bd43c947338e6604623c9d19b0da11d4e7338f708e93041408586008e13170c3b987ab0ede1a7c75184910c4e0ba414b811f0e121c52395c04d06e91c8e1f6807a8e2b0a5c7db4589867a1622389c58708c5173e16885ce8da724445728ae10da629a22c4c2d3058e29ec2b8864f1c3e1dbc74382d30b1205b417a88690a111bde26481948deb0b4c4a346e98c4e3fca373c5831cd11b4e20486d28dcb01bc2b546d381aa17548bc86b88d770b4451b4259881217540ad82588d6f10847a746a588e239aa06bc2e901ae0a5c74c468b8192453a33ec0c92361187e291860f8c0246c2303c62709e2158c0908e8281af122c06b45d182da0bd468445cf85a629a22e6c4eb0c9240a4337866d0b8a438c79145bb8c2a3faa2d2c76f1d0e0b4c2c4ce2d145d15262a487b88ae30b4c55b454988da148e084852288b30b4c4ab42b9816a172c15c43e38ace0dd21edc2f902da0f6c670438b89ba39f41c5824887b73424103847f06310f4e17d81931faa01ec37a419385f608ec064847f03250ae615c872e8633192434742c1858e2c5215cc2f908fe3e4a12dc2f902da0b020c6c2c705a629ea0c1c3fd0a9104662f1807b0dcd031657d8b1315f62bfc57d84011611024623381ba80b30ba43e4405188062cc201bc037167a0b4c5574037806e217459f40378122014402c803712021d6414c862511d6031452b82e90d0a0c04528871f0e421c8c34f876d0d7619f462385cb149e450c7238aa3108103163ac885f106a20dc17b86911c82438c3ca405980a200dc04888eb12020b1c51d8127032e189414c805916220ba43428301160e1c84064876d031a311c25f908b15f901660cb909080a300dc048805100b223ac04f80c502320f4c05a91b110cd046647584df14a6049c3c982f5236a02d40648b530d6e2ab2062c8eb013e105426f838f0c4a0a641638b0d10d621b451d83d31d823a443558127016a161c57e82df05a201e425185c1158a1b4c3cb804b1dc10166480803680a3096c01bc05909ca02442508051168222344448037148a065c3ac851715de3c2416587d1159e1e8447581231e42108458e87b7166100de02c84e500a22d04310888b110e057c475852115de031442084df082a027c7cc8ff302420bcc3d987410f3617342e882b902fa12c43208f7321d20e742dd8571006e1da487d872b09260c62062c15f0c4213c470e8ff302420bcc37485cb0baa1f5459891bb0842450c05a8f4f163a0cdc249818280b32cec02c80511682123c062877b0d7e10440489067024e23ac08c8aef02da0bd40ca831f80aa02d406a41199676123c062876f0d3e0e3c20884d902ca3e041ec864505be2cc47cb80c90b962122028c09100a241a40cb88eb148a1a44090811919f62bba0bdc2f90a11014659d8059091e03143b8874309b202440288147166223ac1bf90e900a9014659d8059091e03143b9876d012229140af88eb033a2a3472a80e91662178c18f805115de2b3c78e8a8682330bdc0af8e410b96178c598817b017206f442086e51c7e1d4c1ed8b1c8123024419e8118843f066488e41198122087c4c18b5b16ae170c3b787731d0e1eac1638e2d02322c3c52a83dd16ba0c9e67082f9040a142210fc09110a2024442e8091052e0c9c47581a11f42027c20a89010276087c1f186ab0d4a0b4c16f80b50a12) (q (ReplayFast.packedGroup 6 0x181487e891b0c66110c4b38587061e01dc1a148ff8e160bd40b680c300aa13f432782bb044a1a4c3fc866d0cd613ac4b48397014606843e58c7c8e17030c02a870b0b861dcc3b687ab059a2bd42a88f3f01d200dc3398af321ee2ba2385c0c30e16015247dc0a3074212cc28f48a981863cfc597470b859a25822ccccbb194618c466141a58e1616640d248a1899e362a41dc299107520e604388388157007c05546f18e463fb22dccfa311510f160cb85b8860f3124378400980121542034c30700d1007600e83c48cb3106c450443988721a72300c0c900f61802189c6590625107e1c0841f1c923ec47944323824e3b8408181090c020c8a47cc12708da11ec2918601088a211213fc625090a10cc621827f1d3d23d620284850b160ce41af84410505238679f8b4680533fdc21a8e1f0051236e4cf80c31499236652380c313311dde3bb89708dc3178c859425b836206bc12d8862826f0c3c09b8aea8267106c030876d0e761eac0994247848e04d46108282826704cc37040d78c4a035a3a7cad30e9e2b5246bcad50aa2256a305c2fb0bc603247bb42a18c160a82468c9911f9a272a21fc2f71f0d0e665fd8c0907322e3a07bc43f018603cc07b48c9853e4402463c06121e513ce19c849309e604843128d231f19231651e8a388d0b1a144f148c386fe175414548c18bc23fc245fc75915e521fe20489ea903321fc0618818917b291406189969177244c06188e0916b23dc06188da916728fc06189909163245406188e4915f124c75c48ad8b3631da455c29b12e122a6882895e914f3c244b045b9894216e2294c5291fc5229660f8c6d019a3312451c40913b9223e2588f731e4a0e8a445c5d5126922262049186907b10542de883c910f00dc4ef40d3910e316c0698ce4910f03440668cb290df104448b486d823a12447b6486b877202ba433c0c313e120c60838672904720c4411485f8b060de2429cb470186285a426c037141920ee14d896e90730ef40b94015807602a400a801b01fd20c6061888e8e470c2c1868722802b005454240ad810a02b23e7c47502ad1f2e8168e31015d002e005801501511f260448a7e8f3323bc061891e804f014c013450f897a143a07bc0f712b51dde06189388ed712fc7814749824e065238acb430186284a0c8c1a103211c160ce86ac8baf14fc18681190bad1bd62368dc28157004c055407f9eae065202bc07f00ad1ad6022804d07911a1e23984c70d0d009e01380648baf0c2c43745778aee175c82940a5835e399c2d84057804e033402b40398ab600e4029835722fe413202bc0570d6a0292372c69d1d1a3cca2bcc0a113f9071e2bc805b038d1aee5958b3b06222c7a342d13913cd19a633482e105d2275a334c9c905de279a309ca170baa28222ddc8f3014228022b0cc5f18e2110463d454fa0f60ecc0da408f811e0e92255c3cf07960f0c2629016890341b424c84e11e89117e01d8f850151117624e8f330cd207da1fdc5a71ee90f96565831115910f6e590831116590f66061809d0146245a19ec2f31f850cee1fd83d885a745b457642d18baa01f2163cf09237a1f3a106c3e50901063620d8704825718842ea812b067212aa095c62109e2162c22e83390675035e14a8fa88187184c061833d031a0b4406b82d31456117c3b9876d0f561c542b08f3f01d231ac339803681af0b44095845f0ee61eac06b80c3031a0a8c16387151e7e03a401b867305a629e48918a6e82571ddc06bc18d01860a8c097833d0ba2046c06b8a8b0d76083401b40d785ea05b4061812f067a1744095812d08de0f6c327919b05a6030c19e884d1572153c06b42d18b760b4434245bb8b761b9416882d314391b9622f87730eda063406182a3025e0cf42e8811b0c4a2a2c69380370c0a0836274820c8d8f04ac0b48d088d77030c10ac6050c360fdc01b420d831a030c151846f02361e6438c40c3858e0854106845f0ede3a1c06182d31c5a287a2a4c625053218ea10ac20d08be1dbc7438e2d031a0a640c6820d08be1dcc3b6848f1e0a0cf4061819d042a030c2a486bb05be446415280e721120b4c41886e518d51aee106845f0ef61c9c41c818c8d0b0b1c1698a588a93083422f876f1d0e38b416982d101862872106c18d053208542dd833d041a19d415280c30a9116ee168833d224d15260ce86931aad0a762dd86c709d638c471e90e30f9243f2106c33d14ee085414e80c3067a06742a482d30ed60bdc106818c8a93030c19e82d314550a76309833d0d76030e061829d031a117c3bd872705321f2a14ec0c3042a0b4c19e8a77031a0a6433e833d120e2a943428ab481870b4c10a86f501860a740c6845f0ee61db416382990c4a051c03d82fb024e15243a48109020629e441d8c470c0221142e08a6e8e93063416382990c4a117c3b9876d14f23b846238a6e8a930b1c1688a58853b31bc061c12702da19f48d882f500f6030c3a4865523360a7401b885301ce15242b5485388be1dc472e818d1db202d43b9876d09b2123c53088f914ce189414c84071d2218ec8d58a5d0b0e05d43dc8f5f061e389a14ec2f502da19548cd86c70cfa01ec8d884fb086e127414e4749a362030c33e807b05ea117c3b9876d031a123c429862505324394302874915663ea453580e7054a15ac42ec10921a51d2633e807b2362) (ReplayFast.packedGroup 6 0x26d402a8139036e10fc4d141b791ba01ac4d7848f0f4626c20c9c06b135e064c75989888327015403589af091e04e446e80c92126268c78482ef0fa61c0c8578d5f206e26a410b89a680ab015403581b7135204e434982c103262622160c06b135e2374209848f201607663bd872722b506de02a88dd00d626bc0db89a7206e1dcc3b6848f1362162c2a441b780d626bc09c88dd2286172c275841f0b6e26c420e8ffc829746340c985130c1504e60358055135623744d78407094a262409c89b502961dbc751874d0d3e1a5c3138f0905d212c431f89a302da0bd428480b507ae11844d982991205052e8bd89b2827323744d781391362052c14c89b282971aac4d9413991ba26ac4d784a51312101c17089a302f61f9c32a82fb135e201c402872f060606844d9917b02161dcc454876d0a76268435488f88217042c62481a0821723544d788dd027226a477a87730eda068409389a1091e201c0ec8605060e113c082814b02160b04307413991aa26844d784e700aa068422e8a8f02da127424788dd09f610dc327907f06de17d41be89ab080e08843b787730e9a1db40ec8605089e0e4438b814b02920e9c4d38353036e033409c48d5818601522b8c1eb0ae122a602a80c31359227644e8dad03ea361a44ec1f103f6374244acb2b018627ea448c0c313ed222657a80c313a9220e44a80c3104d202642c80c3101121be20484031641218e16a82c9059e27223c9c51308611ca60fa8cd08e331c6462a81fd19a91c660fd81f918b11c0638081fb03f231da380cc6703fa34b2370c1f31b790fe680083f88c7b3f2480c461f9b5207e465d439189ce07da124ce5d055e147c1c88248845b460c617822c894f129c19e460f8f1a1c043f0407180e2430a2ebc06d1121170e1a38e508b8309dc07182708a0f141c23e83490f2d141e72883f3099a01fa282c1190d1d13ce20e88d4895702e42794457880a1074474439b8ef2170c4a14365892204748b18f5c86bf0df4370424787e611ec347413382661dca076c4170b163afc247824680eb01d436940df81da037a18fc4eb1f4d0a0e29685d684ff031c4834137893a141c2919014825b056c096865511fd04b60ad812d028e04b413f849d19f6030c5798af51226115c3b9876d0ee21d0c20e848f15da31242748ac105062ba47dc8717026e1832141c49d052a18f213fc15b025a051c67d80c315ea2bcc0ad891308ae1dc472e8aef1db22b04432825b025a09fc17d832284ff33ec0618aed15ea2bcc0ad891308ae2bbc3ba87a10ee61cec3b6876f083a123c432825b09f6136427e8ae9085e162c18a823d06722bac2e5835f09d60bec18783190c4a09fc315862911ea344c71884aa82b7056c09680c305062d04624913515ad0a0e0ad80c319f62bdc096867d0186056c5a48b4b0506227467d8af709fa115c3b88e5d1db22b5c09680e70ee61db43b7841d0d26227c093831f0946187a18fcb39169213f4592842f04fe0bd46fa428382b6030c491415b8506056c0b6867509f6141432786ff06fa0c7c27484d909fa3bd4209809f0ee21d0c89983a0863f04b418f828309d2442c0ad839b0c9e141409384fd018619f43c9810501fe3fbc596870b06c91416141812d063e128c0ad84d901863124274910b073614141c785c1020a1c64490891f121e181431382950e1623522e0c7e30c1d14161cd87e3122e1ca48d84283825a056c33e890109b2030c1418b31091a0dfc77a877100aa1d0c8748b3c8507240470f876f0506056c33a812d09fa030c21686932362015405780b5013a3bfc593888916590a0e0ad812d0cfa0e3c24689011c3e056c3bd86bf063e04b4061828309d61b0c09680c3080e220c17a8b37064622a218fc15b025a19f418f4365825a12740ad864f0cea13ec27e80c300aa17d404e8693196d0c7e48080c30a5e1364282877b0d7e056c0968283863e46c20adc12d050633ec061886f15de13a48858af509b223ec80687730eda1dc4310848f024e2bcc20e815b21762444575809f06ca181431988d50b0e0a3c499415b95e640343b7886510c62bb40ad884f05be02d42e0879690df33ec061890915da2bd426c88fb201a1dc472e8ed9158204b41418675024e13f4349891115d621bc541491195120a0a484ccfb01862bd426c88fb201a1dc472e8ed915820a0c3b7812d12122bca486c30f228d2426431886502b60b7c1914365893a113c30680e9061e3eca141c8fb19f6030c5748af509b240343ba87a108322bd4310867509fa2bcc349858b050618141b2866a920f0d242224905a26a243a480c8fb0c9e23fe096886982da46c417a886891f733ec45d48d78596243a454c0c301ae2b32437c0e91dc11c2e20e886e8d4f101c59a45d183623bc22b5d11319f104b62e8856b01e204b42dc8fb68ba304b4061895b0b861dcc3d5876d09222b5446b86a71ef23cfc07486050ba22b3a1b7c43706dd17460618f390e9d15ae0618055018604b416a895a8627030c4408eb50fc904b627e870b0ba211fc0968a87040e3382096c4fd0e16030c02a84d90d2604b42e187710ee60abc3a187ab0c9e0854840866d0cd600dc27585b711c222a420888fa825b13f4061870b0d261744096846f05ea4464363816d062613644b887f912e625d424786250ef21dc43b98e5d0eda15ac840803711fe))) (q (q (ReplayFast.packedGroup 6 0x172c19b817d096203a403a8b2d0fd60f6c1ce40758942122426e80750b6e1cdc30286370c66110c1478587121901d6258809f0742060c44783f500ea2cd2124c7b5149103ee429862113c6027c26e889309ca1ddc07980fb15e61e0452488e11156047c36586cd1f1e1f0c2ab869f0e86181459084b3096a19dc71e85cb0b6e1f141d040fb89e2059432282490d9a2382059c7150042278c596884d0f462d1c05580fb0c42441c776402190a61e8c40080c30dae1ddc42982a300420ba405983008043030c01047c587ea0ff47228b348f6b19d478047818f02214a36bc99b0dae3c023d1cb490186286228ec51d106e2db23cbc33f01721ae476b47839f321b523c0c23500d11c4638882e91fa51dfe00580a90a6a022415e46758cea1b5c3bf8a49025a1c523bfc6750efe22fc33a8a488eff33ec36bc9e30ceb030c33a8a191336030c3488a1703ee02ac47780c3189228345098e1f0ef61c9c36b89d302f602d40618827053a015480e89fc8ceb19d4061877f1335055609382a50a4605542eb81030c02464c011477f8186107c3ad89d28ceb19d4061899b032e1a4a3a9c2c513a51ce601b8a0d141e162c4f6473789ca19c2375c3751ef62a7a214c4290dd51cbe2b081f31a7a33b42208d448ae338fc2e440eb81ca0acc84b822a80d342f40af811d092e1884278829b05e60cf47cc86e30efe3d9425686430c821ecc07587630c6e18ec2a580688027004c2b84723802642da283c0130a0d0c7e009831e817f004c05f4137802604da191c01306451c3600988f88e13004c3e540a58026029203fc01300fd0a76009829c8da3004c3a945cf8026173a00ec01300391b3e00987368377004c0dd46c5802621122e6c0130b991b0e00986d084d7004c13541238026048a317c01321f911e600984788c5b004c3e2460f80261c22305c01321dd15e600990e28a8b004c536454380263a1229fc0131f8114ee00990388a6b004c386437b80260dea297c0130d8914b60098f0e8a4b004c75d44f380263a72269c0130f2d12960098e30893b004c2a240238026008a23bc46708ea056222cc4591b4e07c46e5445983f607d46c0430d861a07ec0fe8c84822308d43f0811100961164237860d0229044611a87e10f1a038c22c811088c3081c0c9445988b21f8222eca410186264a22cc141049d10fe2978b1f166610045a143cfa2a645c448e43a788e611dc080436f9b0a07e464d4313862632340fe8dac862707ec18943619a6207c46a3431383f232fa186cd9f03f232c2185c1fd18e50c262188c7286072ef45df84d08507249404e8578850311b423d837707660de201ec03d227904c6098880903ef0b3c02a4133818620aa098c81110b2042e16a805481572b4c06189c280f712f41e7402983f23602010c41f13c5006608f829b0051004e00984e90612008400c80c310661b0c096886509a641b4485810d0e71006603d88291026004c2748131003101ee00984e90042200c361880f10263124317402182f202ac08580c3112e0c34009807b09ee192437f815d09d200641848303026631240fb8605232a1894010906909a613642794133912e004c274801906c2242c1b7887d0266134a085c0ab0216204a098c36112160dbc40b915909a5042e186801300f613dc32486ff02ba0a0400c40ab8156204c085801309d2006418490eb06de31240fb880b0c0a2322055c019021618840bc815f060600840558eb309a502ae06188970032004c03d85350a5a18b405583351102165c43e809f0b1631d2010c0c3112e004c274801900f60c240108199033a31240fb906d0c5a1b3c30280e921ea0c4c43e87db0db1042e44f80c3105d007e1dc863c803320b4061889a80270064061889b0032030c009810b0506134c09888328033004c085830a802701ec18480130042007c29a852d00320e9c21084230b2e116441685251036205c8198311087d1166061889b0186225c061807b074e108c43e80c30a5a14d403d83a70846165c21083090b1641d421fcd610a2637fa1d3c72304261e02085c10b09a6139436183a71026203c20fc2c500a90e9e08584d309ca1b0c0618cfb10c90bbe3008e4282170a0c0098021003e0064096882f0a4a1354096882d091e204c03d8e1f1ece1dcc407876d02160f7433e87f085070a0c29f85430a5a046400980210a86180422c428385de0a0c185c82500420064009801f0a4a20b4409880303b2387a177c52d00f61a4420f91770c0a0a0c009853f0042150c185801f003220a44168525102e1d7440d81190d6d0a0e061807b00260c2c44683a711020a0c1778e571cd50a0e061889b0912150c14143a78186223444d84890a860e9c348828389a604b441981211eda02d414143a78186223444b84dd1136122403d83a7083e134c208812d0a0220cc3b78e87087e3f34432443f887e01ea20fc4e50f690e9e44b889b061214d429685971df221f21b7c7f901861fc21a9c35518790c0e3ef80c30fc90bbe03d8309061a394a160c23304e5085e1dc85d8836f2bbc574831115d5064e40e80548273047c47e4133826640da085c6211d4901ae2f086b680ab23544d9806b0216067402a410b80aa01ac4d7810b115213540c989b50f06268c09c867d0341064e03580550272051c0d0405580aa064c4da8139036e182c4c441b78326) (ReplayFast.packedGroup 6 0x9a60fe8b7a808309a41368f1f008109b6136802b03ae074c21b803505ba075431b836d17f22fac5ce8be318062dcc1ad8135055a258a1b6c1f500a909b602281ab0402022410281d500b909a626484c720bd00d60eb803508e2119c0ea8378806b10e421b881b0d3a10941b683b504d211d4414826d1cc6209c0d08ba516c22ddc01a8b96904f206c21b869d076a209a414c437103615bc8a84269886e10ec13448278d3610940d0482583321a6a40ec27b179510e640d84c7086e11c425c8467087219c240dc1d708e2119c0ea83768f8310dc8a84175837e012402281d302e91c960a5895a82eb2ddc5d28b9702ea0934277469b886e11c42338b7703fa07cc5d7802b087207541028b61172203340eb8b61174e11c42338bad06ee0d6c4584039886e02bc1c780390e4a1a6c5d381d703aa07345d68b6101ba2e8201cc81b0f8200e4015481b8ff21c963e48081175d00e605783b9086e1a6c1c784c9098e131425c8089040e080409f8b6122fa2e9c5cf8bb100722e822a5c54b03e61c9240bc1f116f1203e40b8d7d03f2203a40bc1f3101d204e208841d11cd203e64981f119051a9e2cc81f91b2a36bc3188da881cb09bc30e40e181ca0384139453b8a6a023429d86a702e5202e2cd8c7286df0dbc0f981f1191520262cd8c7c900f222c49e480590720402401c66506b2172432e81008fff193c3bf47f9975e07ec5cf437b9faa02fc1bd4703a1b607822f5c5eb0bd21c0a357c35b0e6a00b4357435586ba0d546ef45619a7607cc63644578ac2115c2048a048fe307541ba47eb8692031c1f64405880a100420b8ade880b2b6c2028ad88ac3115c476434f99d607e42b0408f840a0d3c04747e79a7e07c469447e59a5607e463a465383fa194c63c47df9b3a07ec701405d88ea11c421e805c8fb7378c0fd8d8e8e5333640fd87288f9f1f3c0fa81fb1afd1f3e6e381f11b3d1f2e61381f518551ca63948cd88f8b02046b647c3996207cc6e347c183e22e7a1e0c0af01520f0432e8e168d2f1a5c64b81fd1b951a5e0fa81f3197100a601481f30d2d1c966bd81f919211c866e781f11b551c0e65e81f91b551a5e0f88c868c77169c42585650b9115fe0fa8cbe8a9732440f88c8089df052c4dc40298052325a22ac45503ea07c46cc44559afa07ec6e0403b8076010c0a84287811204fa124c64f234e3e9200cc11f01860c0441a871f0e421c94751876d0f561c0c143863b0a9600620b3c2e906021c7c392869f0e0615fc34b414b8186052c4c5824905b6059c754829913890926061822105ee2714061814b13160884324829905ce0484312915b1d521c7c0ae84ee8443030c4e389c50186052c400898a829702ac0618455125609240a589c109221f04110877b0e4e068418082e105d226dc4be89c68f83107446f414b81861f044de84551256271409d814b138d1f0606184551256237c3ff89c70c9204c4272869122ee19bc3dac5650b9d115622a841f05b5115606191b10cfa1d6405a88df137a270422a89c7040a3382256c4d7218d12ae09084ac802706bc0094161880612aa06fc16101bd1eb6098852c8ec70a9442e40ad808a02b22e8c5d102611b3e0d885fd093912be24f86ce802b005405744ad8ec612bc256833c8ec713c431387630dc515f62be86a2826f04a409b47a39daa0f0a3c0cb1b00c225aa3a9cb1b018627aa1cec39d164501460288b1c8e8b280c20189ec80bb0174011470b9c2e29fa1e3c3c71d1e20721c6c38d1af607ec6dd438d83e207d46c84145828a0e3236bc1990a2d1a9e07282728cef27940968b448c6f119c3e7460d8c9e3cda2d7c86305b60b3416289b8891b247409688e2876f31cc0fc8d2886ab0d6c1aa8c3684bb0ecc21841399e5a1eb409c42558186123459d4253876e1f02128c25119fe368c12a8d8e84a3094468d82531a190946128825d1bc9155e2ab891d082a1c522abc4130822247a25ac70b16590f761e686a7123d0f6e2798a86879b0f34599840912390f3620e8405123102ce21f80c301650e8e06188ca873b030c4f942db936e030c56042d785b6030c16b41ef8b5e07ba1a8c75313c50a4e57880c313a109267d1892f052626e203fc1ef02da01fa0bec16d20761fca0adc16d05ea3e92059c0b3140a10044f740b3882e10144f540918b0a127203ac09112fd008601080b30042278c3d18b4700ea056c2479085149101d60108b471766278c3d187150f3201d421b849909c205f452487b50c3618344b8830f049205b43278e3d0dfe0eec2db837d165a46f404f84df0e8a0e8a124c49909c20b1c5794183805e08620bec715004201d43cc8b470f4605e4270849913c6447c624861b01d225c40cc90bd15e638f42a79111165a14643e88335166903ee1ee8e1e804300840618299142d00863d182e90042030c50b8ac306010086010871480eb213438a80750f4613c407d8777023e278c219885311c222ac36585bf071611343df830f066e3de42c383511642127c212837081f701d442687150f321e8c4f1843310a609242448f990dd2181c35c85cb066e1adc59a80b9079a035402a40b393c6042c0554075909a1c543cc87a300422cb405980fb049201d42908af280eb213459680fb01ce193c4f1824902be214c2448621013e137421988831f321ba4303812105e60cf43d987410eae)) (q (ReplayFast.packedGroup 6 0x23ac0b2891d091a0fdc47b860900650596020917702c318143af40ff8c3603fc48f410d81ce0a942eb90890c1d041e24480790d42161c22386db01d20c3c3ea40ff91c62414471848d01fe041c27d84e9086e043445d816d0c9e0d64340410d81b604340208921093213a416341078e2e245c26f87e31242036c83d804b09d238f433889130996059446b833b020e0bbc48c40ff891a248406d84e911c624542c580ff1c7a244c46b810d1cca010207fc92101b641ec025849909d210dc0a183ad0a9e41fc0cb8913058e010203ac48d09ca238c08f829b01fe23ac79f8efd0d96181434f8f09117643e403a40ff891a13944718499058e22ec02a864f00ea0b542db8eb7121d01d6232816d0c9e248c07f89171e4201d448a82d1123103fe08f84650c4a248c0b688e3092e0e3c26f8055058203fc48a86470df6246207fc4e5093e0cd428b891907ea0dfc2ea83a10e821a7c3a391788163238c3bc891c803b02ac277801d159a02c4487840901fe2b2c0b08a33032e0a2a07fc4e12216126421b813109ea3c8421280ff063a1c5c082814902820dd4305857d0abe0e143d682b682c3137c04f87d1067e03a43a085a4816302c400e8acd159202ac34880bf95aa243c0c68ad681632b54564801d159a13840d48a3302c2243a00ec01d159602ac058906d061e243c27784df017e428402a40bf8b0e118c3a740b1817e052405885871ec21d3a058c4ef016228cc0af801d1596243c0748eb50db21db405f814915aa18940dd86050b5a18cc87a8493159106ee48784ef003a2b2c0588a3302be03a475a91770f062b5a00ec13115aa02fc0588a330932138421b84f508420cac80d837b0d222b243a78ad709261a640dd80db0652041401183db0bba178400e82db8b5e01520ddc1310c0a196c86f81bb05b50dee07f831d029243d205fc90f09de12644bf8acb013e1384845900f016228cc0af869115ae1d3c3c18eb501d214c4240840b03ba31d2058c131093213840cb8127211625fc85580b11ea60dec08280bf0046465c1a484cd04220fca145c4ef121e137c807869115ae02ac566837f0baa0a2c02a403f807e1caa160c3d905810f6e3918790876b1c840fa81fb1b090e8e32785b0873335946b88c2501ba34da1c9c7cb03f607c461940cf999e033c63e436d81a2033c60881fb18190d8650588f307fa28021aac4cf005d0b0647180a113b50afe0ce863c855b36940fc8cb68087010c5c2426d835e07b41ed42699af207ec6d94241833a0d82117cfa504061fca0dbc6e10b31068e6f581fd194505d60ce870081fb068438040bd8086405c27387d8815b0204456408b918a2ee2013c35b0f121e2c39686b10e6a0284013405d85f61a34450868880a3062c17d864909f219c42db8ffd0b960c643d884730c5218ac05e84d1063e3f92020c3a3119d00060ea800103a6131c25c804104da18da020c05100aa01140d5804103ea00ac1008089040a0172020c0510fea075c000804103a610dc01a82dd17f22fac6018b73173a0d6c09a897880a300040208437006a0b7426284b907922104028808b03ae02b428984370e722eb2056c437098a12e41e483991081022e0008041086e131425c803505ba0f24420843100a303f45c38b8b07262e22000c001011601440ba81d303aa2d9c21b803505ba2f9402081d7039a02b45f48bc917ce0d544758b4f082a0372028c1d50356131421e847102ea011405681a300a21c8c1f64051808210dc475803500a2030c3a241a3973604d4002417582ea074c0ea8637037e015441281cd03aa06ac21e8601057d05d60e981d50c6e01542b484c9098e070c0ba85af03320bd48b5408b83a6075431b8041086e215201bc037141d0106020808b034602b62b48035098a11c41dc80ad03ce09020d1c08b008201540d181b70072074c0ea822f0c6e06820dbc4b908ce198428a41a38082022c7ec81a303a608bc21d843d0581022e156822f03a601040ea863700aa15a421b803505ba06ac21d843d03320734134802b036e18740df860101150afe134808a855b1a6c02a41a38356131c0d182ad008a08443bf42ad8346081c15f41a3808211c423982ad008a0afc0d181d720c10afe117804100aa15a421b803505ba1324263843b00560afc73f81b783e62e1c0db8b74855b01040ea81ab0992131c21d847108e6075c0e6858503460af41078709011508be0208001845e11cc8688263039a075c02484c9098e10ec23887f510d6395c057812f170a0e3c15f80010b0a1c22000d0d104c6075c78f804903aa15a421b803505ba06ac108873306da2da45ca8bed17e22fbc0688000845f01040e6804903aa06ac134808b042606ac02081d500920734134808b041e11cc02080550356012411782690056131c34782ad06db132421e84750d862312156c47108e611d423381f31705022e26484c5011509a60e681d708e211cc0d182070b0908be86882630992131c82d90628117025c02e40418082022c21e843b045e01020dbc441171901061348be303a62fac02081b70056080440e41b797c6074c5f58b8b086e00d416e8bf9098a12e41e484c9098e11c40f182ad057e06dc17f8c0917e62ebc3c9820f01fa0fb45fe8af9160610045824269839a09a2136cf1f0ce109a6020805503a609a4136827b03fa2e02136c1fd16fd) (ReplayFast.packedGroup 6 0x47620e877681e3030c004896f09b21fdc20585010ee21dec3a186bf053a1ddc4b480d50f2e43a405a835f12d503be061896f09b202742748777083a46ac16a80b912b625ac30d8fe122d10026205809d0342030c32a800903d2047407480f301e22cec56884e91d6e186c07741e9892e2d1208ec0090186047436c87ab1dce20ec5a2411d8012208c0af840b01860b5475a8ad1053a2caa004c11d02be102c04e84d9092200240bb81e90f0a1b6406889488013102c04e80c3055203c410a885710b6002456a42158816027432a80f301d206840618887042a13a475b80ef8ce6114c67b83cf04ba31ca05bc4d9013a030c4a08a4b07361dc43b9877b055e1eac35f8fdf116602dc79f85511dbe221a05bc0c3146603c4145400989220474360850310da03bc3b78773016e3a8c3b687ab0011102e20280c30f3202c449044058342238c476897d025722d406186df11e1048e09580c30eb222ec0cb84a10fba13944bd8123058613ba095c197018623cc3cc84a109c625fc790897b11d222c41fa812b11e1100616781ba87fb11cc04842bb9b4a07c46e440a58abe029436782ba87ef323c0fe8db887d70fac6e881fd19390fae0f9857e8543047415040dd9836345468b80dd1a090f7620a84130e290f6e38a812d13c50f460e981cd1bc209f46d8420b88da082a1b3c1fb1b410d86189831d8a261c020c2c64f0b5d056683f819881eb07e45e240db8942056200ec73720f6159c27a843709c200741ac83bb0b910076377851320f6036c02587370332138421b84f50cfe05b40c3818902d6007429985410a721bc429285e50392060a00ec199030a05ac0c4816d20f61bbc28987370ace0154010849909ea17d41d29023003a203c0f385a31e4e19a42c080c31cda03d42c1841b10f2127200ec1930f52198483d80db0cba408c0da84e10932444421b84f506de17a401481dd0a96007428c859721b60eec299814107a100763d4866120f6197434881b509c210dc27a831d0d020d9c79d83590b4e0fac1e88c49003a0b543428361053e184a00ec14b00390f4606d907b0096066433f832b20410f3616a8ad48743222416682c513c90e463e181fd03ea32521aecd9b18510d5e4f382f3131d0d4e1a98c3b1bda0d6c6f8435386a630e41ae8dee86a70d5c1a9438b873e0e841bf8b3106222c6a1c2c8751d1d0c9613a813085af01141e042b59ada358c61180dd1a690a4634e8f2105b907be1d683b307761bfc01a878e800f001c15a810083771014055419f899e130c26484bf056600ba013c54d004d02b60cf80ac812311c421d8090834b32c465785e71965059e6648ccd0bce332a0a3c3dd079a1c5209ec12d13bd04e6000870a80a3274c4e48051131a0a441e840519392274c27e880d00a224b40d084911c36047c14b877302ce12543b687ab13ae272c1e98139139e126c1928451111104e640684fd00a206844e9892d0922272414b816713ae0f4c00682fb0d8e386c3b987ab1e9203a408f813d0eea1e843b6876f1d46107426a813909de06fc4ea862521ca152430281a503761c6c18c82d70b9607bc04085ee80a3274c20e81470ee61dec3b68727070a0b7c334838b13a62724406832300a226da1c5c9c9139622e44ea438593920c04148c2991111051e8bd8888820b459425484a680a3107427e823502620a440618889091e45ec31287731d220a140a3876d1376273c03c858d0a92128c27486050b0e442c2278051234204140b585da86f724bc096896e86e3128c24d8114867f10bc1968430841b179427b820d09a10cee16f8504866b0a4414a89e4865705b417a86a900260af2194c45701860f32177cacd0812243a013c35b0ae6009c2c842d19e3e064a15bc5650cc209ac27991c8822f045c1c886ec8517030c04e82d502ee057c51942438ab2156c6fe41bb84ea17fc11941a781863aa44ca8409133506364908b370812214a0b2cea91169041e4378b3508362c6a07fc065123a248c01988f71d66248206bc6930cd90196032816511d50196219803311ee238c491892109121ba430385cb066e019448a833912321adc48f80ff122d0196471892101ae243c491803311ee048437480650942188426e84f1123e17540c689190c0a108c1528106831b248c3f186e90a42172c2ea89131232039c21187630da5059647180651892243c48f89231242188401988f722121ba4371856d0baa1db41218919188e18d438988b080cb2484019891f0162010447b806511d6126449184e50f99055616a890e80cb248c032891e81ff1034471803311ee057c18884e5067a3e64258863f0e821d5c26d40ed832e12840aa4033806601d607689128067247c019892309e203d44758433091a238c07f892100ea065c28885130082047c14d8f3f07161b2c2df830f089a1efc19b8f7921ee161c1b888b080eb12343ac891f124200cc4918075008103fe32784e503521bbc02086050ebe2482019c0f5091a238c49086911e0200ca07ac0ff01ea248a07fc8e301fe241207ac48d01ea0be43f186910a8503d6471891322ee186c46b40ed99f6238a032c6211d5e122c14d87670ada19ec7cc84ab01ea016c3d986cb1c4643dc21a80650e1e069a058c041123a238c24688f71502243c05887730f561cec26c855101e623ac27480e901da19cc45840338082)))) (q (q (q (ReplayFast.packedGroup 6 0x30c17482e7133d041e02a808b065e0306289863c81171a44042807b0cba015406084c90056084415e81f10115030602a803b176601ec1d8865d077e0ee434885c50bca15ec33084eb09a2385c80b815d04ee0a3c09f8375054a06643f38259034e0592042c08500f600ec2f080c1020e084c7354107976619741de86910cc21714275846b08fa11ec238820d1c2e405c13a8173044a1c22060c69908420e04348807b0cba00ec02a824f042608441f6846b08fa25fc05581590d52148c307408588421a4403d865d0b8e00ec5d9805509d641548a18ed10d6e144423e8471068e0f9c86d80c1010a408c1b780290bd20082042cbb3077a405c0b987310e1101ee01d8055032601ec04280671e321a64023810702fa395c82a417d84221154462864f0d52183a083c4210d16032481682110de1021602a817d00f61a4c2f18705047611ec510407b82fa00ec02a84eb00f61a4c32486710c3218543828bb30ffa064c70b869305f6021422a40d182320a2a042d02d0152046419d85b5202101ee0be80550ffa064c01d8bb309d6019c03d8085004206ec2898065205a0ef43e781070812085c4ee8e3d059a2bb2042c07b00ce05f402a80650326002c042904b0e521ab428987cf020e034403c839280f701ec0338021018605f402a87fd032600ec5d984eb0016412c394808509420a9435685130f9e088432d8e17202e04fc0548fcf0726011c068837311e623a4472884911e1088615284eb0ce238f43259020810b0664356407b80ce030c0be8193007601540dd8513032e40b400587cf00f6447c75b861b0a4a1c5c7c8864f010a16740f483930e52034409d88f280f701540c983bd205a05f43fe803b176613ac7e5807b042e19c471e87c704e9085e27586150cb6385c16d8383095d01ee02a8193077a3f2c03387fd007613ac10b807b0ce2181406180590c4a0a647b18e75071a0b7c1308668842f0ebc0238eef066641fc13a852b046505f644e8054822f0e046ec40ab918a0bf4407403b8076008410b8117045613ac33680ab007601548138221077a05f41204217822e08ac81484eb0cda3b24055805509ea1f0481383b90762085c80b851b077a128468181591d2508ae02a81170156193c325889d204e197c5b583bd0461088616782c901fe2bc420e82bb113a06e61dc9026822f015408b803b0156088415b866103b607741af83bf0d260b5427a837509d60a9c4bd8197077a06e4115913f0c1a0ac416789d906ae0d4a1afc03b0d26045c02a81dd03b60adc2e28221015600ec16a8029204600842f4836f06be0e6e860849f10be17921afc2cf066b03fc20d89d8861341ec3494117856e198405587e10f1a038c18483bf022d0c2602a854b0612015215bc055056e11640ee838d061302ac16a833485b713ec70b87a2856f015411087cf015600ec15b90c105b600ec01042db859e0b5445180fe856f015411087cf032602ac01d813109d60adc1c083c3008e064c01085e9076a084416782c905aa1ffc4e442b7859e096608380fe8443015411085130d5a0154110801f8a26007a127c02b03e6205a0c2c347118102ae0558185044300ec34940ab80760adc02a824f218210841c080ab0076088456b8ac90e9e106c2d787cf0f4e16dc51985f31f321e6a127c24f02962b32127c03b00aa02ac0c2824f084a0adc20487cf204616dc32e809904422b5c2ea82590b5e3e7c16f861714650ade0a580fe849f00ec127814b017f02fc055424f82962b220c2c05509d6093c0c2866c849f0b6c02a84eb0c9e3b24814824f0f82409c1dc83b10a3641fc3f6424f80aa087c12041bb8d5a015201dc35f061204c402a803b03b60774356863d0b8a171c1dc83bf09e61f9c1ba83250802051a01dc05507360d7c1848649026213ac356863d0b8a171c15b83b9007613cc12787e708f20c948d181ba87370d7c02a85b9054e34ec0f88d2486bf0d7c02a8ce10b5d0d7e184819c864b178c8a7820f06310c26098806722ee171415b41b183620c9202cc0c311e2286c4f9805912750a2e279831884cf06d44bd8fca84bb03fc49789e51f42276210fc4ef029604b4568421588420e04768897f04261c72105c931126a212449e4133826622620f4c0c314362224322826682ab0ff42684007833e001a08ecdcd03e632ea033c4e50d29018e82986fd0d621684029806700c6100c20d857681e3030c50340ef818627a205bc5f70d3a082c1f4406f8caa139434886ef0d2a15943164009816e0024061865509f201bc05784eb01de067401c910f202e29fc09f8f47150e45a40a382070d5a21ac3f340ef815e40b41de817b08921ee414e908c80df02dc19380b700120674077811d01e2055484482a5234a01bc23f85352205055605b819d0186047416082d501e200245658ad11466243c209879702be2b348b4807915aa3d1c0748c60823b02dc0ce80ef053a02dc061811d013a0b540558ad11466107426c91ab016a02e44308acc823b030c0aa40f181860f3c160830881df06ac0d7863c816f195427286910dde1a542b282f7223218b2004c009016e05e410f40b78012030c32a86910dde13fc30281991282292c807829b023e3bf445e40098342102c4be8009016e2362004c40b013a030c004896f023a4614061840b001225bc08e80e901de215407b848501e1) (ReplayFast.packedGroup 6 0x2cc5928f990daa026c3ab87410f661ba41ce8489095615d419e86430c8212c426e862110f621dc04e817701d20a9402d8633088615343b486230f0e43a42c7405b891212ac302860904e61d9410d86f9038e0a32015c02b10f2037c076805a81bf028c4ec405b93b2259c1ce802b00b6037c574810f0f2a058458e40df99f62762059c02b13b221e40378cfb15d100ae4ec802b0147042c564402b8202276401588b3073a3acc5928b2109b21de43b78e871f9a2ba40909041016a044c31287710e86123c276887918920a7458e8055163202cc21985bd014620843b0838b06fa0cdc75e405b80d228fc1ce811312ce276448a8125163a1a4459284f10c42016c65a8ae880b710cc43d88770c9e056c02a832b04360274012811f05363cfc36586cd0b7e3a8c22682af01be1efc144805b0a3e3de4824816321c104960348a3f022604942858511073a04a40878ae88253259c34882c7164904960348a3f073a044c4b384e50d222c940928ae9025212641634129964a27644b3839d196a2c72092c2f502da21c48494069824a2ba44b389d9073a044c43b887900de2c940948b1d09ba0a8403441298226259c43c806f164a139424c87cc824b0e74089896713b242f459286910c9245dc30282cb05363ab40928ac88227259c4ec8101005622cc08982ed15d104967468b1c8227044c5928967005622cc08084912275044e00489d8820f049406181010226041c4e5411381860b941b582c309aa052c62489ec820f22c40928101091e030c4f891570ede041c33e91b1016a044a092c0c3020224c445889f105460ba43554113909e1d4a083ceb31165040e1748297023e1c42080cb1f018627ba079c6910aa50026004805481df12fc0b6802e81a3277420489e280d70d1c03540cb93b604b444a40c5824a040c0ab40b3a25e104420b80ee815710fc05980c313e2281c1ff871480a7014c357408b835606bc00e408599a607ec671407b98ae07f4671406d8cbe1342031cc4d197237a44698d1e807700ec13e83f680bb07f4700404b9b9a07d4706403b9bee07f465340399b9207cc65b403189d614b401886150cd900c629684a51d9100b63188dd280572c7c09689d8803f030c0968b32803b01ec2e3803b00aa002c00e86610d26007c1278bb3057e338417d863d0342049c3b182a50b82425c2e886c50292053419181c90e05007e005801d0d2601ec32e86610b8e171401d8bb300aa13ac1dc83bf003e06748168039053a201200fc69305f646346708bb3205a034421d90171c2e0f0482b813f0ec607740d083750fce0f3c16280c4803b0074005824100a9007603d801d0772002c01d8055003e0aec016864b005500b6275866d0c2a00ae1dc870900420ca40648116803f007401d902d0b9900768138054801701540059027003a002c03d83b901950076275800b035238fc03d803b1766015400e87a90aa6119c236846f00ba409c15d83b1205a0ef47e5907f212e0774015845f003d00ae325865f2061007e2a98467076241fc1df846b09d6146c0d48e3f0b8a19b4080862f031201ac0188258803b002c03d81b900a9002e03d8055003e13ac03d865d00161a44330803b005a00ac0ed8ecb04e217040b28517032e0074089402b805a00ac03d865d00161a44330803b00c613340b4832f009601b4089801d0a9d01b615283c480c701ec32e800b00aa00ac02c9023049e1a4427580211d62018c108836f0bd200a40ee854b078a01b43428807053207a2036c0c3059a0b4a031c69100f60154015824f176619741dd84eb1d62002c02c90230042203c0c780630a9619a40618033031a102414d896a80c707741ba86690186096202cc16d05ea0af2016c0550056408c348807b0cba002c01086610b8a00ec13b81dd03b600a42f4836f04220e6c40786170cd2030c031803280571a4402a84eb00f6197400586610b8e17142db803b17660ec41df83bd061200ac13b802d0202385c83f813f02a600841c781dd039e0dd4036868b01160b7c0c480850186016410580ab06c621fc3f340ab858a22ea045c1530432061c018808586ea09643f3406d86ea054c01085cb042200c4019888700c6097406e85ef01e61e6c4ba869f114d018e19a841b059a2ba2018c37501860164334835313ea04ec498402d88ea11cc2648085042600c2015d01704ce065c3fa400b811601ec32e86610b8e171401d8bb300aa13ac03683b907620efc0058803074e11a421d802b0a2e02143fa83170e1204bc0e581f1177a2d8c5da8bbb178600b4031408584ee06c40ee81cf0121002e03d806d0116021432e866100762ecc27584c9202e09dc13a88390562002c82581cf043101b6348807b0cba19842e385c500762ecc02a84eb049e02ac7718107099a05bc0b984a10ec60a942e88271004608940e4812900da12bc381417380aa093c0ac863c820f13ac01d8bb300f6197402a824f0d2202ac771808b010a19842e385c504a639ec15e87f32046083c1048223044a12bc3688259020e077415287fb0dad041e02a803b0a9609dc083834b088a0a5c2ce4165894212643ec4107804604240cc863c81171a4403d865d00aa022c1088107099a0af405541078116015404286910422203c127807b0b8a179429b85330cba00ec5d984eb09a2041c1d9902301561aa40b884af04b2)) (q (ReplayFast.packedGroup 6 0x7c01980c30fba0b0c0a582fb064500663cc8033018623b40208491006e02c41708625003102c602082a3016103162ab84b5165502f60f383fb010502d652180c3132902ae0788b34814727f40618b2c813f007c01040979416030c59c407d832e25ea01ad1c318f9006e00d8bb3077500b62cc81f3036e00b408e40278ff61a8a00dc437006a0b7200bc5d318ee34d46118d63004e35b200acd57002e34c4125814b09de1c9400a8cf9022a403c10f8ad11466124426c86c110da0d94066890e802b005c698824b02961c9427780e901ee04d42b58acf002a309200bc017049a1c9409a81d51849005e0988cf9022a005c00d8049201e008c0718d4b046e087c0a584ef0e4a2b4451982791dd501ce4e680c315d9019625d84cb0cdd016e8bb80670d2215941354037806e0e8402a4037812e019403e805b018601cc5a588531242028c59784df013e015416a8ad511862cdc01b8e870156158c8748a4b0e960bd478a80c90d7e25cc72388c7005500de06184df11862cdc2de809f0d721d043cd839f0be60c3c2c382ab00561bcc7c480368157189c1be84b101863a1c34f85630cf2292c16f88468147015404b805b01862484039885300ca01f45a5809d01562cdc2ea80a31f3e1094525802b05ea3c5419c897301b21ae43a6869f07aa12c424140ab81862d2c3db9055149602d40af82f31d11028e02d80c3012e01cc16a8ad51242027442984f500ca01f45a585d51f3e30046598a4b05ea3c540ad810f0c9e25cc05e883f167d025e02d80c30cee292c5a2806500e604145a5406580fa01cc02d80c307ea01945a280a3165e24842038419012e2cda051c41301fd0196039805b0186028c5978853082a0192051c07d00b6030c42983f51242063420d809787023dd4015407d80b6030c03e8a4b0c9e081c02c407d80b6030c2e580730dd22d2a039c055026601bc02d80c30caa0bdc5a286771496214c090807d00e62cba03ec4d90186104425687510ee21dd405a87430f42208484e837d06fe172c1238b3680e7016c0618133053a0f3202dc05513ca01f44ce805b0146214c50d82eb09ea04cc478818114123e6422d871f1276193c2728301059e09fc147814b01ce01cc29a80230e4607ac1c4809709a21a9405740739f321e6c4f2885305d6060450481bf00e604243b1826f0c32086c14681c503c2161c2f689ff00d643042cb40a393ca267402d813300dd01f603e82f510e6142203ec0c3105601f40378a1a80fb030c3ac893b00bf040c10d815a80b707dc0a580c300b6286c50a80c310560a7442989ff09ae12b43b787711d0e1d0c71084b300aa43a4478405b8186285402d88431275016e0618a151f321dbc70f803703ee31240a540518e92064200fc0df014601a400f86770c4a0f6c0158033018a172c028821f052a311c3dd87a10479014606f80a3005601a400f83db00b619dc06285cb00fa0dec09385df0d0610bc19c80ab05f6162c324805105520a9407688af00be06b42bc876301f214ac1ca85970d8a37c40e483d103c103e608c81c1204103b61ed873b0f3e17c2062c0df00660bec05186770c4a00ac24983db0b16192434786290c56031439d873d0f3e1eec6238633051e18142e8831f019617b402a40c58c920bec347846d00d2028c06f80330056007c19c80ab0cee0f6c02888af0cb2017c1bd80f901da0a9406240ed81da087a07cc05f0cee0f6c01580ed043e1c3415281ac81db189414a8e910596278206fc41f00a1016e051864900a20aa4015805b09d23a3406f821f045a0b0c1ed8677043a162c6eb405b8146016c028841f01be028c02882a900560f6c2c580ed011601542e685ae81db00ac81580cb1bfe1aec188813c81bf192452d90f080b7016c33b40a381461a4478080df110e45dc033856500a200ac01985cf0fee204404583e11031037e8bb80670aca1a443248e8d0262173a051d17700ce159430286910c9200ac02d85cf018604c4441808b10323a343ae881e80a3014417c911900de028a059c2cf0295028e19380518166030c45d80a300a20a4a051c0c3101a028a059c03304b600ac059816d05f2338406f82050e91007e00f89dc81bf03b406f806f0ced03b6037837a81bf0024037900313c102ce4e4812d052613948bb8691111218140d489611e822bcc2df858b0f7e18e204dc41b1c0d01a6064806880b7030c02d81330146285202dc0c30056107c444816d03160be442984b70ede1d3420b816d0caa13e4504833900b613ac04d84d106fa0f5415c83d6813711d423981951e9a0c6202dca0910a6195427c89ff0b660c5437f8a0e8057026c02d802b018627d406f88b301660404458881501da0b844e5817b00aa02d480e81f713d20a7427740ed805622c4059810110a20e7206fc39d016622c4080841d005607648bd40b38166016c01580c313ea0e7440a917700de18144e5829905c502ce459805b0056030c4fa8815014745dc27286910f6a1a52034c23b0316178c07c405b873a00ac02d80c31396420c3e982c3063613bc8db893111a201a4080802b01862054076409b90ce00aa034c02b09fa01a202dc05b01361d6c059409b8136028c059c8b3073a200401540a3832e016a04dc02b00d3041c1ce405b8056030c498813b073900ae4ec80a300aa276448a802b1166057c0348c49163a) (ReplayFast.packedGroup 6 0x4e429a804d065d01ce00484f7006e024c010809b0b1637140fa81f31c060b5c657400b87ea002c01580090836100c03980ab0042024e2f180f303ca091203fc207040a0fba039c00b0056002420d84190e2901964488b2680670b7430d8f32805b00740eb8375075a0efc01f8001000a07bc036865d0059002e01990c10116002c51181470652030c059829d06a1002e019808b07ea00148608021065213d424f8f211c7e0194103800b0002040c0ea81d70ade0de4071839b0dce04e42d1876a80cb00cc8608021065238fc790849f09ea0024204808b07ea00140328001020607540eb81cd009a15bc01380e300e201fc03982cd058a034203fcee30a6a1b442ed8229045d019601990c100420ca471f8f2109ea00241fa801d0402080c10280a50b8a1974330809103d601941d6807906ea1bd429782d90166034416a82ee80f301dc03c807f0331019601990c1065213d400e8201014a38fc32e80910cc2171c2e282051e42127c1fa800500ca055400e81eb000a05bc06f807719bd019600e832909ea077403282b30f1a09c40a582ee8123171c2e280051d1e0e94017809308e6019404840a5806600741fa8005014a3a3c1e383c3008e2e12052c033003a080c860832907ea001471e81eb03da02dc1908b850bd61dac39f8593014902de1e583c3077a0e142fe84ae8133119c23886dc80cb14bc2c9843b0a7d01762e4808307c5014e1a084f7020607540eb80b708de167a019c3f5000a0024057805300ba127c033851700421054019881900ca06640648e450422118437881d7007d01961fa80790fde075c0c9836d01cd014e029805d801203141ee80c3112a204c051405380120fd4002849f01e6145c0108033068243b40f380bd1c8a118c0cc40338812105408080c3164d005e31d8064800b13a427580170d3a00141fa84e5001200cc081802a806710642078894802f139427584bf002e00cc33280af033a409c102820300a100ce2758033015e0c4a019c00509ca13ac00480af02ea03f406283dd02f219d406188131129005e00284eb002e199400480af204e0814067401789ca13ac25f80af02ea2a6c07e400589ca13ac25d80cb01320014019810d0066001406584e509d213ac34e81d503fa005c00481a10142075c0e6812f020e38346dc805d00a6314200bc0cb03fa00cc00b86631ae9005e0eb8033019607540fe84e909d6026434e81d3039a005a083c1d509d213ac34e810680670014065809909ca13ac25d86650066075408590268067032c0fc8665013200cc8138c2d040a335c06680088067075c2b480cb0cce199404c84eb1efa00b60e9802c800b032c04c84eb000a19941569035007100160658099061a075427484eb01960264186869d000a07f46fd810906ea00cc7014109819602640eb830c819713ac05780ca8207075c3f840cb89ca13a427580cb033a31f4639866502ea1a740ea81d7020d032e08184eb09ca032c25f84bb07b6042421680c9216608440284109801232dc332883c820713ac05784e50976040c3328667196e10b4084902703a6075c016c02d006d040e27580af09ca12ec081830d021b064c085c42d0213081410390b2820713ac05784e90d3a074c0ea81d7020a13ac0578103020f139427584bd097610b468586930bc642cc23691148207040c0d141059952303c65783750065040e14c80368203105420489f681ff162c01b40fb86ea00ac3ef80fb03f60d7207dc7d71bf503e61b38e0881ef2e240fc830281e33e54294907081db051480440e7840a1c62071c5110d4614b205cc66b009a15bc81780b88183030481140df8986132400e81af005e14d48c7815881b711c421d852f06f1036629d81c281ab2ecc01740bf8b8e09b205ccfbb0d2502d61f28ace816315747be4097836a0a4202fc03700aa0854790802b001216dc0058205040e080c122808f0042017c2c58d1d0016081c122802100123c84015841b006e162c2f9879b0d3e080424980970c420bc47798073051e07ac0f0813f0fc901d662585b709c6145c1fa8f21005600dc2c585f30f4a1af43cd869f1d0e353402a805f0cc2197410a84f503be07740eb800b040601d406d8477022200bc086814b017e2b3203ac02b0b16002403a85ab0172035410540759d36025a035c50d076e075c6b3405f805600dc2c580090836236c42480b500d6108474a8d668083198427284f5001202bc0058f21077200ac28b897b08ce0a1c01080070f7a08fc13a872480670d6c0154019886e1622004c009003201d2004c01901fe002447140198066030c05888f300320364091805f0081036606180b111e622d440080368163030c3ee806f0033006407f80c311da00dc34980d902960a7c36f88b5016206841538d568163037c3ad80b081bf02c432788690339036600c869301fe030c47980370162193c74688eb01b2037c0ce82a505d20a644a640df806e006434980b10c9e3a3447580d901fe030c47686df0eb622d206cc01901fe030c476823511e603ec02040b19176006420f80fe8067107c45d4019806e00cc48e88e300321de43b78e87116a3f3400489128067030c476812b003300cc061801f11da006445d840505f200dc05888eb01b207dc0a540d98066030c00c88bb18921012058c62500660a6406187dd050a0c8c0a540198032))) (q (q (ReplayFast.packedGroup 6 0xa601d81a2803f194c0b38c23019a31da008c01703a6075c0ea82050406081c006800b003e004421680050792143c1c286711d023c7c7f740118016081c1018205002e07540eb81d3003e00a4006842f0402013405c836901623c7c2aa81a1002100a6006842f002e075c0ea8203040e002c0028715004219243478671006e11b423d86051e3e45ec1bb8fef0ee20c3c8a4884c803f0024001807b019a31cc6528c9f034a067417f83da802f002c00b830d040a080c0d7800d06c210bc0ba80fd0a120c8c2d74017840e00340058005011204fc1d1866f0ce202bc5c28fad004a011c00b83ab003e3fbc2178203209e1a4c328868f08da11cc23d84d106ee07742af80eb01c9007e0028089074619bc33880af0016081c09f8fad170a00940238017075618141018201035e13d402d8513084a41b401b80210056024c00f81e1051e18d43dd87a10be607ec695401f81123eb40ee8e330cae09bc3fc80f0802f08141018201010a03e413483c3232203ec747838503ba157c13685fd0fb61a4c836861d046a322413e8d96802300440fe8d491aa609ec69a40118ca631da007c053020a07cc618400d8066007c00580af001a00441a080770052005c1038201040608140078885231213341c2805102ea3df4041856703c20ddc027825f06e100a6057804d037e01240eb81d30166451c16081a10b7231b200bc01f001a02bc0028069032500460578431001e408c2fb81d5037e02cc16081d70209003e0578207040608147f4819d06160edc81a8d68801b007c0578033001e0044006800b006e005c0148207040608141d1805b1c8e008401c8063206a435c37787e50f2601fa031c0af0016001439f866f037e02cc1608caf19721e4c32940398016007c019800d0022003c0578037002e00a410382051c8e0e8c00281d70a52020c18680cf0cdd00a6057800f0022003401485450846165405e8390805302bc01481d70a52020c0c94029815e00a42fb81bf0092074c46680b3058232ac6318ca1049a02d200bc4f7000a161c2a2802b0126162c00b8021013e19242f1806f0d0e22da019c01f0016018c019802b015e00e41c881930862075c03380c50d2d00e600f8063006602bc015800b072e00e4811843101463a5404980288147007c03180af0072409a049c691018900e6019801f028614f403180af09ee002c00280010ad2074c2e481e70b4e0d6404980a3086242cc01c87eb0192198406c40a38056233401b87390b16028c05680208127007c0318033012502b614186910a39024e00580af03ae014c08e87930895014e65781f31b8900ce031801f00160014057803300a6408c2118069857e409c034865d0cc2035a029c01f006614f4057834100c613dc002800100a615a40e9842303ce17241ac91890192031c06c819d0cc22022019c01f015e018c0058193072206ac0e681d503ae108c04980b90066342c2f087fa81270fac0c9834105a23c2c339869d0d26389403480ac80c7007c27b8005035e081c10182050a0e018c26284cb002e0e147cd80930ce202c40688e4702e9034600580051f3619c4058830d019f1e4c38040b184ca3c2a049c00509ee018c265801f098a3e6c1018385070e13340d78205040e141c81a90d71efa02c42b3809307e20344067834d1c8e1a04004819d1c4a1f641a788410142319c63d8c7101da317a068c205040e007c03180b1206a001427b84cb098a3e6c0d782030a0e0344723819d0fc9034600f8207040a018c26284cb002e40d4058809307e2001427b8f9b0f261f92067c02b067e016c062c0ff0041024e00f8063016240d400284f7099613147cd8203040e11ec1ef83410d1e00ac010800b01fe01fe6ce81f9195d018e10282030402081c0d7801f09ee00141f980af08e20d241a0802b00c640d47be855d00e6192432e8021006e162c30f4073818a1342031c07f035e0814103820300c6007c05783f3068242cc02d802100e60c743354073805600dc7c1858b0e7d018e103820507e60d040158347003e01fc05781af0406141c0ea81d70862016c01081d3006e162c0198f1f1f9e06643298062806700143388e3d0a5a07042d7401f89ee00140458381218201cc210801f040e0804101820516de0fcc23d8471068e024c5c28507016e032c3f480330171032e04585c70a5a14fc062c535030502de04581750b8e14b405b853e812710841c084f7000a00341d1832d0d1e024c89880b7811621ac252819f01de180c0ce86611931024e00683a301160e3c00281d503ae1ad402684a5033e03bc301819d0cc20e6200fc07308420e04002801d000207540e98093003e003c35a804d037e012405985af20fe067401a81510cc20fe4055ccef0e5e2b3a00fc01d01260e04002801f1e663bdc1e4401f80e6108400e81d7012602ac04581c10062007c14e8692803f007403981c1011610840eb8093015600c40e990c1001200ac01b8693003e067422585610bf2162c31886610d660d42055c3470bc20614510862b033a1a4c01a409380020e0404584f7000a29fc09c8087008a395c32785af038214fc2f085c280e70e0403f801d00021fac860802b0116002c0eb8073012616bc0e081bf01560e4405285c509e60c92055c08b09ee001409c8e57022e14b2052c6930071024e0008381011613dc002864f065a) (ReplayFast.packedGroup 6 0x682009c19d090e0062007c003000e00740ea81b3001600ac00481d7002630a400b80610036003c3bb830705b9004e0018007003a075c00a802b00220034435842f0026024c2254013806e022c009401b8056002c07f8052802b00ac0018007003a075400581d7002a005c029800f05ba0c1c0d080930f51005e0018007003a00440df81d700122ecc000800502720f043248021013600da00ac003000e00740eb802b0022022c006886b085e144c01b80138b9a0052008c003000e00740ea80010116002c0eb8fd90b5e3ccc008802b001e0ea483f8013033a144c0378037002b00842c5811c8027000c003801d03aa3f6479981d321a202cc77b800502a200543309001015500460018007003a074c8688f3303aa3f640eb8ef7007e457421281a10b721582003c003000a0e5c29e800703aa15a4296801303ae16bc799916103a6005c8ae801100b20662008c00700263ccc002853d072e15a42969161002e3bdc3d780b30002004400180350cc21cbc4434017800e004c002853d072e15a42968f3303aa075c00080110006003400580170055004e00381bf002500660cd8d3f03e631ca009c0070ad21724000800517660d6429e83970a5a00440ea80030016075c0098019093e007c30886e510621a4400d85db03a205ac46282fd1b7e07cc652401b800e007c29e83970ad214b437281d3006e075c00280010022000c289801a803f127c003856903a600dc0eb8005000214f41cb852d00220754001837501760d1400d85130cda007c78f915d0331007e0c3818909a5006e002859b1d4e112c2b086610c6231ea00cc1d700060034005802b0662005e215800e8027001c2b481d7000a000429e83970a5a00440ea8003001a002c009802b084e0cc40074013800a001c000853d072e15a4296801100060034005842d0206184418381a1101500460228bb31f35001e001800d0016001c057842d2045001e0038003001602bc06040078006002c813886b0575000e0068005040608140088007006e004c001886b002e3df486b90350856159c00c8ea70d4e1bbc5b681db0c9e02ec2d78195054a066200cc0130006003400b842b093e00447be85670a8e40d404a886b035e080c02d802109ea001c00482050402081c002865d0a26023c00c83d9058202842dd806502fe117200cc345003201dc5bb807280330d141bb847100e631e4012801b0d0a0b5400c401b804a0b3c00ccc6718a632246344017800606bc101801300b6008401b8007001200442db82050402081c0f1800d00160e3c212802b0b1617cc3ce8707002e06cc0ea81d303fe027400c85131aa235bc6ad82ff0d0900666db8e0f19d2015c627401790d6017c289861e800706bc101801300b6008401b8007001200441028201040e002c00b8f7d071e000c044813f0f920efc5c28fad06ea009406e802b0b16026c60b8d9d1c0a36c4330824304ae3222001c205040608040d7800b003200040ea8003003e3ccc00d85d90ff600c200dc1af000a197406a81eb0035007e0048103020a00ac0668c16803719740028f33009a025c00d83ad0d52144429a815919be04dc3c7401989ea16a41028203040206bc005800500be01fc2c5802b0ae2127c038865d012207ac03c837501b6009c1d683210195005e0d782030026016c01084f5006e001c00885a9040a0804103800d00160014293852b0b8e15a42b38709012a01fc2c5802b00ba127c1a2809900ee154c32e8072802700442d482050406081c0d7800b000a004c0ce801717522eac6b5865d0d2600bc14580bf0ad202bc1db4017800a080c10280110026067400385a90402081c0d7800d10d610b41c785c707660a2c349839903aa3262009c4fb0a12014400b8354800f080c0ee8201001600cc00f800b03be00cc001802909ea161c10180110b5206bc103855d051600842db85f30f4a029c3cd80370106075c0048205001a001432e8661000e01f40478e350a22005c01780ef1f26183400983bb0032046c23e804f007a03a40158f6316e2082c42a8625018610cc74f8780802f11d437b40078022198432e80330052080c2d481af040e157414581df03ba075c2c3800d0016001401c8199000e13142648637008603da003c5110332077c00184f50b0e00842db85f30f363a1c2ae81dd03ae00242d48205040606bc017800701a601040a090db0a5e005c1128754802f02cc00b803b0d090106128905709de005c01dc09d1949001e0ef855d0b52020c0ee81d70012200c0038b85202e057411c827102ae02cc08d8a33037a2b3201cc65d09ea002c002851708ce01ac80b8040806700a410180110b5206bc103855d0516008404180330a2614340478074806700442ae80290b52020c21285970a6600dc0158493075221ac27a85870016080c0d78207051600842db85f30f3e1db40eb8033007203d45c740398022067c27a81dd000a3e54036877c806707742c380330eaa18147a14033800a16bc12486251cf22db2014c00b040600442d481af040e1574145808303ba075c1028201001a1a4c00f886b075210bc2c9852f029e00c436485af0bfa17ec28484c1016d007e6fa8db504fa379a00bc0b30d0a0b5451982f315ad004600b87c9002e08141018201040e06bc005800903aa075c0e9801100b6008400f80290a26000c03d80cd0349)) (q (ReplayFast.packedGroup 4 0x44000802b000a04e432480c4802737140fa8e02801b0024000802b000e000c006842f00ce008401b858b0f8a144c02540118012001c001800b07221a5c000802b001a10bc04983ea8013001c0018008801f00740574001800e000c000800983ae007405781928003001c001800d00120004007842d07d6144c2fc400f8006001c000819303a607540048005084a003c25185551e3e19c405c850e801f06842fc40018012001c0018005015e0eac182838f003a109435a800103aa07340e98a7f010e003c00890450dd5004604082b4801f19ac78f915d034244b2004c0070006002c00283910f9e040c01f902d015e02a400081d5039a15bc5d983af1c2e021c29f864d0c92009c1cd86931c15001e00780111766000c003801d03aa00042e3808b03ae074c009886b07660ea4212801506860d14004853e802b128c01b81a10ac2112c01a86310cc246fc63d4009899e10941d98281003a06fc00485c501160e3c0028343085212943178603044e098c01180370aaa02340b58199114a1cbc14c825513bd004e0018007003a00440df81d303ae07340078bb303aa0004005800506ea00b41df8013093e01c471f808b0b8a127c3518375075a2ecc33080e10d22176c1cd808d02e205ac17e80ca802700740df808b014a004c1e982fb0646) (ReplayFast.packedGroup 1 0x2a80030022003c002800b000e00345ff8000800b002c001800d03ea2f5c000c00b0006001c004800d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27899 : (runProg 6 (evenMask 217) (s27899,get4 s27899 0) p27899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u84 Z1228 84) 87) 88)
  have u96 := (R u88 (R u87 (R u84 Z1232 84) 87) 88)
  have u72 := (R u88 (R u87 (R u84 Z1233 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5171 u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2055,Z6662,Z2055,Z2055⟩,⟨(R u113 Z2937 113),(R Z7829 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4560 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1368 27),(R (R Z5465 u86 86) u96 96),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2241 107),Z6936,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3238⟩,⟨⟨Z484,(R (R Z4805 u72 72) u86 86),Z484,Z484⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5721 u120 120),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z7200,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3517⟩,⟨⟨(R Z749 u16 16),(R Z5039 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1918 109),Z6062,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z7418,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4168 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1279,(R (R Z5212 u86 86) u96 96),Z1279,Z1279⟩,⟨Z2077,(R Z6773 u16 16),Z2077,Z2077⟩,(R u43 Z3005 43)⟩,⟨⟨Z263,Z4592,Z263,Z263⟩,⟨Z1429,(R (R Z5485 u86 86) u124 124),Z1429,Z1429⟩,⟨(R u107 Z2275 107),Z6996,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3323⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4865 u72 72) u96 96) u124 124),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1770,(R (R Z5757 u96 96) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z7291 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3616⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z5089 u78 78) u86 86),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1967,(R Z6238 u16 16),Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z7476,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4330 u86 86) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1313 30),(R Z5269 u96 96),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2175,Z6867,Z2175,Z2175⟩,(R u45 Z3117 45)⟩,⟨⟨(R u87 Z342 87),(R Z4696 u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1518,(R Z5598 u96 96),Z1518,Z1518⟩,⟨(R u109 Z2320 109),(R Z7035 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3403⟩,⟨⟨Z592,(R Z4927 u96 96),Z592,Z592⟩,⟨(R u107 Z1815 107),(R Z5778 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R Z7327 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩,⟨⟨(R u84 Z924 84),(R Z5122 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1989,Z6334,Z1989,Z1989⟩,⟨(R Z2759 u62 62),Z7608,(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3866⟩⟩,⟨⟨⟨Z159,(R Z4456 u120 120),Z159,Z159⟩,⟨Z1337,(R Z5436 u86 86),Z1337,Z1337⟩,⟨(R u43 Z2223 43),Z6911,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z437 65),(R (R Z4757 u72 72) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1573 27),(R Z5635 u124 124),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2356 109),Z7158,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3462⟩,⟨⟨(R u45 Z625 45),(R Z5002 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1859,(R Z5966 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z7378 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩,⟨⟨(R u84 Z1039 84),(R (R Z5152 u78 78) u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2026,(R Z6446 u64 64),Z2026,Z2026⟩,⟨(R u87 Z2832 87),Z7754,(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4138 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5175 u78 78) u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2059,(R Z6698 u64 64),Z2059,Z2059⟩,⟨Z2960,Z7837,Z2960,Z2960⟩⟩,⟨⟨(R u65 Z226 65),(R Z4566 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1384 27),(R (R (R Z5469 u86 86) u96 96) u120 120),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2245 43),Z6942,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3260⟩,⟨⟨Z499,(R (R (R Z4809 u72 72) u86 86) u120 120),Z499,Z499⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5733,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,Z7246,Z2476,Z2476⟩,Z3555⟩,⟨⟨Z753,(R (R Z5058 u78 78) u86 86),Z753,Z753⟩,⟨(R u109 Z1931 109),Z6078,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2639,Z7434,Z2639,Z2639⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4176 u78 78) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1299,(R Z5216 u86 86),Z1299,Z1299⟩,⟨(R Z2097 u72 72),Z6787,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4620,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1466,(R (R Z5491 u86 86) u124 124),Z1466,Z1466⟩,⟨(R u45 Z2301 45),Z7016,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3333⟩,⟨⟨(R u107 Z547 107),(R (R Z4906 u78 78) u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1774,(R Z5762 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z7301 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5094 u78 78) u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1972,(R Z6270 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z7482 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4344 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1317,(R (R Z5273 u96 96) u120 120),Z1317,Z1317⟩,⟨Z2201,Z6872,Z2201,Z2201⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u87 Z346 87),(R Z4728 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1524 30),(R Z5608 u96 96),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2324 109),(R Z7063 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3418⟩,⟨⟨Z602,(R (R Z4956 u86 86) u96 96),Z602,Z602⟩,⟨(R u107 Z1828 107),(R (R Z5785 u96 96) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z7349 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R Z5138 u78 78) u96 96),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1994,Z6362,Z1994,Z1994⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7622 u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4524,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1348,(R (R Z5440 u86 86) u124 124),Z1348,Z1348⟩,⟨(R u107 Z2227 107),(R Z6918 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z459,(R (R Z4761 u72 72) u78 78),Z459,Z459⟩,⟨(R u27 Z1579 27),(R Z5708 u96 96),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7166 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3467⟩,⟨⟨(R u109 Z657 109),(R Z5013 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1874,Z5998,Z1874,Z1874⟩,⟨(R u113 Z2555 113),(R Z7384 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3724⟩,⟨⟨(R Z1065 u23 23),(R Z5157 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2038,Z6550,Z2038,Z2038⟩,⟨Z2846,Z7759,Z2846,Z2846⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4150 u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5182 u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2063,Z6727,Z2063,Z2063⟩,(R Z2972 u62 62)⟩,⟨⟨(R u65 Z233 65),(R Z4572 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1414 27),(R Z5474 u86 86),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2249 43),Z6961,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z506 u78 78),(R (R Z4835 u72 72) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1742,Z5742,Z1742,Z1742⟩,⟨Z2480,(R Z7256 u64 64),Z2480,Z2480⟩,Z3572⟩,⟨⟨Z774,(R Z5064 u78 78),Z774,Z774⟩,⟨Z1950,(R Z6106 u16 16),Z1950,Z1950⟩,⟨(R Z2652 u20 20),Z7449,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4196 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1305,(R Z5221 u86 86),Z1305,Z1305⟩,⟨(R (R Z2101 u72 72) u120 120),Z6812,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,Z3067⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4636 u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1504,(R (R Z5496 u86 86) u124 124),Z1504,Z1504⟩,⟨(R u45 Z2309 45),Z7023,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3357⟩,⟨⟨Z567,(R Z4912 u78 78),Z567,Z567⟩,⟨Z1780,(R Z5768 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5098 u78 78) u86 86) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1979,(R Z6282 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z7552,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4360 u86 86) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z5292,Z1321,Z1321⟩,⟨Z2205,(R Z6880 u64 64),Z2205,Z2205⟩,(R u109 Z3143 109)⟩,⟨⟨Z360,(R Z4742 u72 72),Z360,Z360⟩,⟨(R u30 Z1531 30),(R Z5612 u96 96),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2328 109),Z7069,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3437⟩,⟨⟨Z612,(R Z4960 u86 86),Z612,Z612⟩,⟨Z1840,(R Z5804 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2527 49),(R Z7357 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3683⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5143 u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2009,Z6418,Z2009,Z2009⟩,⟨Z2792,(R Z7629 u64 64),Z2792,Z2792⟩,Z3884⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4540 u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1355 u94 94),(R Z5456 u86 86),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2232 107),(R Z6925 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z471,(R (R (R Z4765 u72 72) u78 78) u124 124),Z471,Z471⟩,⟨Z1588,(R Z5712 u96 96),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3493⟩,⟨⟨(R u109 Z664 109),(R (R Z5017 u96 96) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1884,Z6008,Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨(R u30 Z1100 30),(R (R Z5161 u78 78) u120 120),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2047,Z6610,Z2047,Z2047⟩,⟨(R (R Z2865 u24 24) u64 64),Z7803,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4158 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1200 87),(R (R Z5189 u78 78) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2067,Z6745,Z2067,Z2067⟩,(R u126 Z2990 126)⟩,⟨⟨Z247,(R (R Z4578 u96 96) u124 124),Z247,Z247⟩,⟨(R u27 Z1420 27),(R Z5480 u86 86),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2269 107),Z6967,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3319⟩,⟨⟨(R Z511 u78 78),(R (R Z4861 u72 72) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1755,(R Z5753 u96 96),Z1755,Z1755⟩,⟨Z2484,Z7280,Z2484,Z2484⟩,Z3599⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z5068 u78 78),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨Z2681,Z7464,Z2681,Z2681⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4244 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,(R Z5258 u96 96),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6856,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3076⟩,⟨⟨Z309,Z4676,Z309,Z309⟩,⟨(R Z1514 u94 94),(R Z5502 u86 86),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2314 109),Z7027,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩,⟨⟨(R Z587 u16 16),(R (R Z4917 u78 78) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5773 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z7321 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩,⟨⟨(R Z906 u20 20),(R (R Z5117 u78 78) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1985,Z6318,Z1985,Z1985⟩,⟨Z2737,(R Z7563 u64 64),Z2737,Z2737⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4430 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1325 30),(R Z5432 u86 86),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2214 43),Z6897,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4748 u72 72) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R u30 Z1542 30) u62 62),Z5618,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u45 Z2333 45),Z7103,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩,⟨⟨Z616,(R Z4965 u86 86),Z616,Z616⟩,⟨Z1851,Z5856,Z1851,Z1851⟩,⟨(R u49 Z2531 49),(R Z7371 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩,⟨⟨(R u84 Z1031 84),(R (R Z5148 u78 78) u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R Z2813 u23 23),(R Z7732 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3970⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4554 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u27 Z1361 27),(R (R Z5460 u86 86) u120 120),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2237 107),(R Z6929 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z477,(R (R Z4800 u72 72) u86 86),Z477,Z477⟩,⟨Z1614,Z5717,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7187 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3500⟩,⟨⟨Z724,Z5023,Z724,Z724⟩,⟨Z1888,Z6042,Z1888,Z1888⟩,⟨(R u49 Z2591 49),Z7405,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩,⟨⟨(R u30 Z1112 30),(R Z5166 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2051,Z6638,Z2051,Z2051⟩,⟨(R u49 Z2902 49),Z7818,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4084 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4124 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5172 u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2056,Z6674,Z2056,Z2056⟩,⟨Z2942,Z7833,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z206 1),(R Z4562 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z1369 27),(R (R Z5466 u86 86) u96 96),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2242,Z6938,Z2242,Z2242⟩,Z3242⟩,⟨⟨Z488,(R (R Z4806 u72 72) u86 86),Z488,Z488⟩,⟨Z1678,Z5725,Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7201 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3519⟩,⟨⟨Z750,(R Z5043 u120 120),Z750,Z750⟩,⟨(R u109 Z1924 109),Z6070,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z7419,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4170 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1286,(R Z5213 u86 86),Z1286,Z1286⟩,⟨Z2080,(R Z6775 u16 16),Z2080,Z2080⟩,(R u43 Z3007 43)⟩,⟨⟨Z267,Z4604,Z267,Z267⟩,⟨Z1432,(R Z5487 u86 86),Z1432,Z1432⟩,⟨(R u107 Z2277 107),(R Z7000 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3324⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4867 u72 72) u96 96),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1771,(R (R Z5758 u96 96) u124 124),Z1771,Z1771⟩,⟨(R u49 Z2499 49),(R Z7294 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5091 u78 78) u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1968,(R Z6242 u16 16),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z7477,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4331 u86 86) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1314 30),(R Z5270 u96 96),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2176,Z6869,Z2176,Z2176⟩,(R u45 Z3119 45)⟩,⟨⟨(R u87 Z343 87),(R Z4700 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1520 30),Z5599,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2321 109),(R Z7036 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3413⟩,⟨⟨Z594,(R Z4934 u124 124),Z594,Z594⟩,⟨(R u107 Z1818 107),(R (R Z5779 u96 96) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z7328 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3672⟩,⟨⟨(R Z934 u86 86),(R (R Z5123 u78 78) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1990,Z6338,Z1990,Z1990⟩,⟨(R Z2760 u62 62),Z7612,(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3868⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4514 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,(R Z5437 u86 86),Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z6912,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1575,(R Z5644 u124 124),Z1575,Z1575⟩,⟨(R u109 Z2357 109),Z7159,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3463⟩,⟨⟨(R u45 Z627 45),Z5003,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1862,Z5970,Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z7379 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3718⟩,⟨⟨Z1042,(R (R (R Z5153 u78 78) u96 96) u120 120),Z1042,Z1042⟩,⟨Z2032,Z6518,Z2032,Z2032⟩,⟨(R u87 Z2833 87),Z7755,(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R (R Z4010 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4140 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5177 u78 78),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2060,(R Z6715 u16 16),Z2060,Z2060⟩,⟨Z2962,(R Z7839 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z227 65),(R Z4567 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1385 27),(R (R (R Z5470 u86 86) u96 96) u124 124),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2246 43),Z6943,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3261⟩,⟨⟨Z500,(R (R (R Z4810 u72 72) u86 86) u124 124),Z500,Z500⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5734 u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2477,(R Z7247 u64 64),Z2477,Z2477⟩,Z3557⟩,⟨⟨Z758,(R Z5060 u78 78),Z758,Z758⟩,⟨(R u109 Z1936 109),Z6086,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2645,Z7442,Z2645,Z2645⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4178 u78 78) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1301 u91 91),(R Z5217 u86 86),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6789,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4626,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u30 Z1468 30),(R Z5493 u86 86),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2306 45),Z7017,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3339⟩,⟨⟨(R u107 Z551 107),(R Z4908 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1775,(R Z5763 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z7302 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5095 u78 78) u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1973,(R Z6272 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2718 113),Z7483,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4348 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1318 30),(R (R Z5274 u96 96) u124 124),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2202,(R Z6873 u64 64),Z2202,Z2202⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z348 u72 72),(R (R Z4733 u72 72) u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u30 Z1525 30),(R Z5609 u96 96),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2325 109),(R Z7064 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩,⟨⟨Z603,(R Z4957 u86 86),Z603,Z603⟩,⟨(R u107 Z1830 107),(R (R Z5787 u96 96) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3679⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z5139 u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1995,Z6386,Z1995,Z1995⟩,⟨Z2787,Z7623,Z2787,Z2787⟩,Z3881⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4530,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1349,(R Z5442 u86 86),Z1349,Z1349⟩,⟨(R u107 Z2228 107),(R Z6919 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z460,(R (R Z4762 u72 72) u78 78),Z460,Z460⟩,⟨Z1582,(R Z5709 u96 96),Z1582,Z1582⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7173 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3488⟩,⟨⟨(R u109 Z659 109),(R Z5014 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1875,Z6005,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R u87 Z1082 87),(R Z5158 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2043,Z6554,Z2043,Z2043⟩,⟨Z2852,(R Z7765 u64 64),Z2852,Z2852⟩,(R (R Z4036 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4152 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5183 u78 78) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2064,(R Z6730 u64 64),Z2064,Z2064⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z4573 u96 96) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1416 27),(R Z5475 u86 86),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2250 43),Z6963,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z507 u78 78),(R (R Z4849 u72 72) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1745,(R Z5743 u120 120),Z1745,Z1745⟩,⟨Z2481,Z7266,Z2481,Z2481⟩,Z3575⟩,⟨⟨Z775,(R Z5065 u78 78),Z775,Z775⟩,⟨Z1955,Z6118,Z1955,Z1955⟩,⟨(R u84 Z2664 84),Z7451,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4216 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1306 u91 91),(R Z5237 u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6814,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4640 u124 124),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1509,(R Z5498 u86 86),Z1509,Z1509⟩,⟨(R u45 Z2310 45),Z7024,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3359⟩,⟨⟨Z573,(R Z4913 u78 78),Z573,Z573⟩,⟨Z1781,(R Z5769 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R Z7307 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨Z883,(R (R (R Z5099 u78 78) u86 86) u124 124),Z883,Z883⟩,⟨Z1981,(R (R Z6292 u16 16) u64 64),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7553,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4366 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨Z2206,(R Z6885 u16 16),Z2206,Z2206⟩,(R u109 Z3145 109)⟩,⟨⟨Z366,(R Z4743 u72 72),Z366,Z366⟩,⟨(R u30 Z1533 30),(R (R Z5613 u96 96) u120 120),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨Z2329,Z7076,Z2329,Z2329⟩,Z3439⟩,⟨⟨Z613,(R Z4961 u86 86),Z613,Z613⟩,⟨Z1841,Z5838,Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R Z7358 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3684⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5144 u78 78) u120 120),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2015,Z6422,Z2015,Z2015⟩,⟨Z2793,(R Z7632 u64 64),Z2793,Z2793⟩,Z3885⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4544 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1356 u94 94),(R Z5457 u86 86),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6926 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z472,(R (R Z4767 u72 72) u78 78),Z472,Z472⟩,⟨(R u27 Z1591 27),(R (R Z5713 u96 96) u120 120),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨(R Z665 u78 78),(R (R Z5018 u96 96) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1885,Z6014,Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R Z7393 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩,⟨⟨(R u30 Z1103 30),(R (R Z5162 u78 78) u124 124),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2048,Z6614,Z2048,Z2048⟩,⟨(R (R Z2866 u24 24) u64 64),Z7804,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4160 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R Z5191 u78 78) u124 124),Z1254,Z1254⟩,⟨Z2068,Z6758,Z2068,Z2068⟩,(R u126 Z2991 126)⟩,⟨⟨Z258,(R (R Z4580 u96 96) u124 124),Z258,Z258⟩,⟨(R u27 Z1423 27),(R Z5481 u86 86),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u107 Z2270 107),Z6968,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3320⟩,⟨⟨Z512,(R (R Z4862 u72 72) u96 96),Z512,Z512⟩,⟨Z1756,(R Z5754 u96 96),Z1756,Z1756⟩,⟨Z2485,Z7281,Z2485,Z2485⟩,Z3601⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5069 u78 78) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1964,Z6210,Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z7468,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4326 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1310,Z5262,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6857,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z323 u23 23),(R Z4680 u120 120),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1515 u94 94),(R (R (R Z5503 u86 86) u120 120) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2315 109),(R Z7030 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩,⟨⟨(R Z588 u16 16),(R (R Z4918 u78 78) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1792 43),(R Z5774 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),(R Z7322 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩,⟨⟨(R Z907 u20 20),(R Z5118 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1986,Z6322,Z1986,Z1986⟩,⟨Z2746,Z7593,Z2746,Z2746⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4431 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1326 30),(R (R Z5433 u86 86) u96 96),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2216 43),Z6898,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z3185 126)⟩,⟨⟨Z406,(R (R Z4751 u72 72) u78 78),Z406,Z406⟩,⟨(R (R u30 Z1544 30) u62 62),Z5620,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2334 45),Z7146,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩,⟨⟨Z617,(R Z4981 u96 96),Z617,Z617⟩,⟨Z1853,(R (R Z5857 u120 120) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z7372 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5149 u78 78) u96 96),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2021,Z6434,Z2021,Z2021⟩,⟨(R u87 Z2828 87),Z7742,(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4555 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1362 27),(R (R Z5461 u86 86) u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2238 107),(R Z6930 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z478,(R (R Z4802 u72 72) u86 86),Z478,Z478⟩,⟨(R u87 Z1618 87),Z5718,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7191,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3501⟩,⟨⟨(R Z746 u16 16),(R Z5025 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1889,Z6046,Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z7413,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨(R u30 Z1113 30),(R Z5167 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2052,(R Z6650 u64 64),Z2052,Z2052⟩,⟨(R u113 Z2921 113),Z7819,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4130 u78 78) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5173 u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2057,Z6677,Z2057,Z2057⟩,⟨Z2946,Z7834,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z221 65),(R Z4564 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1371 27),(R (R Z5467 u86 86) u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2243 43),Z6940,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3246⟩,⟨⟨Z489,(R (R Z4807 u72 72) u86 86),Z489,Z489⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5728 u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7209,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3521⟩,⟨⟨Z751,(R (R Z5051 u120 120) u124 124),Z751,Z751⟩,⟨(R u109 Z1925 109),Z6072,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z7420,Z2626,Z2626⟩,Z3773⟩⟩,⟨⟨⟨Z35,(R Z4172 u78 78),Z35,Z35⟩,⟨Z1287,(R Z5214 u86 86),Z1287,Z1287⟩,⟨Z2086,(R (R Z6778 u16 16) u64 64),Z2086,Z2086⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z269,(R Z4608 u120 120),Z269,Z269⟩,⟨(R u84 Z1453 84),(R Z5489 u86 86),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2299 45),Z7010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨(R u107 Z542 107),(R (R Z4879 u72 72) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1772,(R Z5760 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z7297 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5092 u78 78) u86 86) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1969,(R Z6254 u16 16),Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R Z7478 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4332 u86 86) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,(R Z5271 u96 96),Z1315,Z1315⟩,⟨Z2177,Z6870,Z2177,Z2177⟩,(R u45 Z3121 45)⟩,⟨⟨Z344,(R (R Z4712 u120 120) u124 124),Z344,Z344⟩,⟨(R u30 Z1521 30),Z5602,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2322 109),(R Z7058 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3415⟩,⟨⟨Z596,(R Z4953 u86 86),Z596,Z596⟩,⟨(R u107 Z1819 107),(R (R Z5780 u96 96) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z7330 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3674⟩,⟨⟨Z936,(R (R Z5124 u78 78) u124 124),Z936,Z936⟩,⟨Z1991,(R Z6346 u64 64),Z1991,Z1991⟩,⟨(R u126 Z2768 126),Z7618,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3869⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4516 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1342,(R Z5438 u86 86),Z1342,Z1342⟩,⟨(R u43 Z2225 43),(R Z6916 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z449 65),(R (R Z4759 u72 72) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1576,(R (R Z5647 u120 120) u124 124),Z1576,Z1576⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7160,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3464⟩,⟨⟨(R u45 Z628 45),(R Z5009 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3719⟩,⟨⟨(R Z1063 u23 23),(R (R (R Z5154 u78 78) u96 96) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2034,Z6542,Z2034,Z2034⟩,⟨(R Z2834 u120 120),Z7757,(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R (R Z4012 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4146 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5179 u78 78) u120 120),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2061,Z6716,Z2061,Z2061⟩,⟨(R Z2968 u62 62),(R Z7845 u64 64),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4568 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1386 27),(R (R Z5472 u86 86) u96 96),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2247 43),(R Z6945 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3262⟩,⟨⟨Z501,(R (R Z4812 u72 72) u86 86),Z501,Z501⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5738,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2478,Z7251,Z2478,Z2478⟩,Z3559⟩,⟨⟨Z772,(R Z5062 u78 78),Z772,Z772⟩,⟨Z1939,Z6094,Z1939,Z1939⟩,⟨(R Z2650 u20 20),(R Z7443 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4180 u78 78) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1302 u91 91),(R (R Z5218 u86 86) u120 120),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6792 u64 64),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4628,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u30 Z1471 30),(R Z5494 u86 86),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2307 45),(R Z7021 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3351⟩,⟨⟨(R u107 Z556 107),(R Z4910 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1778,(R (R Z5764 u96 96) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z7303 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5096 u78 78) u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,(R Z6274 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7485 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4352 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1319 30),(R Z5276 u96 96),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2203,Z6874,Z2203,Z2203⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z354,(R (R Z4736 u72 72) u86 86),Z354,Z354⟩,⟨(R u30 Z1527 30),(R Z5610 u96 96),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2326 109),(R Z7065 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩,⟨⟨Z604,(R Z4958 u86 86),Z604,Z604⟩,⟨Z1837,Z5802,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z7354 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5141 u78 78),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2002,Z6406,Z2002,Z2002⟩,⟨Z2789,(R Z7626 u64 64),Z2789,Z2789⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4532,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1353,(R (R Z5454 u86 86) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2229 107),(R Z6922 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z466,(R (R Z4763 u72 72) u78 78),Z466,Z466⟩,⟨(R u27 Z1584 27),(R Z5710 u96 96),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3489⟩,⟨⟨(R u109 Z660 109),(R Z5015 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1876,Z6006,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z7388 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨(R u87 Z1083 87),(R Z5159 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2044,Z6602,Z2044,Z2044⟩,⟨(R Z2861 u64 64),Z7797,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4040 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4154 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1190 87),(R (R Z5184 u78 78) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2065,(R Z6732 u16 16),Z2065,Z2065⟩,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z4574 u96 96) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1417 27),(R (R Z5477 u86 86) u120 120),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u43 Z2251 43),Z6965,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨(R Z508 u78 78),(R (R Z4859 u72 72) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1749,(R Z5744 u124 124),Z1749,Z1749⟩,⟨Z2482,Z7272,Z2482,Z2482⟩,Z3578⟩,⟨⟨Z776,(R Z5066 u78 78),Z776,Z776⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨(R u84 Z2670 84),(R Z7452 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4230,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6833,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z300,Z4648,Z300,Z300⟩,⟨Z1510,(R (R Z5499 u86 86) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2311 45),Z7025,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3375⟩,⟨⟨Z579,(R Z4914 u78 78),Z579,Z579⟩,⟨Z1782,(R (R Z5770 u96 96) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z7316 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨(R Z904 u20 20),(R (R Z5101 u78 78) u86 86),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1982,Z6294,Z1982,Z1982⟩,⟨Z2731,(R Z7556 u64 64),Z2731,Z2731⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4368 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,(R Z5299 u120 120),Z1323,Z1323⟩,⟨(R u43 Z2212 43),Z6886,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4744 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u30 Z1536 30),(R (R Z5614 u96 96) u124 124),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2330 45),Z7078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3451⟩,⟨⟨Z614,(R (R Z4962 u86 86) u120 120),Z614,Z614⟩,⟨Z1849,(R Z5840 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R Z7360 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3688⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5145 u78 78) u124 124),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2017,Z6426,Z2017,Z2017⟩,⟨Z2795,Z7695,Z2795,Z2795⟩,Z3886⟩⟩,⟨⟨⟨Z182,Z4552,Z182,Z182⟩,⟨(R Z1358 u94 94),(R Z5458 u86 86),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2234 107),(R Z6927 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3211⟩,⟨⟨Z474,(R (R Z4769 u72 72) u86 86),Z474,Z474⟩,⟨(R u87 Z1612 87),(R (R Z5714 u96 96) u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7185 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩,⟨⟨(R u30 Z688 30),(R Z5020 u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1886,Z6034,Z1886,Z1886⟩,⟨(R u49 Z2587 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3761⟩,⟨⟨(R u30 Z1104 30),(R Z5164 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2049,(R Z6626 u64 64),Z2049,Z2049⟩,⟨Z2893,(R Z7807 u64 64),Z2893,Z2893⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4164 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1255 27),(R Z5209 u86 86),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2069,(R Z6766 u16 16),Z2069,Z2069⟩,(R Z2996 u124 124)⟩,⟨⟨Z261,(R Z4586 u96 96),Z261,Z261⟩,⟨Z1425,(R Z5482 u86 86),Z1425,Z1425⟩,⟨(R u107 Z2272 107),(R Z6970 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3321⟩,⟨⟨(R u43 Z519 43),(R (R Z4863 u72 72) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1768,(R Z5755 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z7282 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R Z5070 u78 78) u124 124),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1965,Z6218,Z1965,Z1965⟩,⟨(R u49 Z2686 49),Z7474,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4328 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1311,Z5267,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6858,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u87 Z340 87),(R Z4684 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1516 u94 94),(R (R Z5505 u86 86) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2316 109),Z7031,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3397⟩,⟨⟨(R Z590 u16 16),(R Z4920 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z5775 u96 96) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),(R Z7325 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩,⟨⟨Z908,(R Z5120 u78 78),Z908,Z908⟩,⟨Z1987,Z6326,Z1987,Z1987⟩,⟨Z2750,(R Z7596 u64 64),Z2750,Z2750⟩,Z3863⟩⟩,⟨⟨⟨Z139,(R Z4432 u96 96),Z139,Z139⟩,⟨Z1327,(R Z5434 u86 86),Z1327,Z1327⟩,⟨(R u43 Z2218 43),(R Z6900 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4753 u72 72) u78 78) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u30 Z1545 30) u62 62),(R Z5622 u124 124),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u45 Z2336 45),Z7152,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨Z1856,(R Z5859 u120 120),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7374 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3712⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5150 u78 78) u96 96),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z2022,Z6438,Z2022,Z2022⟩,⟨(R u87 Z2829 87),(R Z7747 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z4556 u96 96),Z194,Z194⟩,⟨(R u27 Z1365 27),(R Z5463 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2239 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z480,(R (R (R Z4803 u72 72) u86 86) u96 96),Z480,Z480⟩,⟨(R (R Z1621 u91 91) u96 96),Z5719,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨Z2435,Z7192,Z2435,Z2435⟩,Z3505⟩,⟨⟨(R Z747 u16 16),(R Z5026 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1890,Z6050,Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z7415,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨(R u30 Z1115 30),(R (R Z5168 u78 78) u120 120),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2053,Z6658,Z2053,Z2053⟩,⟨(R u113 Z2928 113),Z7825,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4108 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4132 u78 78) u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5174 u78 78) u120 120),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2058,(R Z6685 u64 64),Z2058,Z2058⟩,⟨Z2949,(R Z7836 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z225 65),(R Z4565 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1383 27),(R (R Z5468 u86 86) u96 96),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2244 43),Z6941,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3258⟩,⟨⟨Z495,(R (R Z4808 u72 72) u86 86),Z495,Z495⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5732,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3528⟩,⟨⟨Z752,(R Z5055 u124 124),Z752,Z752⟩,⟨(R u109 Z1930 109),Z6074,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R Z7422 u64 64),Z2628,Z2628⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4174 u78 78) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1290,(R Z5215 u86 86),Z1290,Z1290⟩,⟨(R Z2096 u120 120),Z6780,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z272,(R Z4612 u124 124),Z272,Z272⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R Z5490 u86 86) u120 120),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2300 45),(R Z7015 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3326⟩,⟨⟨(R u107 Z545 107),(R (R Z4880 u72 72) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1773,(R Z5761 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R Z7300 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5093 u78 78) u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1970,(R Z6266 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z7479,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1316,(R Z5272 u96 96),Z1316,Z1316⟩,⟨Z2178,Z6871,Z2178,Z2178⟩,(R Z3127 u62 62)⟩,⟨⟨(R u87 Z345 87),(R Z4720 u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1522 30),(R Z5605 u124 124),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2323 109),(R Z7060 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3417⟩,⟨⟨Z597,(R Z4955 u86 86),Z597,Z597⟩,⟨(R u107 Z1827 107),(R (R (R Z5783 u96 96) u120 120) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R (R Z7331 u16 16) u64 64),Z2522,Z2522⟩,Z3675⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5126 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1993,Z6350,Z1993,Z1993⟩,⟨(R u126 Z2777 126),Z7619,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4520,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1343,(R (R Z5439 u86 86) u120 120),Z1343,Z1343⟩,⟨(R u107 Z2226 107),(R Z6917 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z455,(R (R Z4760 u72 72) u78 78),Z455,Z455⟩,⟨(R u27 Z1578 27),(R Z5651 u124 124),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2360 109),Z7164,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩,⟨⟨(R u45 Z634 45),(R Z5012 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1866,Z5990,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R Z7383 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3722⟩,⟨⟨(R Z1064 u23 23),(R (R Z5156 u78 78) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2035,Z6546,Z2035,Z2035⟩,⟨Z2841,(R Z7758 u64 64),Z2841,Z2841⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4148 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5180 u78 78) u124 124),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2062,Z6725,Z2062,Z2062⟩,⟨(R Z2971 u62 62),(R Z7847 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4570 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R Z5473 u86 86),Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R Z6958 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3263⟩,⟨⟨Z505,(R (R Z4828 u72 72) u96 96),Z505,Z505⟩,⟨Z1731,(R Z5739 u120 120),Z1731,Z1731⟩,⟨Z2479,Z7255,Z2479,Z2479⟩,Z3560⟩,⟨⟨Z773,(R (R Z5063 u78 78) u96 96),Z773,Z773⟩,⟨Z1943,(R Z6098 u64 64),Z1943,Z1943⟩,⟨(R Z2651 u20 20),Z7447,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4188 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1304 u91 91),(R (R Z5219 u86 86) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6800,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,Z3054⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z4632,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1503,(R (R Z5495 u86 86) u120 120),Z1503,Z1503⟩,⟨(R u45 Z2308 45),Z7022,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3352⟩,⟨⟨Z565,(R (R Z4911 u78 78) u96 96),Z565,Z565⟩,⟨Z1779,(R (R Z5765 u96 96) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R Z7305 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5097 u78 78) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1976,(R Z6278 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z7488 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3848⟩⟩,⟨⟨⟨Z87,(R (R Z4358 u86 86) u124 124),Z87,Z87⟩,⟨(R u30 Z1320 30),Z5279,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2204,(R Z6877 u64 64),Z2204,Z2204⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z357,(R (R Z4741 u72 72) u96 96),Z357,Z357⟩,⟨(R u30 Z1530 30),(R Z5611 u96 96),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2327 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3434⟩,⟨⟨Z610,(R Z4959 u86 86),Z610,Z610⟩,⟨Z1838,(R Z5803 u120 120),Z1838,Z1838⟩,⟨(R u49 Z2526 49),(R Z7355 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5142 u78 78),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2003,Z6410,Z2003,Z2003⟩,⟨Z2790,Z7627,Z2790,Z2790⟩,Z3883⟩⟩,⟨⟨⟨Z176,Z4536,Z176,Z176⟩,⟨(R Z1354 u94 94),(R Z5455 u86 86),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2230 107),(R Z6924 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z470,(R (R (R Z4764 u72 72) u78 78) u120 120),Z470,Z470⟩,⟨(R u27 Z1585 27),(R Z5711 u96 96),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7178 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨(R u109 Z663 109),(R Z5016 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1879,Z6007,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R Z7389 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R Z1093 u86 86),(R Z5160 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2046,Z6606,Z2046,Z2046⟩,⟨(R (R Z2864 u24 24) u64 64),Z7798,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z5187 u78 78) u120 120) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2066,Z6742,Z2066,Z2066⟩,(R u126 Z2989 126)⟩,⟨⟨Z244,(R (R Z4576 u96 96) u120 120),Z244,Z244⟩,⟨(R u27 Z1419 27),(R (R Z5478 u86 86) u124 124),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2252 43),Z6966,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3318⟩,⟨⟨(R Z510 u78 78),(R (R Z4860 u72 72) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1754,(R Z5751 u124 124),Z1754,Z1754⟩,⟨Z2483,Z7278,Z2483,Z2483⟩,Z3579⟩,⟨⟨Z810,(R Z5067 u78 78),Z810,Z810⟩,⟨Z1959,(R Z6170 u16 16),Z1959,Z1959⟩,⟨(R (R Z2675 u120 120) u124 124),Z7462,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1308 30),Z5242,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6842,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z302,Z4656,Z302,Z302⟩,⟨(R Z1513 u94 94),(R (R Z5500 u86 86) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7026 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3384⟩,⟨⟨(R Z586 u16 16),(R Z4915 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1784,(R (R Z5771 u96 96) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2514 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3652⟩,⟨⟨(R Z905 u20 20),(R Z5116 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1983,Z6298,Z1983,Z1983⟩,⟨Z2734,(R Z7560 u64 64),Z2734,Z2734⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4429 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1324 30),Z5302,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2213 43),Z6895,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4747 u72 72) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5616 u96 96),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2331 45),(R Z7081 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3452⟩,⟨⟨Z615,(R (R Z4963 u86 86) u124 124),Z615,Z615⟩,⟨Z1850,(R Z5853 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z5147 u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2018,Z6428,Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R Z7726 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R Z3934 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4553 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1359 u94 94),(R Z5459 u86 86),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2236 107),(R Z6928 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z475,(R (R Z4774 u72 72) u96 96),Z475,Z475⟩,⟨(R u87 Z1613 87),(R Z5716 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩,⟨⟨(R Z693 u16 16),Z5022,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1887,(R Z6038 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩,⟨⟨Z1105,(R Z5165 u78 78),Z1105,Z1105⟩,⟨Z2050,Z6630,Z2050,Z2050⟩,⟨(R u49 Z2898 49),(R Z7814 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩,(R Z4082 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4166 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1267 27),(R Z5211 u86 86),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2076,(R Z6769 u16 16),Z2076,Z2076⟩,Z2999⟩,⟨⟨Z262,(R Z4588 u96 96),Z262,Z262⟩,⟨Z1426,(R (R Z5484 u86 86) u120 120),Z1426,Z1426⟩,⟨(R u107 Z2273 107),Z6995,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3322⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R (R Z4864 u72 72) u96 96) u120 120),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1769,(R Z5756 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z7283,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3614⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z5072 u78 78),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1966,(R Z6234 u16 16),Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z7475,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4329 u86 86) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1312 30),(R Z5268 u96 96),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2155,Z6863,Z2155,Z2155⟩,Z3105⟩,⟨⟨Z341,Z4692,Z341,Z341⟩,⟨(R Z1517 u94 94),(R (R Z5507 u86 86) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2317 109),(R Z7033 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3399⟩,⟨⟨(R Z591 u16 16),(R Z4922 u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1804 43),(R (R Z5776 u96 96) u124 124),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2518 113),(R Z7326 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3660⟩,⟨⟨(R u84 Z923 84),(R Z5121 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1988,Z6328,Z1988,Z1988⟩,⟨(R Z2756 u62 62),Z7606,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨Z1336,(R Z5435 u86 86),Z1336,Z1336⟩,⟨(R u43 Z2222 43),(R Z6901 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3189 126)⟩,⟨⟨Z429,(R (R Z4755 u72 72) u78 78),Z429,Z429⟩,⟨Z1572,Z5633,Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z7155,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3460⟩,⟨⟨(R u45 Z622 45),(R Z4988 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1858,(R Z5861 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5151 u78 78) u96 96),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2023,Z6442,Z2023,Z2023⟩,⟨(R u87 Z2831 87),Z7748,(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4558 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1366 27),(R (R Z5464 u86 86) u96 96),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2240 107),Z6933,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3237⟩,⟨⟨Z483,(R (R Z4804 u72 72) u86 86),Z483,Z483⟩,⟨(R u30 Z1626 30),Z5720,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2456 u64 64),Z7196,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3506⟩,⟨⟨(R Z748 u16 16),(R Z5038 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1892 45),Z6058,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z7417,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨(R Z1118 u24 24),(R (R Z5169 u78 78) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2054,Z6660,Z2054,Z2054⟩,⟨(R u113 Z2934 113),(R Z7826 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4112 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27899 ok27899)
